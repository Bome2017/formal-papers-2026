module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.HopfEnclosures
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Sqrt

/-!
# Fixed-Scale Kernel-Computable Complex Ball and 4x4 Matrix Exponential Arithmetic

This module provides fixed-scale (`2 ^ 40`) complex ball arithmetic (`CBall`) and `4 × 4`
complex matrix ball arithmetic (`Mat4Ball`) designed for fast kernel evaluation via `decide`
together with verified containment theorems for arithmetic, division, real square roots,
complex exponentials, and matrix exponentials via `NormedSpace.exp` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.cballScale`, `Papers.arxiv_2605_14702.CBall`,
  `Papers.arxiv_2605_14702.CBall.contains`: fixed-scale complex ball representation and complex
  containment semantics.
* `Papers.arxiv_2605_14702.CBall.ofInt`, `Papers.arxiv_2605_14702.CBall.ofRatBall`,
  `Papers.arxiv_2605_14702.CBall.add`, `Papers.arxiv_2605_14702.CBall.sub`,
  `Papers.arxiv_2605_14702.CBall.neg`, `Papers.arxiv_2605_14702.CBall.conj`,
  `Papers.arxiv_2605_14702.CBall.mulI`, `Papers.arxiv_2605_14702.CBall.mul`,
  `Papers.arxiv_2605_14702.CBall.inv`, `Papers.arxiv_2605_14702.CBall.div`,
  `Papers.arxiv_2605_14702.CBall.sqrtReal`, `Papers.arxiv_2605_14702.CBall.exp`:
  verified complex ball operations and sign/nonvanishing predicates (`posRe`, `negRe`, `neZero`).
* `Papers.arxiv_2605_14702.Mat4Ball`, `Papers.arxiv_2605_14702.Mat4Ball.contains`,
  `Papers.arxiv_2605_14702.Mat4Ball.matExpPow2`,
  `Papers.arxiv_2605_14702.Mat4Ball.matExpPow2_contains`:
  verified `4 × 4` matrix ball arithmetic and scaling-and-squaring matrix exponential enclosures
  under the $L^\infty$ operator norm.

## Source correspondence

* Rigorous numerical verification of the benchmark Landau coefficients $\alpha, \beta$ and
  non-resonant/shooting boundary operators (`\label{sec:stuartlandau}`, Appendix B.4 of
  `manuscript.tex` (`v2`)).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Kernel-Computable Complex Ball Representation and Operations -/

@[expose] public section

/-- Fixed binary scale $S = 2^{40}$ for fixed-point complex ball arithmetic. -/
def cballScale : ℕ := 1099511627776

/-- Fixed-scale complex ball representing $\{z \in \mathbb{C} :
\|z - (\mathrm{re} + i\,\mathrm{im})/S\| \le \mathrm{rad}/S\}$. -/
@[ext]
structure CBall where
  /-- Scaled real part of center. -/
  re : ℤ
  /-- Scaled imaginary part of center. -/
  im : ℤ
  /-- Scaled non-negative radius bound. -/
  rad : ℕ
  deriving DecidableEq, Repr

/-- Exact rounding of `p / d` for `d > 0` to nearest integer via Euclidean division. -/
def edivRound (p : ℤ) (d : ℕ) : ℤ :=
  (p + ((d : ℤ) / 2)) / (d : ℤ)

/-- Ceiling division `⌈n / d⌉` in `ℕ` for `d > 0`. -/
def ceilDivNat (n d : ℕ) : ℕ :=
  (n + d - 1) / d

/-- Fast integer upper bound on $\sqrt{r^2 + i^2}$ avoiding `Nat.sqrt`. -/
def normUbNat (r i : ℤ) : ℕ :=
  max r.natAbs i.natAbs + min r.natAbs i.natAbs / 2 + 1

/-- Fast kernel-computable integer square root `⌊√n⌋` via `Nat.log2` initialization and 8 Heron
iterations, falling back to `Nat.sqrt n` if needed so exactness holds for all `n : ℕ`. -/
def fastSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let x0 := 2 ^ (Nat.log2 n / 2 + 1)
    let r1 := Nat.iterate (fun u ↦ (u + n / u) / 2) 8 x0
    let r := if r1 * r1 ≤ n then r1 else r1 - 1
    if r * r ≤ n ∧ n < (r + 1) * (r + 1) then r else Nat.sqrt n

namespace CBall

/-- Zero complex ball. -/
def zero : CBall := ⟨0, 0, 0⟩

/-- Unit complex ball. -/
def one : CBall := ⟨cballScale, 0, 0⟩

/-- Imaginary unit complex ball. -/
def i : CBall := ⟨0, cballScale, 0⟩

/-- Exact integer real complex ball. -/
def ofInt (n : ℤ) : CBall := ⟨n * (cballScale : ℤ), 0, 0⟩

/-- Complex ball from rational real/imaginary centers and rational radius bound. -/
def ofRatBall (reC imC radQ : ℚ) : CBall :=
  let mRe := edivRound (reC.num * (cballScale : ℤ)) reC.den
  let mIm := edivRound (imC.num * (cballScale : ℤ)) imC.den
  let rNat := ceilDivNat (radQ.num.natAbs * cballScale) radQ.den
  ⟨mRe, mIm, rNat + 1⟩

/-- Complex ball enclosing a real rational number `q`. -/
def ofRat (q : ℚ) : CBall := ofRatBall q 0 0

/-- Ball addition (exact center arithmetic). -/
def add (a b : CBall) : CBall := ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩

/-- Ball subtraction (exact center arithmetic). -/
def sub (a b : CBall) : CBall := ⟨a.re - b.re, a.im - b.im, a.rad + b.rad⟩

/-- Ball negation (exact). -/
def neg (a : CBall) : CBall := ⟨-a.re, -a.im, a.rad⟩

/-- Ball complex conjugation (exact). -/
def conj (a : CBall) : CBall := ⟨a.re, -a.im, a.rad⟩

/-- Ball real-part extraction as a real complex ball (exact). -/
def rePart (a : CBall) : CBall := ⟨a.re, 0, a.rad⟩

/-- Ball imaginary-part extraction as a real complex ball (exact). -/
def imPart (a : CBall) : CBall := ⟨a.im, 0, a.rad⟩

/-- Multiplication by `Complex.I` (exact). -/
def mulI (a : CBall) : CBall := ⟨-a.im, a.re, a.rad⟩

/-- Scaling by a natural number (exact). -/
def scaleNat (n : ℕ) (a : CBall) : CBall :=
  ⟨(n : ℤ) * a.re, (n : ℤ) * a.im, n * a.rad⟩

/-- Scaling by an integer (exact). -/
def scaleInt (k : ℤ) (a : CBall) : CBall :=
  ⟨k * a.re, k * a.im, k.natAbs * a.rad⟩

/-- Division by a positive natural number `d` with rounding. -/
def divNat (a : CBall) (d : ℕ) : CBall :=
  ⟨edivRound a.re d, edivRound a.im d, ceilDivNat a.rad d + 1⟩

/-- Total norm upper bound scaled by `cballScale`. -/
def normUb (a : CBall) : ℕ := normUbNat a.re a.im + a.rad

/-- Sixth-order Taylor remainder bound scaled by `cballScale`. -/
def tailBound6 (ub : ℕ) : ℕ :=
  let ub2 := ceilDivNat (ub * ub) cballScale
  let ub3 := ceilDivNat (ub2 * ub) cballScale
  let ub6 := ceilDivNat (ub3 * ub3) cballScale
  ceilDivNat ub6 360

/-- Ball multiplication with rounding and propagated error bound. -/
def mul (a b : CBall) : CBall :=
  let na := normUbNat a.re a.im
  let nb := normUbNat b.re b.im
  let pRe := a.re * b.re - a.im * b.im
  let pIm := a.re * b.im + a.im * b.re
  let prop := ceilDivNat (na * b.rad + a.rad * nb + a.rad * b.rad) cballScale
  ⟨edivRound pRe cballScale, edivRound pIm cballScale, prop + 1⟩

/-- Boolean check that `a` is strictly bounded away from `0` for `CBall.inv`. -/
def canInv (a : CBall) : Bool :=
  decide (a.rad < fastSqrt (a.re.natAbs ^ 2 + a.im.natAbs ^ 2))

/-- Ball multiplicative inverse when `a.canInv = true`. -/
def inv (a : CBall) : CBall :=
  let d := a.re.natAbs ^ 2 + a.im.natAbs ^ 2
  let l0 := fastSqrt d
  if a.rad < l0 then
    let l1 := l0 - a.rad
    let s2 : ℤ := (cballScale : ℤ) ^ 2
    let cRe := edivRound (a.re * s2) d
    let cIm := edivRound (-a.im * s2) d
    let prop := ceilDivNat (a.rad * cballScale ^ 2) (l0 * l1)
    ⟨cRe, cIm, prop + 1⟩
  else zero

/-- Ball division via `a.mul b.inv`. -/
def div (a b : CBall) : CBall := a.mul b.inv

/-- Boolean check guaranteeing strictly positive real part. -/
def posRe (a : CBall) : Bool := decide ((a.rad : ℤ) < a.re)

/-- Boolean check guaranteeing strictly negative real part. -/
def negRe (a : CBall) : Bool := decide (a.re + (a.rad : ℤ) < 0)

/-- Boolean check guaranteeing nonzero complex value. -/
def neZero (a : CBall) : Bool :=
  decide (a.rad ^ 2 < a.re.natAbs ^ 2 + a.im.natAbs ^ 2)

/-- Real square-root ball enclosure when `a.posRe = true`. -/
def sqrtReal (a : CBall) : CBall :=
  if (a.rad : ℤ) < a.re then
    let lo := (a.re - (a.rad : ℤ)).toNat
    let hi := (a.re + (a.rad : ℤ)).toNat
    let sLo := fastSqrt (lo * cballScale)
    let sHi := fastSqrt (hi * cballScale) + 1
    let mid := (sLo + sHi) / 2
    ⟨(mid : ℤ), 0, sHi - mid⟩
  else zero

/-- Fifth-degree Taylor polynomial evaluation on complex balls. -/
def taylorSix (w : CBall) : CBall :=
  let w2 := w.mul w
  let w3 := w2.mul w
  let w4 := w2.mul w2
  let w5 := w4.mul w
  ((((one.add w).add (w2.divNat 2)).add (w3.divNat 6)).add (w4.divNat 24)).add (w5.divNat 120)

/-- Base enclosure for `exp` after 512-fold scaling and 5th-degree Taylor remainder. -/
def expBase (a : CBall) : CBall :=
  let sub := a.divNat 512
  let tail := tailBound6 sub.normUb
  let t := taylorSix sub
  ⟨t.re, t.im, t.rad + tail⟩

/-- Complex exponential ball via `512`-fold scaling (`2 ^ 9`), fifth-degree Taylor enclosure,
and 9 squarings. -/
def exp (a : CBall) : CBall :=
  Nat.iterate (fun x ↦ x.mul x) 9 a.expBase

end CBall

/-- `4 × 4` matrix of fixed-scale complex balls. -/
abbrev Mat4Ball := Fin 4 → Fin 4 → CBall

namespace Mat4Ball

/-- Zero `4 × 4` ball matrix. -/
def matZero : Mat4Ball := fun _ _ ↦ CBall.zero

/-- Identity `4 × 4` ball matrix. -/
def matId : Mat4Ball := fun i j ↦ if i = j then CBall.one else CBall.zero

/-- Entrywise addition of `4 × 4` ball matrices. -/
def matAdd (A B : Mat4Ball) : Mat4Ball := fun i j ↦ (A i j).add (B i j)

/-- Entrywise subtraction of `4 × 4` ball matrices. -/
def matSub (A B : Mat4Ball) : Mat4Ball := fun i j ↦ (A i j).sub (B i j)

/-- Entrywise scaling by `1 / d` for `d > 0`. -/
def matDivNat (A : Mat4Ball) (d : ℕ) : Mat4Ball := fun i j ↦ (A i j).divNat d

/-- Explicit unrolled `4 × 4` ball matrix product. -/
def matMul (A B : Mat4Ball) : Mat4Ball := fun i j ↦
  (((A i 0).mul (B 0 j)).add ((A i 1).mul (B 1 j))).add
    (((A i 2).mul (B 2 j)).add ((A i 3).mul (B 3 j)))

/-- Row-`i` $\ell_1$ norm upper bound scaled by `cballScale`. -/
def rowNormUb (A : Mat4Ball) (i : Fin 4) : ℕ :=
  (A i 0).normUb + (A i 1).normUb + (A i 2).normUb + (A i 3).normUb

/-- $L^\infty$ operator norm upper bound on `4 × 4` ball matrices, scaled by `cballScale`. -/
def opNormUb (A : Mat4Ball) : ℕ :=
  max (max (rowNormUb A 0) (rowNormUb A 1)) (max (rowNormUb A 2) (rowNormUb A 3))

/-- Fifth-degree Taylor polynomial $\sum_{m=0}^5 B^m / m!$ on `4 × 4` ball matrices. -/
def matTaylorSix (B : Mat4Ball) : Mat4Ball :=
  let P2 := matMul B B
  let P3 := matMul P2 B
  let P4 := matMul P2 P2
  let P5 := matMul P4 B
  matAdd (matAdd (matAdd (matAdd (matAdd matId B) (matDivNat P2 2))
    (matDivNat P3 6)) (matDivNat P4 24)) (matDivNat P5 120)

/-- Base enclosure for `matExpPow2` after `2 ^ k` scaling and 5th-degree Taylor remainder. -/
def matExpBase (k : ℕ) (A : Mat4Ball) : Mat4Ball :=
  let B := matDivNat A (2 ^ k)
  let tail := CBall.tailBound6 (opNormUb B)
  let T := matTaylorSix B
  fun i j ↦ ⟨(T i j).re, (T i j).im, (T i j).rad + tail⟩

/-- `4 × 4` matrix exponential ball via `2 ^ k` scaling-and-squaring and 5th-degree Taylor
enclosure (sound whenever `2 * (matDivNat A (2 ^ k)).opNormUb ≤ cballScale`). -/
def matExpPow2 (k : ℕ) (A : Mat4Ball) : Mat4Ball :=
  Nat.iterate (fun X ↦ matMul X X) k (matExpBase k A)

end Mat4Ball

end

/-! ### Section 2: Complex Ball Containment Semantics and Soundness Proofs -/

public section

namespace CBall

/-- Complex center $(\mathrm{re} + i\,\mathrm{im}) / S$ of a `CBall`. -/
noncomputable def center (b : CBall) : ℂ :=
  ((b.re : ℂ) + Complex.I * (b.im : ℂ)) / (cballScale : ℂ)

theorem center_def (b : CBall) :
    b.center = ((b.re : ℂ) + Complex.I * (b.im : ℂ)) / (cballScale : ℂ) := by rfl

/-- Real radius $\mathrm{rad} / S$ of a `CBall`. -/
noncomputable def radius (b : CBall) : ℝ :=
  (b.rad : ℝ) / (cballScale : ℝ)

theorem radius_def (b : CBall) : b.radius = (b.rad : ℝ) / (cballScale : ℝ) := by rfl

/-- Membership predicate `b.contains z` asserting `‖z - b.center‖ ≤ b.radius`. -/
def contains (b : CBall) (z : ℂ) : Prop :=
  ‖z - b.center‖ ≤ b.radius

theorem contains_def (b : CBall) (z : ℂ) :
    b.contains z ↔ ‖z - b.center‖ ≤ b.radius := Iff.rfl

private theorem cballScale_nat_pos : 0 < cballScale := by decide

private theorem cballScale_pos : (0 : ℝ) < (cballScale : ℝ) := by
  unfold cballScale; norm_num

private theorem cballScale_c_ne : (cballScale : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr cballScale_pos.ne'

private theorem radius_nonneg (b : CBall) : 0 ≤ b.radius := by
  rw [radius_def]; exact div_nonneg (Nat.cast_nonneg _) cballScale_pos.le

private theorem abs_edivRound_mul_sub_le (p : ℤ) {d : ℕ} (hd : 0 < d) :
    |p - edivRound p d * (d : ℤ)| ≤ (d : ℤ) / 2 := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  let r := (p + (d : ℤ) / 2) % (d : ℤ)
  have hdiv : (d : ℤ) * edivRound p d + r = p + (d : ℤ) / 2 :=
    Int.mul_ediv_add_emod (p + (d : ℤ) / 2) (d : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hd_pos.ne'
  have hr1 : r < d := Int.emod_lt_of_pos _ hd_pos
  have heq : p - edivRound p d * (d : ℤ) = r - (d : ℤ) / 2 := by linarith
  rw [heq, abs_le]; omega

private theorem abs_div_sub_edivRound_le (p : ℤ) {d : ℕ} (hd : 0 < d) :
    |(p : ℝ) / (d : ℝ) - (edivRound p d : ℝ)| ≤ 1 / 2 := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : |(p - edivRound p d * (d : ℤ) : ℝ)| ≤ ((d : ℤ) / 2 : ℤ) := by
    exact_mod_cast abs_edivRound_mul_sub_le p hd
  have h2 : (((d : ℤ) / 2 : ℤ) : ℝ) ≤ (d : ℝ) / 2 := by
    have : 2 * ((d : ℤ) / 2) ≤ (d : ℤ) := by omega
    have hthis : (2 : ℝ) * (((d : ℤ) / 2 : ℤ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (p : ℝ) / (d : ℝ) - (edivRound p d : ℝ) =
      ((p : ℝ) - (edivRound p d : ℝ) * (d : ℝ)) / (d : ℝ) := by
    field_simp [hd_r.ne']
  rw [h3, abs_div, abs_of_pos hd_r]
  calc |((p : ℝ) - (edivRound p d : ℝ) * (d : ℝ))| / (d : ℝ)
    _ ≤ ((d : ℝ) / 2) / (d : ℝ) := div_le_div_of_nonneg_right (h1.trans h2) hd_r.le
    _ = 1 / 2 := by rw [div_div, mul_comm (2 : ℝ), div_mul_cancel_left₀ hd_r.ne']; norm_num

private theorem natCast_le_ceilDivNat_mul (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ≤ ceilDivNat n d * d := by
  unfold ceilDivNat
  have hdiv : ((n + d - 1) / d) * d + (n + d - 1) % d = n + d - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (n + d - 1) d
  have hlt : (n + d - 1) % d < d := Nat.mod_lt _ hd
  omega

private theorem div_le_ceilDivNat_div (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilDivNat n d : ℝ) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hle : (n : ℝ) ≤ (ceilDivNat n d : ℝ) * (d : ℝ) := by
    exact_mod_cast natCast_le_ceilDivNat_mul n hd
  exact (div_le_iff₀ hd_r).mpr hle

private theorem norm_cLit_div_scale_le {a b : ℝ} {e1 e2 : ℝ}
    (ha : |a| ≤ e1) (hb : |b| ≤ e2) :
    ‖(((a : ℂ) + Complex.I * (b : ℂ)) / (cballScale : ℂ))‖ ≤ (e1 + e2) / (cballScale : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  have hn : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp
  exact div_le_div_of_nonneg_right (hn.trans (add_le_add ha hb)) cballScale_pos.le

private theorem sq_add_sq_le_normUbNat_sq (r i : ℤ) :
    (r : ℝ) ^ 2 + (i : ℝ) ^ 2 ≤ ((normUbNat r i : ℝ)) ^ 2 := by
  have hnat : r.natAbs ^ 2 + i.natAbs ^ 2 ≤ normUbNat r i ^ 2 := by
    unfold normUbNat
    set M := max r.natAbs i.natAbs
    set m := min r.natAbs i.natAbs
    have hsum : r.natAbs ^ 2 + i.natAbs ^ 2 = M ^ 2 + m ^ 2 := by
      rcases le_total r.natAbs i.natAbs with h | h
      · simp [M, m, max_eq_right h, min_eq_left h, add_comm]
      · simp [M, m, max_eq_left h, min_eq_right h]
    have hmM : m ≤ M := min_le_max
    have h2 : m ≤ 2 * (m / 2) + 1 := by omega
    have h4 : 4 * (M ^ 2 + m ^ 2) ≤ (2 * M + m + 1) ^ 2 := by nlinarith
    have h4' : (2 * M + m + 1) ^ 2 ≤ 4 * (M + m / 2 + 1) ^ 2 := by nlinarith
    nlinarith
  have hr : (r : ℝ) ^ 2 = ((r.natAbs ^ 2 : ℕ) : ℝ) := by push_cast; simp
  have hi : (i : ℝ) ^ 2 = ((i.natAbs ^ 2 : ℕ) : ℝ) := by push_cast; simp
  rw [hr, hi, ← Nat.cast_add, ← Nat.cast_pow]
  exact_mod_cast hnat

private theorem norm_center_le_normUbNat (b : CBall) :
    ‖b.center‖ ≤ (normUbNat b.re b.im : ℝ) / (cballScale : ℝ) := by
  rw [center_def, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ cballScale_pos.le
  rw [← Real.sqrt_sq (Nat.cast_nonneg (normUbNat b.re b.im))]
  have hns : ‖(b.re : ℂ) + Complex.I * (b.im : ℂ)‖ =
      Real.sqrt ((b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im,
      Complex.I_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
    ring_nf
  rw [hns]
  exact Real.sqrt_le_sqrt (sq_add_sq_le_normUbNat_sq b.re b.im)

private theorem norm_le_normUb {b : CBall} {z : ℂ} (hz : b.contains z) :
    ‖z‖ ≤ (b.normUb : ℝ) / (cballScale : ℝ) := by
  calc ‖z‖ = ‖b.center + (z - b.center)‖ := by ring_nf
    _ ≤ ‖b.center‖ + ‖z - b.center‖ := norm_add_le _ _
    _ ≤ (normUbNat b.re b.im : ℝ) / (cballScale : ℝ) + b.radius :=
        add_le_add (norm_center_le_normUbNat b) hz
    _ = (b.normUb : ℝ) / (cballScale : ℝ) := by
        rw [radius_def, normUb]; push_cast; ring

/-- Containment for `CBall.zero`. -/
theorem zero_contains : zero.contains 0 := by
  simp [contains, zero, center, radius]

/-- Containment for `CBall.one`. -/
theorem one_contains : one.contains 1 := by
  rw [contains_def, one, center_def, radius_def]
  simp [div_self cballScale_c_ne]

/-- Containment for `CBall.i`. -/
theorem i_contains : CBall.i.contains Complex.I := by
  rw [contains_def, CBall.i, center_def, radius_def]
  simp [mul_div_cancel_right₀ Complex.I cballScale_c_ne]

/-- Containment for exact integer embeddings. -/
theorem ofInt_contains (n : ℤ) : (ofInt n).contains (n : ℂ) := by
  rw [contains_def, ofInt, center_def, radius_def]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_zero, add_zero, Nat.cast_zero,
    zero_div]
  rw [mul_div_cancel_right₀ _ cballScale_c_ne, sub_self, norm_zero]

/-- Containment for rational ball constructors `ofRatBall`. -/
theorem ofRatBall_contains {reC imC radQ : ℚ} (hrad : 0 ≤ radQ) {z : ℂ}
    (hz : ‖z - ((reC : ℂ) + Complex.I * (imC : ℂ))‖ ≤ (radQ : ℝ)) :
    (ofRatBall reC imC radQ).contains z := by
  rw [contains_def, ofRatBall, center_def, radius_def]
  set mRe := edivRound (reC.num * (cballScale : ℤ)) reC.den
  set mIm := edivRound (imC.num * (cballScale : ℤ)) imC.den
  set rNat := ceilDivNat (radQ.num.natAbs * cballScale) radQ.den
  have hS_ne : (cballScale : ℝ) ≠ 0 := cballScale_pos.ne'
  have hc_re : |(reC : ℝ) - (mRe : ℝ) / (cballScale : ℝ)| ≤ 1 / (2 * (cballScale : ℝ)) := by
    have h1 := abs_div_sub_edivRound_le (reC.num * (cballScale : ℤ)) reC.pos
    have hr_eq : (reC : ℝ) - (mRe : ℝ) / (cballScale : ℝ) =
        (((reC.num * (cballScale : ℤ) : ℤ) : ℝ) / (reC.den : ℝ) - (mRe : ℝ)) /
          (cballScale : ℝ) := by
      rw [Rat.cast_def reC]; push_cast; field_simp [hS_ne]
    rw [hr_eq, abs_div, abs_of_pos cballScale_pos]
    exact (div_le_div_of_nonneg_right h1 cballScale_pos.le).trans_eq (by ring)
  have hc_im : |(imC : ℝ) - (mIm : ℝ) / (cballScale : ℝ)| ≤ 1 / (2 * (cballScale : ℝ)) := by
    have h1 := abs_div_sub_edivRound_le (imC.num * (cballScale : ℤ)) imC.pos
    have hi_eq : (imC : ℝ) - (mIm : ℝ) / (cballScale : ℝ) =
        (((imC.num * (cballScale : ℤ) : ℤ) : ℝ) / (imC.den : ℝ) - (mIm : ℝ)) /
          (cballScale : ℝ) := by
      rw [Rat.cast_def imC]; push_cast; field_simp [hS_ne]
    rw [hi_eq, abs_div, abs_of_pos cballScale_pos]
    exact (div_le_div_of_nonneg_right h1 cballScale_pos.le).trans_eq (by ring)
  have hdiff_c : ‖((reC : ℂ) + Complex.I * (imC : ℂ)) -
      (((mRe : ℂ) + Complex.I * (mIm : ℂ)) / (cballScale : ℂ))‖ ≤ 1 / (cballScale : ℝ) := by
    have heq : ((reC : ℂ) + Complex.I * (imC : ℂ)) -
          (((mRe : ℂ) + Complex.I * (mIm : ℂ)) / (cballScale : ℂ)) =
        ((((reC : ℝ) - (mRe : ℝ) / (cballScale : ℝ) : ℝ) : ℂ) +
          Complex.I * (((imC : ℝ) - (mIm : ℝ) / (cballScale : ℝ) : ℝ) : ℂ)) := by
      push_cast; field_simp [cballScale_c_ne]; ring
    rw [heq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
    have htwo : 1 / (2 * (cballScale : ℝ)) + 1 / (2 * (cballScale : ℝ)) =
        1 / (cballScale : ℝ) := by
      field_simp [hS_ne]; ring
    linarith
  have hrad_le : (radQ : ℝ) ≤ (rNat : ℝ) / (cballScale : ℝ) := by
    have hnumz : (radQ.num.natAbs : ℤ) = radQ.num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hrad)
    have hnum : (radQ.num.natAbs : ℝ) = (radQ.num : ℝ) := by
      rw [← Int.cast_natCast radQ.num.natAbs, hnumz]
    have hq_eq : (radQ : ℝ) =
        ((radQ.num.natAbs * cballScale : ℕ) : ℝ) / (radQ.den : ℝ) / (cballScale : ℝ) := by
      rw [Rat.cast_def radQ, Nat.cast_mul, hnum]; field_simp [hS_ne]
    rw [hq_eq]
    exact div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ radQ.pos) cballScale_pos.le
  calc ‖z - (((mRe : ℂ) + Complex.I * (mIm : ℂ)) / (cballScale : ℂ))‖
    _ = ‖(z - ((reC : ℂ) + Complex.I * (imC : ℂ))) +
          (((reC : ℂ) + Complex.I * (imC : ℂ)) -
            (((mRe : ℂ) + Complex.I * (mIm : ℂ)) / (cballScale : ℂ)))‖ := by ring_nf
    _ ≤ ‖z - ((reC : ℂ) + Complex.I * (imC : ℂ))‖ +
          ‖((reC : ℂ) + Complex.I * (imC : ℂ)) -
            (((mRe : ℂ) + Complex.I * (mIm : ℂ)) / (cballScale : ℂ))‖ := norm_add_le _ _
    _ ≤ (radQ : ℝ) + 1 / (cballScale : ℝ) := add_le_add hz hdiff_c
    _ ≤ (rNat : ℝ) / (cballScale : ℝ) + 1 / (cballScale : ℝ) := by linarith
    _ = ((rNat + 1 : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring

/-- Containment for rational embeddings `ofRat`. -/
theorem ofRat_contains (q : ℚ) : (ofRat q).contains (q : ℂ) := by
  refine ofRatBall_contains (radQ := 0) le_rfl ?_
  simp

/-- Addition soundness for `CBall`. -/
theorem add_contains {a b : CBall} {x y : ℂ} (hx : a.contains x) (hy : b.contains y) :
    (a.add b).contains (x + y) := by
  rw [contains_def, radius_def] at hx hy
  rw [contains_def, add, center_def, radius_def]
  have heq : x + y - (((a.re + b.re : ℤ) : ℂ) + Complex.I * ((a.im + b.im : ℤ) : ℂ)) /
      (cballScale : ℂ) = (x - a.center) + (y - b.center) := by
    rw [center_def, center_def]; push_cast; ring
  rw [heq]
  exact (norm_add_le _ _).trans (by
    calc ‖x - a.center‖ + ‖y - b.center‖
      _ ≤ (a.rad : ℝ) / (cballScale : ℝ) + (b.rad : ℝ) / (cballScale : ℝ) := add_le_add hx hy
      _ = ((a.rad + b.rad : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring)

/-- Subtraction soundness for `CBall`. -/
theorem sub_contains {a b : CBall} {x y : ℂ} (hx : a.contains x) (hy : b.contains y) :
    (a.sub b).contains (x - y) := by
  rw [contains_def, radius_def] at hx hy
  rw [contains_def, sub, center_def, radius_def]
  have heq : x - y - (((a.re - b.re : ℤ) : ℂ) + Complex.I * ((a.im - b.im : ℤ) : ℂ)) /
      (cballScale : ℂ) = (x - a.center) - (y - b.center) := by
    rw [center_def, center_def]; push_cast; ring
  rw [heq]
  exact (norm_sub_le _ _).trans (by
    calc ‖x - a.center‖ + ‖y - b.center‖
      _ ≤ (a.rad : ℝ) / (cballScale : ℝ) + (b.rad : ℝ) / (cballScale : ℝ) := add_le_add hx hy
      _ = ((a.rad + b.rad : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring)

/-- Negation soundness for `CBall`. -/
theorem neg_contains {a : CBall} {x : ℂ} (hx : a.contains x) : a.neg.contains (-x) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, neg, center_def, radius_def]
  have heq : -x - (((-a.re : ℤ) : ℂ) + Complex.I * ((-a.im : ℤ) : ℂ)) / (cballScale : ℂ) =
      -(x - a.center) := by
    rw [center_def]; push_cast; ring
  rwa [heq, norm_neg]

/-- Conjugation soundness for `CBall`. -/
theorem conj_contains {a : CBall} {x : ℂ} (hx : a.contains x) : a.conj.contains (star x) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, conj, center_def, radius_def]
  have hstar : star a.center =
      (((a.re : ℂ) + Complex.I * ((-a.im : ℤ) : ℂ)) / (cballScale : ℂ)) := by
    rw [center_def, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_I,
      show (starRingEnd ℂ) (a.re : ℂ) = (a.re : ℂ) from Complex.conj_ofReal _,
      show (starRingEnd ℂ) (a.im : ℂ) = (a.im : ℂ) from Complex.conj_ofReal _,
      show (starRingEnd ℂ) (cballScale : ℂ) = (cballScale : ℂ) from Complex.conj_ofReal _]
    push_cast; ring
  rw [← hstar, ← star_sub, norm_star]
  exact hx

/-- Real-part extraction soundness for `CBall`. -/
theorem rePart_contains {a : CBall} {x : ℂ} (hx : a.contains x) :
    a.rePart.contains ((x.re : ℝ) : ℂ) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, rePart, center_def, radius_def]
  have hre : a.center.re = (a.re : ℝ) / (cballScale : ℝ) := by
    rw [center_def, show (cballScale : ℂ) = ((cballScale : ℝ) : ℂ) by norm_cast,
      Complex.div_ofReal_re]
    simp
  have hsub : ((x.re : ℝ) : ℂ) -
      (((a.re : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) / (cballScale : ℂ)) =
      (((x - a.center).re : ℝ) : ℂ) := by
    rw [Complex.sub_re, hre]; push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hx

/-- Imaginary-part extraction soundness for `CBall`. -/
theorem imPart_contains {a : CBall} {x : ℂ} (hx : a.contains x) :
    a.imPart.contains ((x.im : ℝ) : ℂ) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, imPart, center_def, radius_def]
  have him : a.center.im = (a.im : ℝ) / (cballScale : ℝ) := by
    rw [center_def, show (cballScale : ℂ) = ((cballScale : ℝ) : ℂ) by norm_cast,
      Complex.div_ofReal_im]
    simp
  have hsub : ((x.im : ℝ) : ℂ) -
      (((a.im : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) / (cballScale : ℂ)) =
      (((x - a.center).im : ℝ) : ℂ) := by
    rw [Complex.sub_im, him]; push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans hx

/-- Multiplication by `Complex.I` soundness for `CBall`. -/
theorem mulI_contains {a : CBall} {x : ℂ} (hx : a.contains x) :
    a.mulI.contains (Complex.I * x) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, mulI, center_def, radius_def]
  have heq : Complex.I * x - (((-a.im : ℤ) : ℂ) + Complex.I * (a.re : ℂ)) / (cballScale : ℂ) =
      Complex.I * (x - a.center) := by
    rw [center_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [heq, norm_mul, Complex.norm_I, one_mul]
  exact hx

/-- Natural-number scalar multiplication soundness for `CBall`. -/
theorem scaleNat_contains (n : ℕ) {a : CBall} {x : ℂ} (hx : a.contains x) :
    (a.scaleNat n).contains ((n : ℂ) * x) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, scaleNat, center_def, radius_def]
  have heq : (n : ℂ) * x -
      ((((n : ℤ) * a.re : ℤ) : ℂ) + Complex.I * (((n : ℤ) * a.im : ℤ) : ℂ)) / (cballScale : ℂ) =
      (n : ℂ) * (x - a.center) := by
    rw [center_def]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖x - a.center‖
    _ ≤ (n : ℝ) * ((a.rad : ℝ) / (cballScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    _ = ((n * a.rad : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring

/-- Integer scalar multiplication soundness for `CBall`. -/
theorem scaleInt_contains (k : ℤ) {a : CBall} {x : ℂ} (hx : a.contains x) :
    (a.scaleInt k).contains ((k : ℂ) * x) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, scaleInt, center_def, radius_def]
  have heq : (k : ℂ) * x -
      (((k * a.re : ℤ) : ℂ) + Complex.I * ((k * a.im : ℤ) : ℂ)) / (cballScale : ℂ) =
      (k : ℂ) * (x - a.center) := by
    rw [center_def]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_intCast]
  have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by simp
  rw [hka]
  calc (k.natAbs : ℝ) * ‖x - a.center‖
    _ ≤ (k.natAbs : ℝ) * ((a.rad : ℝ) / (cballScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    _ = ((k.natAbs * a.rad : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring

/-- Division by a positive natural number soundness for `CBall`. -/
theorem divNat_contains {d : ℕ} (hd : 0 < d) {a : CBall} {x : ℂ} (hx : a.contains x) :
    (a.divNat d).contains (x / (d : ℂ)) := by
  rw [contains_def, radius_def] at hx
  rw [contains_def, divNat, center_def, radius_def]
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_c : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_r.ne'
  have hS_ne : (cballScale : ℝ) ≠ 0 := cballScale_pos.ne'
  have hdiff1 :
      ‖x / (d : ℂ) - a.center / (d : ℂ)‖ ≤ (ceilDivNat a.rad d : ℝ) / (cballScale : ℝ) := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
    calc ‖x - a.center‖ / (d : ℝ)
      _ ≤ ((a.rad : ℝ) / (cballScale : ℝ)) / (d : ℝ) :=
          div_le_div_of_nonneg_right hx hd_r.le
      _ = ((a.rad : ℝ) / (d : ℝ)) / (cballScale : ℝ) := by ring
      _ ≤ (ceilDivNat a.rad d : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div a.rad hd) cballScale_pos.le
  have hre : |(a.re : ℝ) / (d : ℝ) - (edivRound a.re d : ℝ)| ≤ 1 / 2 :=
    abs_div_sub_edivRound_le a.re hd
  have him : |(a.im : ℝ) / (d : ℝ) - (edivRound a.im d : ℝ)| ≤ 1 / 2 :=
    abs_div_sub_edivRound_le a.im hd
  have hdiff2 : ‖a.center / (d : ℂ) -
      (((edivRound a.re d : ℂ) + Complex.I * (edivRound a.im d : ℂ)) / (cballScale : ℂ))‖ ≤
      1 / (cballScale : ℝ) := by
    have heq : a.center / (d : ℂ) -
          (((edivRound a.re d : ℂ) + Complex.I * (edivRound a.im d : ℂ)) / (cballScale : ℂ)) =
        (((((a.re : ℝ) / (d : ℝ) - (edivRound a.re d : ℝ) : ℝ) : ℂ) +
          Complex.I * (((a.im : ℝ) / (d : ℝ) - (edivRound a.im d : ℝ) : ℝ) : ℂ)) /
          (cballScale : ℂ)) := by
      rw [center_def]; push_cast; field_simp [hd_c, cballScale_c_ne]; ring
    rw [heq]
    exact (norm_cLit_div_scale_le hre him).trans_eq (by ring)
  calc ‖x / (d : ℂ) -
        (((edivRound a.re d : ℂ) + Complex.I * (edivRound a.im d : ℂ)) / (cballScale : ℂ))‖
    _ = ‖(x / (d : ℂ) - a.center / (d : ℂ)) + (a.center / (d : ℂ) -
          (((edivRound a.re d : ℂ) + Complex.I * (edivRound a.im d : ℂ)) / (cballScale : ℂ)))‖ := by
        ring_nf
    _ ≤ ‖x / (d : ℂ) - a.center / (d : ℂ)‖ + ‖a.center / (d : ℂ) -
          (((edivRound a.re d : ℂ) + Complex.I * (edivRound a.im d : ℂ)) / (cballScale : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (ceilDivNat a.rad d : ℝ) / (cballScale : ℝ) + 1 / (cballScale : ℝ) :=
        add_le_add hdiff1 hdiff2
    _ = ((ceilDivNat a.rad d + 1 : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring

/-- Multiplication soundness for `CBall`. -/
theorem mul_contains {a b : CBall} {x y : ℂ} (hx : a.contains x) (hy : b.contains y) :
    (a.mul b).contains (x * y) := by
  rw [contains_def, mul, center_def, radius_def]
  dsimp only
  set pRe := a.re * b.re - a.im * b.im
  set pIm := a.re * b.im + a.im * b.re
  set prop := ceilDivNat (normUbNat a.re a.im * b.rad + a.rad * normUbNat b.re b.im +
    a.rad * b.rad) cballScale
  have hS_pos := cballScale_pos
  have hS_ne := cballScale_c_ne
  have hprop : ‖x * y - a.center * b.center‖ ≤ (prop : ℝ) / (cballScale : ℝ) := by
    have heq : x * y - a.center * b.center =
        a.center * (y - b.center) + (x - a.center) * b.center +
          (x - a.center) * (y - b.center) := by ring
    rw [heq]
    have ha_c := norm_center_le_normUbNat a
    have hb_c := norm_center_le_normUbNat b
    have h1 : ‖a.center * (y - b.center)‖ ≤
        (normUbNat a.re a.im : ℝ) * (b.rad : ℝ) / (cballScale : ℝ) ^ 2 := by
      rw [norm_mul]
      calc ‖a.center‖ * ‖y - b.center‖
        _ ≤ ((normUbNat a.re a.im : ℝ) / (cballScale : ℝ)) * ((b.rad : ℝ) / (cballScale : ℝ)) :=
            mul_le_mul ha_c hy (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
        _ = _ := by ring
    have h2 : ‖(x - a.center) * b.center‖ ≤
        (a.rad : ℝ) * (normUbNat b.re b.im : ℝ) / (cballScale : ℝ) ^ 2 := by
      rw [norm_mul]
      calc ‖x - a.center‖ * ‖b.center‖
        _ ≤ ((a.rad : ℝ) / (cballScale : ℝ)) * ((normUbNat b.re b.im : ℝ) / (cballScale : ℝ)) :=
            mul_le_mul hx hb_c (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
        _ = _ := by ring
    have h3 : ‖(x - a.center) * (y - b.center)‖ ≤
        (a.rad : ℝ) * (b.rad : ℝ) / (cballScale : ℝ) ^ 2 := by
      rw [norm_mul]
      calc ‖x - a.center‖ * ‖y - b.center‖
        _ ≤ ((a.rad : ℝ) / (cballScale : ℝ)) * ((b.rad : ℝ) / (cballScale : ℝ)) :=
            mul_le_mul hx hy (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
        _ = _ := by ring
    calc ‖a.center * (y - b.center) + (x - a.center) * b.center +
          (x - a.center) * (y - b.center)‖
      _ ≤ ‖a.center * (y - b.center)‖ + ‖(x - a.center) * b.center‖ +
            ‖(x - a.center) * (y - b.center)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((normUbNat a.re a.im * b.rad + a.rad * normUbNat b.re b.im +
            a.rad * b.rad : ℕ) : ℝ) / (cballScale : ℝ) / (cballScale : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_mul, div_div, ← sq, add_div]
          linarith
      _ ≤ (prop : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ cballScale_nat_pos) hS_pos.le
  have hround : ‖a.center * b.center -
      (((edivRound pRe cballScale : ℂ) + Complex.I * (edivRound pIm cballScale : ℂ)) /
        (cballScale : ℂ))‖ ≤ 1 / (cballScale : ℝ) := by
    have hre := abs_div_sub_edivRound_le pRe cballScale_nat_pos
    have him := abs_div_sub_edivRound_le pIm cballScale_nat_pos
    have heq : a.center * b.center -
          (((edivRound pRe cballScale : ℂ) + Complex.I * (edivRound pIm cballScale : ℂ)) /
            (cballScale : ℂ)) =
        ((((((pRe : ℝ) / (cballScale : ℝ) - (edivRound pRe cballScale : ℝ) : ℝ) : ℂ) +
          Complex.I * (((pIm : ℝ) / (cballScale : ℝ) -
            (edivRound pIm cballScale : ℝ) : ℝ) : ℂ))) / (cballScale : ℂ)) := by
      rw [center_def, center_def]; dsimp only [pRe, pIm]; push_cast
      field_simp [hS_ne]; ring_nf; rw [Complex.I_sq]; ring
    rw [heq]
    exact (norm_cLit_div_scale_le hre him).trans_eq (by ring)
  calc ‖x * y - (((edivRound pRe cballScale : ℂ) +
        Complex.I * (edivRound pIm cballScale : ℂ)) / (cballScale : ℂ))‖
    _ = ‖(x * y - a.center * b.center) + (a.center * b.center -
          (((edivRound pRe cballScale : ℂ) + Complex.I * (edivRound pIm cballScale : ℂ)) /
            (cballScale : ℂ)))‖ := by ring_nf
    _ ≤ ‖x * y - a.center * b.center‖ + ‖a.center * b.center -
          (((edivRound pRe cballScale : ℂ) + Complex.I * (edivRound pIm cballScale : ℂ)) /
            (cballScale : ℂ))‖ := norm_add_le _ _
    _ ≤ (prop : ℝ) / (cballScale : ℝ) + 1 / (cballScale : ℝ) := add_le_add hprop hround
    _ = ((prop + 1 : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring

/-- Power-of-two repeated squaring soundness for `CBall`. -/
theorem iterate_sq_contains (k : ℕ) {a : CBall} {x : ℂ} (hx : a.contains x) :
    (Nat.iterate (fun b ↦ b.mul b) k a).contains (x ^ (2 ^ k)) := by
  induction k with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, sq]
    exact mul_contains ih ih

private theorem fastSqrt_sq_le (n : ℕ) : fastSqrt n ^ 2 ≤ n := by
  unfold fastSqrt
  dsimp only
  split_ifs with h0 h1 h2 h3
  · simp [h0]
  · rw [sq]; exact h2.1
  · rw [sq]; exact Nat.sqrt_le n
  · rw [sq]; exact h3.1
  · rw [sq]; exact Nat.sqrt_le n

private theorem lt_succ_fastSqrt_sq (n : ℕ) : n < (fastSqrt n + 1) ^ 2 := by
  unfold fastSqrt
  dsimp only
  split_ifs with h0 h1 h2 h3
  · simp [h0]
  · rw [sq]; exact h2.2
  · rw [sq]; exact Nat.lt_succ_sqrt n
  · rw [sq]; exact h3.2
  · rw [sq]; exact Nat.lt_succ_sqrt n

private theorem fastSqrt_le_fastSqrt {a b : ℕ} (h : a ≤ b) : fastSqrt a ≤ fastSqrt b := by
  have hlt : fastSqrt a ^ 2 < (fastSqrt b + 1) ^ 2 :=
    lt_of_le_of_lt ((fastSqrt_sq_le a).trans h) (lt_succ_fastSqrt_sq b)
  have hlt' : fastSqrt a < fastSqrt b + 1 := by
    by_contra hle
    have hge : fastSqrt b + 1 ≤ fastSqrt a := Nat.le_of_not_lt hle
    exact absurd hlt (not_lt_of_ge (Nat.pow_le_pow_left hge 2))
  omega

private theorem norm_center_ge_sqrt_div (b : CBall) :
    ((fastSqrt (b.re.natAbs ^ 2 + b.im.natAbs ^ 2) : ℝ) / (cballScale : ℝ)) ≤ ‖b.center‖ := by
  rw [center_def, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ cballScale_pos.le
  have hns : ‖(b.re : ℂ) + Complex.I * (b.im : ℂ)‖ =
      Real.sqrt ((b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im,
      Complex.I_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
    ring_nf
  rw [hns]
  refine Real.le_sqrt_of_sq_le ?_
  have hnat : fastSqrt (b.re.natAbs ^ 2 + b.im.natAbs ^ 2) ^ 2 ≤
      b.re.natAbs ^ 2 + b.im.natAbs ^ 2 :=
    fastSqrt_sq_le _
  have hdz : ((b.re.natAbs ^ 2 + b.im.natAbs ^ 2 : ℕ) : ℤ) = b.re ^ 2 + b.im ^ 2 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
  have hdz_r : ((b.re.natAbs ^ 2 + b.im.natAbs ^ 2 : ℕ) : ℝ) = (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, hdz]; push_cast; rfl
  rw [← hdz_r]
  exact_mod_cast hnat

/-- Inverse soundness for `CBall` whenever `a.canInv = true`. -/
theorem inv_contains {a : CBall} (hcan : a.canInv = true) {x : ℂ} (hx : a.contains x) :
    a.inv.contains x⁻¹ := by
  have hlt : a.rad < fastSqrt (a.re.natAbs ^ 2 + a.im.natAbs ^ 2) := by
    simpa [canInv] using hcan
  set d := a.re.natAbs ^ 2 + a.im.natAbs ^ 2
  set l0 := fastSqrt d
  set l1 := l0 - a.rad
  have hl0_pos : 0 < l0 := Nat.zero_lt_of_lt hlt
  have hl1_pos : 0 < l1 := Nat.sub_pos_of_lt hlt
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    simp [l0, h0, fastSqrt] at hl0_pos
  have hS_pos := cballScale_pos
  have hS_ne := cballScale_c_ne
  have hl0_le : (l0 : ℝ) / (cballScale : ℝ) ≤ ‖a.center‖ := norm_center_ge_sqrt_div a
  have hl1_le : (l1 : ℝ) / (cballScale : ℝ) ≤ ‖x‖ := by
    have hsub : ‖a.center‖ - ‖x - a.center‖ ≤ ‖x‖ := by
      have htr : ‖a.center‖ ≤ ‖x‖ + ‖a.center - x‖ := by
        calc ‖a.center‖ = ‖x + (a.center - x)‖ := by ring_nf
          _ ≤ ‖x‖ + ‖a.center - x‖ := norm_add_le _ _
      rw [norm_sub_rev] at htr; linarith
    have hl1_r : (l1 : ℝ) = (l0 : ℝ) - (a.rad : ℝ) := by exact_mod_cast Nat.cast_sub hlt.le
    rw [hl1_r, sub_div]
    exact le_trans (sub_le_sub hl0_le hx) hsub
  have hc_pos : 0 < ‖a.center‖ := lt_of_lt_of_le
    (div_pos (Nat.cast_pos.mpr hl0_pos) hS_pos) hl0_le
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hl1_pos) hS_pos) hl1_le
  have hc_ne : a.center ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  have hprop : ‖x⁻¹ - a.center⁻¹‖ ≤
      (ceilDivNat (a.rad * cballScale ^ 2) (l0 * l1) : ℝ) / (cballScale : ℝ) := by
    have heq : x⁻¹ - a.center⁻¹ = (a.center - x) / (x * a.center) := by
      field_simp [hx_ne, hc_ne]
    rw [heq, norm_div, norm_mul, norm_sub_rev]
    have hden : ((l1 : ℝ) / (cballScale : ℝ)) * ((l0 : ℝ) / (cballScale : ℝ)) ≤
        ‖x‖ * ‖a.center‖ :=
      mul_le_mul hl1_le hl0_le (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hx_pos.le
    have hden_pos : 0 < ((l1 : ℝ) / (cballScale : ℝ)) * ((l0 : ℝ) / (cballScale : ℝ)) :=
      mul_pos (div_pos (Nat.cast_pos.mpr hl1_pos) hS_pos)
        (div_pos (Nat.cast_pos.mpr hl0_pos) hS_pos)
    have hstep1 : ‖x - a.center‖ / (‖x‖ * ‖a.center‖) ≤
        ((a.rad : ℝ) / (cballScale : ℝ)) /
          (((l1 : ℝ) / (cballScale : ℝ)) * ((l0 : ℝ) / (cballScale : ℝ))) := by
      rw [contains_def, radius_def] at hx
      exact div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hx hden_pos hden
    calc ‖x - a.center‖ / (‖x‖ * ‖a.center‖)
      _ ≤ ((a.rad : ℝ) / (cballScale : ℝ)) /
            (((l1 : ℝ) / (cballScale : ℝ)) * ((l0 : ℝ) / (cballScale : ℝ))) := hstep1
      _ = ((a.rad * cballScale ^ 2 : ℕ) : ℝ) / ((l0 * l1 : ℕ) : ℝ) / (cballScale : ℝ) := by
          push_cast
          field_simp [hS_pos.ne', (Nat.cast_pos.mpr hl0_pos).ne',
            (Nat.cast_pos.mpr hl1_pos).ne']
      _ ≤ (ceilDivNat (a.rad * cballScale ^ 2) (l0 * l1) : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ (Nat.mul_pos hl0_pos hl1_pos))
            hS_pos.le
  rw [contains_def, inv]
  dsimp only
  split_ifs with hcond
  · rw [center_def, radius_def]
    dsimp only
    set s2 : ℤ := (cballScale : ℤ) ^ 2
    set cRe := edivRound (a.re * s2) d
    set cIm := edivRound (-a.im * s2) d
    set prop := ceilDivNat (a.rad * cballScale ^ 2) (l0 * l1)
    have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd_c : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_r.ne'
    have hc_inv_eq : a.center⁻¹ =
        (((a.re * s2 : ℤ) : ℂ) + Complex.I * ((-a.im * s2 : ℤ) : ℂ)) /
          ((d : ℂ) * (cballScale : ℂ)) := by
      rw [center_def, inv_div]
      have hd_eq : (d : ℂ) = (a.re : ℂ) ^ 2 + (a.im : ℂ) ^ 2 := by
        have hdz : (d : ℤ) = a.re ^ 2 + a.im ^ 2 := by
          dsimp only [d]
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
        exact_mod_cast hdz
      have hnz : (a.re : ℂ) + Complex.I * (a.im : ℂ) ≠ 0 := fun h0 ↦ by
        apply hc_ne; rw [center_def, h0, zero_div]
      rw [div_eq_div_iff hnz (mul_ne_zero hd_c hS_ne), hd_eq]
      simp only [s2]; push_cast
      calc (cballScale : ℂ) * (((a.re : ℂ) ^ 2 + (a.im : ℂ) ^ 2) * (cballScale : ℂ))
        _ = ((a.re : ℂ) ^ 2 - (Complex.I ^ 2) * (a.im : ℂ) ^ 2) * (cballScale : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = (((a.re : ℂ) * (cballScale : ℂ) ^ 2) +
              Complex.I * (-(a.im : ℂ) * (cballScale : ℂ) ^ 2)) *
              ((a.re : ℂ) + Complex.I * (a.im : ℂ)) := by ring
    have hround : ‖a.center⁻¹ -
        (((cRe : ℂ) + Complex.I * (cIm : ℂ)) / (cballScale : ℂ))‖ ≤ 1 / (cballScale : ℝ) := by
      have hre := abs_div_sub_edivRound_le (a.re * s2) hd_pos
      have him := abs_div_sub_edivRound_le (-a.im * s2) hd_pos
      have heq : a.center⁻¹ - (((cRe : ℂ) + Complex.I * (cIm : ℂ)) / (cballScale : ℂ)) =
          (((((a.re * s2 : ℤ) : ℝ) / (d : ℝ) - (cRe : ℝ) : ℝ) : ℂ) +
            Complex.I * ((((-a.im * s2 : ℤ) : ℝ) / (d : ℝ) - (cIm : ℝ) : ℝ) : ℂ)) /
            (cballScale : ℂ) := by
        rw [hc_inv_eq]; push_cast; field_simp [hd_c, hS_ne]; ring
      rw [heq]
      exact (norm_cLit_div_scale_le hre him).trans_eq (by ring)
    calc ‖x⁻¹ - (((cRe : ℂ) + Complex.I * (cIm : ℂ)) / (cballScale : ℂ))‖
      _ = ‖(x⁻¹ - a.center⁻¹) +
            (a.center⁻¹ - (((cRe : ℂ) + Complex.I * (cIm : ℂ)) / (cballScale : ℂ)))‖ := by ring_nf
      _ ≤ ‖x⁻¹ - a.center⁻¹‖ +
            ‖a.center⁻¹ - (((cRe : ℂ) + Complex.I * (cIm : ℂ)) / (cballScale : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (prop : ℝ) / (cballScale : ℝ) + 1 / (cballScale : ℝ) := add_le_add hprop hround
      _ = ((prop + 1 : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring
  · exact False.elim (hcond (by simpa [d, l0] using hlt))

/-- Division soundness for `CBall` whenever `b.canInv = true`. -/
theorem div_contains {a b : CBall} (hcan : b.canInv = true) {x y : ℂ}
    (hx : a.contains x) (hy : b.contains y) :
    (a.div b).contains (x / y) := by
  rw [div, div_eq_mul_inv]
  exact mul_contains hx (inv_contains hcan hy)

/-- Strictly positive real part from `posRe`. -/
theorem posRe_spec {a : CBall} (h : a.posRe = true) {x : ℂ} (hx : a.contains x) : 0 < x.re := by
  have hlt : (a.rad : ℤ) < a.re := by simpa [posRe] using h
  have hle : |(x - a.center).re| ≤ a.radius := (Complex.abs_re_le_norm _).trans hx
  have hre : a.center.re = (a.re : ℝ) / (cballScale : ℝ) := by
    rw [center_def, show (cballScale : ℂ) = ((cballScale : ℝ) : ℂ) by norm_cast,
      Complex.div_ofReal_re]
    simp
  rw [Complex.sub_re, hre, radius_def, abs_le] at hle
  have hlt_r : (a.rad : ℝ) < (a.re : ℝ) := by exact_mod_cast hlt
  have hpos : 0 < ((a.re : ℝ) - (a.rad : ℝ)) / (cballScale : ℝ) :=
    div_pos (sub_pos.mpr hlt_r) cballScale_pos
  have hsub : (a.re : ℝ) / (cballScale : ℝ) - (a.rad : ℝ) / (cballScale : ℝ) =
      ((a.re : ℝ) - (a.rad : ℝ)) / (cballScale : ℝ) := by ring
  linarith

/-- Strictly negative real part from `negRe`. -/
theorem negRe_spec {a : CBall} (h : a.negRe = true) {x : ℂ} (hx : a.contains x) : x.re < 0 := by
  have hlt : a.re + (a.rad : ℤ) < 0 := by simpa [negRe] using h
  have hle : |(x - a.center).re| ≤ a.radius := (Complex.abs_re_le_norm _).trans hx
  have hre : a.center.re = (a.re : ℝ) / (cballScale : ℝ) := by
    rw [center_def, show (cballScale : ℂ) = ((cballScale : ℝ) : ℂ) by norm_cast,
      Complex.div_ofReal_re]
    simp
  rw [Complex.sub_re, hre, radius_def, abs_le] at hle
  have hlt_r : (a.re : ℝ) + (a.rad : ℝ) < 0 := by exact_mod_cast hlt
  have hneg : ((a.re : ℝ) + (a.rad : ℝ)) / (cballScale : ℝ) < 0 :=
    div_neg_of_neg_of_pos hlt_r cballScale_pos
  have hadd : (a.re : ℝ) / (cballScale : ℝ) + (a.rad : ℝ) / (cballScale : ℝ) =
      ((a.re : ℝ) + (a.rad : ℝ)) / (cballScale : ℝ) := by ring
  linarith

/-- Nonvanishing complex value from `neZero`. -/
theorem neZero_spec {a : CBall} (h : a.neZero = true) {x : ℂ} (hx : a.contains x) : x ≠ 0 := by
  have hlt : a.rad ^ 2 < a.re.natAbs ^ 2 + a.im.natAbs ^ 2 := by simpa [neZero] using h
  have hrad_lt : (a.rad : ℝ) < ‖(a.re : ℂ) + Complex.I * (a.im : ℂ)‖ := by
    have hns : ‖(a.re : ℂ) + Complex.I * (a.im : ℂ)‖ =
        Real.sqrt ((a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
        Complex.intCast_im, Complex.I_im, zero_mul, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      ring_nf
    rw [hns]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hdz : ((a.re.natAbs ^ 2 + a.im.natAbs ^ 2 : ℕ) : ℤ) = a.re ^ 2 + a.im ^ 2 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    have hdz_r : ((a.re.natAbs ^ 2 + a.im.natAbs ^ 2 : ℕ) : ℝ) =
        (a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, hdz]; push_cast; rfl
    rw [← hdz_r]
    exact_mod_cast hlt
  have hlt_c : a.radius < ‖a.center‖ := by
    rw [radius_def, center_def, norm_div, Complex.norm_natCast]
    exact div_lt_div_of_pos_right hrad_lt cballScale_pos
  intro hx0
  rw [contains_def, hx0, zero_sub, norm_neg] at hx
  linarith

/-- `canInv = true` implies `neZero = true`. -/
theorem neZero_of_canInv {a : CBall} (h : a.canInv = true) : a.neZero = true := by
  have hlt : a.rad < fastSqrt (a.re.natAbs ^ 2 + a.im.natAbs ^ 2) := by
    simpa [canInv] using h
  have hsq1 : a.rad ^ 2 < (fastSqrt (a.re.natAbs ^ 2 + a.im.natAbs ^ 2)) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by norm_num)
  have hsq2 : (fastSqrt (a.re.natAbs ^ 2 + a.im.natAbs ^ 2)) ^ 2 ≤
      a.re.natAbs ^ 2 + a.im.natAbs ^ 2 :=
    fastSqrt_sq_le _
  simpa [neZero] using lt_of_lt_of_le hsq1 hsq2

private theorem abs_sub_mid_div_le {v S : ℝ} {sLo sHi : ℕ} (hS : 0 < S)
    (hv_lo : (sLo : ℝ) / S ≤ v) (hv_hi : v ≤ (sHi : ℝ) / S) (hss : sLo ≤ sHi) :
    |v - (((sLo + sHi) / 2 : ℕ) : ℝ) / S| ≤
      ((sHi - (sLo + sHi) / 2 : ℕ) : ℝ) / S := by
  set mid := (sLo + sHi) / 2
  have hmid_lo : sLo ≤ mid := by omega
  have hmid_hi : mid ≤ sHi := by omega
  have hsym : mid - sLo ≤ sHi - mid := by omega
  have hleft : -((sHi - mid : ℕ) : ℝ) ≤ (sLo : ℝ) - (mid : ℝ) := by
    have : -((sHi - mid : ℕ) : ℤ) ≤ (sLo : ℤ) - (mid : ℤ) := by omega
    exact_mod_cast this
  have hright : (sHi : ℝ) - (mid : ℝ) ≤ ((sHi - mid : ℕ) : ℝ) := by
    have : (sHi : ℤ) - (mid : ℤ) ≤ ((sHi - mid : ℕ) : ℤ) := by omega
    exact_mod_cast this
  rw [abs_le]
  constructor
  · calc -(((sHi - mid : ℕ) : ℝ) / S) = (-((sHi - mid : ℕ) : ℝ)) / S := by ring
      _ ≤ ((sLo : ℝ) - (mid : ℝ)) / S := div_le_div_of_nonneg_right hleft hS.le
      _ = (sLo : ℝ) / S - (mid : ℝ) / S := by ring
      _ ≤ v - (mid : ℝ) / S := sub_le_sub_right hv_lo _
  · calc v - (mid : ℝ) / S ≤ (sHi : ℝ) / S - (mid : ℝ) / S := sub_le_sub_right hv_hi _
      _ = ((sHi : ℝ) - (mid : ℝ)) / S := by ring
      _ ≤ ((sHi - mid : ℕ) : ℝ) / S := div_le_div_of_nonneg_right hright hS.le

/-- Real square-root ball soundness when `a.posRe = true`. -/
theorem sqrtReal_contains {a : CBall} (hpos : a.posRe = true) {x : ℝ}
    (hx : a.contains (x : ℂ)) :
    a.sqrtReal.contains (Real.sqrt x : ℂ) := by
  have hlt : (a.rad : ℤ) < a.re := by simpa [posRe] using hpos
  have hle : |((x : ℂ) - a.center).re| ≤ a.radius := (Complex.abs_re_le_norm _).trans hx
  have hre : a.center.re = (a.re : ℝ) / (cballScale : ℝ) := by
    rw [center_def, show (cballScale : ℂ) = ((cballScale : ℝ) : ℂ) by norm_cast,
      Complex.div_ofReal_re]
    simp
  rw [Complex.sub_re, Complex.ofReal_re, hre, radius_def, abs_le] at hle
  have hlo_eq : (((a.re - (a.rad : ℤ)).toNat : ℕ) : ℝ) = (a.re : ℝ) - (a.rad : ℝ) := by
    have : (((a.re - (a.rad : ℤ)).toNat : ℕ) : ℤ) = a.re - (a.rad : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hhi_eq : (((a.re + (a.rad : ℤ)).toNat : ℕ) : ℝ) = (a.re : ℝ) + (a.rad : ℝ) := by
    have : (((a.re + (a.rad : ℤ)).toNat : ℕ) : ℤ) = a.re + (a.rad : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hx_lo : (((a.re - (a.rad : ℤ)).toNat : ℕ) : ℝ) / (cballScale : ℝ) ≤ x := by
    rw [hlo_eq, sub_div]; linarith
  have hx_hi : x ≤ (((a.re + (a.rad : ℤ)).toNat : ℕ) : ℝ) / (cballScale : ℝ) := by
    rw [hhi_eq, add_div]; linarith
  have hsLo_sq :
      (fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) : ℝ) ^ 2 ≤
        ((a.re - (a.rad : ℤ)).toNat * cballScale : ℝ) := by
    have : fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) ^ 2 ≤
        (a.re - (a.rad : ℤ)).toNat * cballScale :=
      fastSqrt_sq_le _
    exact_mod_cast this
  have hsHi_sq :
      ((a.re + (a.rad : ℤ)).toNat * cballScale : ℝ) <
        ((fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1 : ℕ) : ℝ) ^ 2 := by
    have : (a.re + (a.rad : ℤ)).toNat * cballScale <
        (fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1) ^ 2 :=
      lt_succ_fastSqrt_sq _
    exact_mod_cast this
  have hsLo_le :
      (fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) : ℝ) / (cballScale : ℝ) ≤
        Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) : ℝ) / (cballScale : ℝ)) ^ 2
      _ = (fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) : ℝ) ^ 2 /
            ((cballScale : ℝ) ^ 2) := by ring
      _ ≤ (((a.re - (a.rad : ℤ)).toNat * cballScale : ℕ) : ℝ) / ((cballScale : ℝ) ^ 2) := by
          push_cast at hsLo_sq ⊢
          exact div_le_div_of_nonneg_right hsLo_sq (sq_nonneg _)
      _ = ((a.re - (a.rad : ℤ)).toNat : ℝ) / (cballScale : ℝ) := by
          push_cast; field_simp [cballScale_pos.ne']
      _ ≤ x := hx_lo
  have hsHi_le :
      Real.sqrt x ≤
        ((fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1 : ℕ) : ℝ) /
          (cballScale : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) cballScale_pos.le, ?_⟩
    calc x ≤ ((a.re + (a.rad : ℤ)).toNat : ℝ) / (cballScale : ℝ) := hx_hi
      _ = (((a.re + (a.rad : ℤ)).toNat * cballScale : ℕ) : ℝ) / ((cballScale : ℝ) ^ 2) := by
          push_cast; field_simp [cballScale_pos.ne']
      _ ≤ ((fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1 : ℕ) : ℝ) ^ 2 /
            ((cballScale : ℝ) ^ 2) := by
          push_cast at hsHi_sq ⊢
          exact div_le_div_of_nonneg_right hsHi_sq.le (sq_nonneg _)
      _ = (((fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1 : ℕ) : ℝ) /
            (cballScale : ℝ)) ^ 2 := by ring
  have hsLo_le_sHi :
      fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale) ≤
        fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1 := by
    have hle_lohi : (a.re - (a.rad : ℤ)).toNat ≤ (a.re + (a.rad : ℤ)).toNat := by omega
    exact le_trans (fastSqrt_le_fastSqrt (Nat.mul_le_mul_right _ hle_lohi)) (Nat.le_succ _)
  have hmid := abs_sub_mid_div_le cballScale_pos hsLo_le hsHi_le hsLo_le_sHi
  set sLo := fastSqrt ((a.re - (a.rad : ℤ)).toNat * cballScale)
  set sHi := fastSqrt ((a.re + (a.rad : ℤ)).toNat * cballScale) + 1
  set mid := (sLo + sHi) / 2
  rw [contains_def, sqrtReal]
  dsimp only
  split_ifs
  rw [center_def, radius_def]
  dsimp only
  have hgoal : (Real.sqrt x : ℂ) -
      (((mid : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) / (cballScale : ℂ) =
      (((Real.sqrt x - (mid : ℝ) / (cballScale : ℝ) : ℝ) : ℂ)) := by
    simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hgoal, Complex.norm_real, Real.norm_eq_abs]
  exact hmid

/-- Fifth-degree Taylor polynomial containment for `CBall`. -/
theorem taylorSix_contains {w : CBall} {z : ℂ} (hz : w.contains z) :
    (taylorSix w).contains (taylorExpSix z) := by
  rw [taylorSix, taylorExpSix_def]
  have hw2 := mul_contains hz hz
  have hw3 := mul_contains hw2 hz
  have hw4 := mul_contains hw2 hw2
  have hw5 := mul_contains hw4 hz
  rw [show z ^ 2 = z * z by ring, show z ^ 3 = (z * z) * z by ring,
    show z ^ 4 = (z * z) * (z * z) by ring, show z ^ 5 = ((z * z) * (z * z)) * z by ring]
  exact add_contains
    (add_contains (add_contains (add_contains (add_contains one_contains hz)
      (divNat_contains (by norm_num) hw2))
      (divNat_contains (by norm_num) hw3))
      (divNat_contains (by norm_num) hw4))
    (divNat_contains (by norm_num) hw5)

private theorem ceil_norm_pow_six {ub : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ (ub : ℝ) / (cballScale : ℝ)) :
    r ^ 6 * (1 / 360) ≤ (tailBound6 ub : ℝ) / (cballScale : ℝ) := by
  rw [tailBound6]
  set ub2 := ceilDivNat (ub * ub) cballScale
  set ub3 := ceilDivNat (ub2 * ub) cballScale
  set ub6 := ceilDivNat (ub3 * ub3) cballScale
  have hS := cballScale_pos
  have h2 : r ^ 2 ≤ (ub2 : ℝ) / (cballScale : ℝ) := by
    calc r ^ 2 ≤ ((ub : ℝ) / (cballScale : ℝ)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      _ = ((ub * ub : ℕ) : ℝ) / (cballScale : ℝ) / (cballScale : ℝ) := by push_cast; ring
      _ ≤ (ub2 : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ cballScale_nat_pos) hS.le
  have h3 : r ^ 3 ≤ (ub3 : ℝ) / (cballScale : ℝ) := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ ((ub2 : ℝ) / (cballScale : ℝ)) * ((ub : ℝ) / (cballScale : ℝ)) :=
          mul_le_mul h2 hr hr0 (div_nonneg (Nat.cast_nonneg _) hS.le)
      _ = ((ub2 * ub : ℕ) : ℝ) / (cballScale : ℝ) / (cballScale : ℝ) := by push_cast; ring
      _ ≤ (ub3 : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ cballScale_nat_pos) hS.le
  have h6 : r ^ 6 ≤ (ub6 : ℝ) / (cballScale : ℝ) := by
    calc r ^ 6 = r ^ 3 * r ^ 3 := by ring
      _ ≤ ((ub3 : ℝ) / (cballScale : ℝ)) * ((ub3 : ℝ) / (cballScale : ℝ)) :=
          mul_le_mul h3 h3 (pow_nonneg hr0 3) (div_nonneg (Nat.cast_nonneg _) hS.le)
      _ = ((ub3 * ub3 : ℕ) : ℝ) / (cballScale : ℝ) / (cballScale : ℝ) := by push_cast; ring
      _ ≤ (ub6 : ℝ) / (cballScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_ceilDivNat_div _ cballScale_nat_pos) hS.le
  calc r ^ 6 * (1 / 360)
    _ ≤ ((ub6 : ℝ) / (cballScale : ℝ)) * (1 / 360) :=
        mul_le_mul_of_nonneg_right h6 (by norm_num)
    _ = ((ub6 : ℝ) / (360 : ℝ)) / (cballScale : ℝ) := by ring
    _ ≤ (ceilDivNat ub6 360 : ℝ) / (cballScale : ℝ) :=
        div_le_div_of_nonneg_right (div_le_ceilDivNat_div ub6 (by norm_num)) hS.le

/-- Complex exponential ball soundness whenever `2 * (a.divNat 512).normUb ≤ cballScale`. -/
theorem exp_contains {a : CBall} (hub : 2 * (a.divNat 512).normUb ≤ cballScale)
    {z : ℂ} (hz : a.contains z) :
    a.exp.contains (Complex.exp z) := by
  set sub := a.divNat 512
  have hsub : sub.contains (z / (512 : ℕ)) := divNat_contains (by norm_num) hz
  have hnorm_ub : ‖z / (512 : ℕ)‖ ≤ (sub.normUb : ℝ) / (cballScale : ℝ) :=
    norm_le_normUb hsub
  have hub_half : (sub.normUb : ℝ) / (cballScale : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) * (sub.normUb : ℝ) ≤ (cballScale : ℝ) := by exact_mod_cast hub
    rw [div_le_iff₀ cballScale_pos]; linarith
  have h72 : ‖z / (512 : ℕ)‖ ≤ 7 / 2 := hnorm_ub.trans (hub_half.trans (by norm_num))
  have htail : ‖Complex.exp (z / (512 : ℕ)) - taylorExpSix (z / (512 : ℕ))‖ ≤
      (tailBound6 sub.normUb : ℝ) / (cballScale : ℝ) :=
    (norm_exp_sub_taylorExpSix h72).trans (ceil_norm_pow_six (norm_nonneg _) hnorm_ub)
  have ht := taylorSix_contains hsub
  have hbase : a.expBase.contains (Complex.exp (z / (512 : ℕ))) := by
    rw [expBase, contains_def, center_def, radius_def]
    dsimp only
    rw [contains_def, center_def, radius_def] at ht
    set t := taylorSix sub
    set tail := tailBound6 sub.normUb
    calc ‖Complex.exp (z / (512 : ℕ)) - ((t.re : ℂ) + Complex.I * (t.im : ℂ)) / (cballScale : ℂ)‖
      _ = ‖(Complex.exp (z / (512 : ℕ)) - taylorExpSix (z / (512 : ℕ))) +
            (taylorExpSix (z / (512 : ℕ)) -
              ((t.re : ℂ) + Complex.I * (t.im : ℂ)) / (cballScale : ℂ))‖ := by ring_nf
      _ ≤ ‖Complex.exp (z / (512 : ℕ)) - taylorExpSix (z / (512 : ℕ))‖ +
            ‖taylorExpSix (z / (512 : ℕ)) -
              ((t.re : ℂ) + Complex.I * (t.im : ℂ)) / (cballScale : ℂ)‖ := norm_add_le _ _
      _ ≤ (tail : ℝ) / (cballScale : ℝ) + (t.rad : ℝ) / (cballScale : ℝ) := add_le_add htail ht
      _ = ((t.rad + tail : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring
  have hexp_pow : Complex.exp z = (Complex.exp (z / (512 : ℕ))) ^ (2 ^ 9) := by
    rw [← Complex.exp_nat_mul]
    congr 1; norm_num; ring
  rw [exp, hexp_pow]
  exact iterate_sq_contains 9 hbase

end CBall

/-! ### Section 3: Matrix Exponential Ball Arithmetic Soundness -/

namespace Mat4Ball

/-- Entrywise containment predicate `M.contains A` for `4 × 4` complex matrices. -/
def contains (M : Mat4Ball) (A : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j, (M i j).contains (A i j)

theorem contains_def (M : Mat4Ball) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    M.contains A ↔ ∀ i j, (M i j).contains (A i j) := Iff.rfl

/-- Zero matrix containment. -/
theorem matZero_contains : contains matZero 0 := fun _ _ ↦ CBall.zero_contains

/-- Identity matrix containment. -/
theorem matId_contains : contains matId 1 := fun i j ↦ by
  dsimp only [matId]; split_ifs with h
  · subst h; simpa using CBall.one_contains
  · simpa [Matrix.one_apply_ne h] using CBall.zero_contains

/-- Matrix addition containment. -/
theorem matAdd_contains {M N : Mat4Ball} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : contains M A) (hB : contains N B) :
    contains (matAdd M N) (A + B) := fun i j ↦
  CBall.add_contains (hA i j) (hB i j)

/-- Matrix subtraction containment. -/
theorem matSub_contains {M N : Mat4Ball} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : contains M A) (hB : contains N B) :
    contains (matSub M N) (A - B) := fun i j ↦
  CBall.sub_contains (hA i j) (hB i j)

/-- Matrix division by a positive natural number containment. -/
theorem matDivNat_contains {d : ℕ} (hd : 0 < d) {M : Mat4Ball} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : contains M A) :
    contains (matDivNat M d) ((d : ℝ)⁻¹ • A) := fun i j ↦ by
  have heq : (((d : ℝ)⁻¹ • A) i j) = A i j / (d : ℂ) := by
    simp [Matrix.smul_apply, Complex.real_smul, div_eq_inv_mul]
  rw [heq]; exact CBall.divNat_contains hd (hA i j)

/-- Matrix multiplication containment. -/
theorem matMul_contains {M N : Mat4Ball} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : contains M A) (hB : contains N B) :
    contains (matMul M N) (A * B) := fun i j ↦ by
  rw [matMul, Matrix.mul_apply, Fin.sum_univ_four]
  rw [show A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j =
      (A i 0 * B 0 j + A i 1 * B 1 j) + (A i 2 * B 2 j + A i 3 * B 3 j) by ring]
  exact CBall.add_contains
    (CBall.add_contains (CBall.mul_contains (hA i 0) (hB 0 j))
      (CBall.mul_contains (hA i 1) (hB 1 j)))
    (CBall.add_contains (CBall.mul_contains (hA i 2) (hB 2 j))
      (CBall.mul_contains (hA i 3) (hB 3 j)))

section OperatorNorm

open scoped Matrix.Norms.Operator NNReal

private theorem norm_le_opNormUb {M : Mat4Ball} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : contains M A) :
    ‖A‖ ≤ (M.opNormUb : ℝ) / (cballScale : ℝ) := by
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : Fin 4) :
      ((∑ j : Fin 4, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ (M.rowNormUb i : ℝ) / (cballScale : ℝ) := by
    simp only [coe_nnNorm, Fin.sum_univ_four, rowNormUb, NNReal.coe_add]
    have h0 := CBall.norm_le_normUb (hA i 0)
    have h1 := CBall.norm_le_normUb (hA i 1)
    have h2 := CBall.norm_le_normUb (hA i 2)
    have h3 := CBall.norm_le_normUb (hA i 3)
    push_cast; simp only [add_div]; linarith
  have hbound : (Finset.univ.sup fun i : Fin 4 ↦ ∑ j : Fin 4, ‖A i j‖₊) ≤
      ⟨(M.opNormUb : ℝ) / (cballScale : ℝ),
        div_nonneg (Nat.cast_nonneg _) CBall.cballScale_pos.le⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    change ((∑ j : Fin 4, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ (M.opNormUb : ℝ) / (cballScale : ℝ)
    have hle : M.rowNormUb i ≤ M.opNormUb := by
      fin_cases i <;> simp [opNormUb, le_max_iff]
    exact (hrow i).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) CBall.cballScale_pos.le)
  exact hbound

private theorem seven_twenty_mul_pow_le_factorial (k : ℕ) :
    720 * 7 ^ k ≤ (k + 6).factorial := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (720 * 7 ^ n) 7, Nat.add_right_comm, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem norm_exp_sub_taylor6_matrix {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : ‖B‖ ≤ 1 / 2) :
    ‖NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m‖ ≤
      ‖B‖ ^ 6 * (1 / 360) := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hshift_sum : HasSum (fun k : ℕ ↦ (((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6))
      (NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) := by
    rw [sub_eq_add_neg]
    exact (hasSum_nat_add_iff' 6).mpr hsum
  have hshift_norm : Summable fun k : ℕ ↦ ‖(((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6)‖ :=
    hshift_sum.summable.norm
  have htail_le (k : ℕ) : ‖(((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6)‖ ≤
      (‖B‖ ^ 6 / 720) * (1 / 2 : ℝ) ^ k := by
    have hsm : ‖(((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6)‖ =
        (((k + 6).factorial : ℝ)⁻¹) * ‖B ^ (k + 6)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ‖B ^ (k + 6)‖ ≤ ‖B‖ ^ (k + 6) := norm_pow_le' _ (Nat.succ_pos _)
    have hfac_r : (720 : ℝ) * (7 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) := by
      exact_mod_cast seven_twenty_mul_pow_le_factorial k
    have hpowB : ‖B‖ ^ (k + 6) = ‖B‖ ^ 6 * ‖B‖ ^ k := by rw [pow_add]; ring
    have hhalf : ‖B‖ ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hB k
    calc ‖(((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6)‖
      _ = (((k + 6).factorial : ℝ)⁻¹) * ‖B ^ (k + 6)‖ := hsm
      _ ≤ (((k + 6).factorial : ℝ)⁻¹) * ‖B‖ ^ (k + 6) := by gcongr
      _ ≤ (720 * (7 : ℝ) ^ k)⁻¹ * ‖B‖ ^ (k + 6) := by gcongr
      _ = (‖B‖ ^ 6 / 720) * (‖B‖ / 7) ^ k := by rw [hpowB, div_pow]; ring
      _ ≤ (‖B‖ ^ 6 / 720) * ((1 / 2 : ℝ) / 7) ^ k := by gcongr
      _ ≤ (‖B‖ ^ 6 / 720) * (1 / 2 : ℝ) ^ k := by gcongr <;> norm_num
  have hgeom : HasSum (fun k : ℕ ↦ (‖B‖ ^ 6 / 720) * (1 / 2 : ℝ) ^ k)
      ((‖B‖ ^ 6 / 720) * 2) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hg
    exact hg.mul_left (‖B‖ ^ 6 / 720)
  have hbound := norm_tsum_le_tsum_norm hshift_norm
  erw [hshift_sum.tsum_eq] at hbound
  have htsum_le : ∑' k : ℕ, ‖(((k + 6).factorial : ℝ)⁻¹) • B ^ (k + 6)‖ ≤
      ∑' k : ℕ, (‖B‖ ^ 6 / 720) * (1 / 2 : ℝ) ^ k :=
    Summable.tsum_le_tsum htail_le hshift_norm hgeom.summable
  rw [hgeom.tsum_eq] at htsum_le
  exact (hbound.trans htsum_le).trans_eq (by ring)

private theorem matTaylorSix_contains {M : Mat4Ball} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : contains M B) :
    contains (matTaylorSix M) (∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) := by
  have hP0 : contains matId (B ^ 0) := by rw [pow_zero]; exact matId_contains
  have hP1 : contains M (B ^ 1) := by rw [pow_one]; exact hB
  have hP2 : contains (matMul M M) (B ^ 2) := by rw [sq]; exact matMul_contains hB hB
  have hP3 : contains (matMul (matMul M M) M) (B ^ 3) := by
    rw [pow_succ]; exact matMul_contains hP2 hB
  have hP4 : contains (matMul (matMul M M) (matMul M M)) (B ^ 4) := by
    rw [show B ^ 4 = B ^ 2 * B ^ 2 by rw [← pow_add]]
    exact matMul_contains hP2 hP2
  have hP5 : contains (matMul (matMul (matMul M M) (matMul M M)) M) (B ^ 5) := by
    rw [pow_succ]; exact matMul_contains hP4 hB
  have hsum_eq : (∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) =
      ((((((B ^ 0 + B ^ 1) + ((2 : ℝ)⁻¹ • B ^ 2)) + ((6 : ℝ)⁻¹ • B ^ 3)) +
        ((24 : ℝ)⁻¹ • B ^ 4)) + ((120 : ℝ)⁻¹ • B ^ 5))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    norm_num [Nat.cast_ofNat]
  rw [hsum_eq, matTaylorSix]
  exact matAdd_contains (matAdd_contains (matAdd_contains (matAdd_contains
    (matAdd_contains hP0 hP1) (matDivNat_contains (by norm_num) hP2))
    (matDivNat_contains (by norm_num) hP3))
    (matDivNat_contains (by norm_num) hP4))
    (matDivNat_contains (by norm_num) hP5)

private theorem iterate_matMul_contains (k : ℕ) {M : Mat4Ball} {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : contains M X) :
    contains (Nat.iterate (fun Y ↦ matMul Y Y) k M) (X ^ (2 ^ k)) := by
  induction k with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul, sq]
    exact matMul_contains ih ih

private theorem matrix_exp_two_pow_smul (k : ℕ) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    NormedSpace.exp (((2 ^ k : ℕ) : ℝ) • B) = NormedSpace.exp B ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Matrix.exp_eq_mul_exp_half]
    have heq : (1 / 2 : ℝ) • (((2 ^ (n + 1) : ℕ) : ℝ) • B) = ((2 ^ n : ℕ) : ℝ) • B := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [heq, ih, pow_succ, pow_mul, sq]

/-- Soundness of scaling-and-squaring `4 × 4` matrix exponential ball enclosure whenever
`2 * (matDivNat M (2 ^ k)).opNormUb ≤ cballScale`. -/
theorem matExpPow2_contains (k : ℕ) {M : Mat4Ball} {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hub : 2 * (matDivNat M (2 ^ k)).opNormUb ≤ cballScale) (hA : contains M A) :
    contains (matExpPow2 k M) (NormedSpace.exp A) := by
  have hd_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set B_ball := matDivNat M (2 ^ k)
  set B : Matrix (Fin 4) (Fin 4) ℂ := ((2 ^ k : ℕ) : ℝ)⁻¹ • A
  have hB : contains B_ball B := matDivNat_contains hd_pos hA
  have hnorm_B : ‖B‖ ≤ (B_ball.opNormUb : ℝ) / (cballScale : ℝ) := norm_le_opNormUb hB
  have hB_half : ‖B‖ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) * (B_ball.opNormUb : ℝ) ≤ (cballScale : ℝ) := by exact_mod_cast hub
    exact hnorm_B.trans ((div_le_iff₀ CBall.cballScale_pos).mpr (by linarith))
  have htail_mat :
      ‖NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m‖ ≤
        ‖B‖ ^ 6 * (1 / 360) := norm_exp_sub_taylor6_matrix hB_half
  set tail := CBall.tailBound6 B_ball.opNormUb
  have htail_entry (i j : Fin 4) :
      ‖(NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j‖ ≤
        (tail : ℝ) / (cballScale : ℝ) :=
    (Matrix.norm_apply_le_linfty_opNorm _ i j).trans
      (htail_mat.trans (CBall.ceil_norm_pow_six (norm_nonneg _) hnorm_B))
  have hT := matTaylorSix_contains hB
  have hbase : contains (matExpBase k M) (NormedSpace.exp B) := fun i j ↦ by
    have hij := hT i j
    rw [matExpBase, CBall.contains_def, CBall.center_def, CBall.radius_def]
    dsimp only
    rw [CBall.contains_def, CBall.center_def, CBall.radius_def] at hij
    set T := matTaylorSix B_ball
    have hsub : (NormedSpace.exp B) i j -
        (((T i j).re : ℂ) + Complex.I * ((T i j).im : ℂ)) / (cballScale : ℂ) =
        (NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j +
        ((∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j -
          (((T i j).re : ℂ) + Complex.I * ((T i j).im : ℂ)) / (cballScale : ℂ)) := by
      simp [Matrix.sub_apply]
    rw [hsub]
    calc ‖(NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j +
          ((∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j -
            (((T i j).re : ℂ) + Complex.I * ((T i j).im : ℂ)) / (cballScale : ℂ))‖
      _ ≤ ‖(NormedSpace.exp B - ∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j‖ +
            ‖(∑ m ∈ Finset.range 6, ((m.factorial : ℝ)⁻¹) • B ^ m) i j -
              (((T i j).re : ℂ) + Complex.I * ((T i j).im : ℂ)) / (cballScale : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (tail : ℝ) / (cballScale : ℝ) + ((T i j).rad : ℝ) / (cballScale : ℝ) :=
          add_le_add (htail_entry i j) hij
      _ = (((T i j).rad + tail : ℕ) : ℝ) / (cballScale : ℝ) := by push_cast; ring
  have hA_eq : (((2 ^ k : ℕ) : ℝ) • B) = A := by
    rw [smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hd_pos.ne' : ((2 ^ k : ℕ) : ℝ) ≠ 0), one_smul]
  rw [matExpPow2, ← hA_eq, matrix_exp_two_pow_smul k B]
  exact iterate_matMul_contains k hbase

end OperatorNorm

end Mat4Ball

end

end Papers.arxiv_2605_14702
