module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# Real Algebraic Field and Second-Order Cone Dual Certificate Verifier

This module defines exact arithmetic and verified rational interval enclosures in the real
algebraic ring $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$, the finite branch grammar for all
$599$ closed second-order cone models, the kernel-decidable dual certificate verifier, and the
soundness theorems proving that every verified closed model has polygonal chain length strictly
greater than $1.0048$.

## Main declarations

- `Papers.arxiv_2606_14625.KInt`: exact arithmetic in $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$
  and certified integer interval bounds `KInt.lowerScaled`, `KInt.upperScaled`.
- `Papers.arxiv_2606_14625.BranchKind`, `Papers.arxiv_2606_14625.VarTag`,
  `Papers.arxiv_2606_14625.buildBranchModel`: canonical finite branch grammar and closed
  second-order cone constraint generator across all $599$ models.
- `Papers.arxiv_2606_14625.DualWitness`, `Papers.arxiv_2606_14625.verifyDualWitness`:
  kernel-checkable sparse dual certificate verifier in $\mathbb{Z}[\sqrt{2}, \sqrt{3}, \sqrt{6}]$.
- `Papers.arxiv_2606_14625.verifyDualWitness_sound`: soundness of exact dual certificates for
  polygonal chain lower bounds, together with `Papers.arxiv_2606_14625.listAll_append` for
  combining verified witness sub-batches.

## Source correspondence

- Appendix A.4 (`thm:socp-cert`, `prop:dual-certificate`, `app:interval-cert`,
  `app:raw-order-cert`): exact algebraic dual certificate verification and perturbation lower-bound
  theorem.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14625

open Real

/-! ### Exact arithmetic in `Z[sqrt 2, sqrt 3, sqrt 6]` -/

/-- Exact element `c0 + c2 * sqrt 2 + c3 * sqrt 3 + c6 * sqrt 6` of the ring
`Z[sqrt 2, sqrt 3, sqrt 6]`. -/
@[ext]
structure KInt where
  /-- Rational integer coefficient. -/
  c0 : Int
  /-- Coefficient of `sqrt 2`. -/
  c2 : Int
  /-- Coefficient of `sqrt 3`. -/
  c3 : Int
  /-- Coefficient of `sqrt 6`. -/
  c6 : Int
  deriving DecidableEq, Repr

namespace KInt

/-- Additive identity in `KInt`. -/
def zero : KInt := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity in `KInt`. -/
def one : KInt := ⟨1, 0, 0, 0⟩

/-- Embedding of an integer into `KInt`. -/
def ofInt (n : Int) : KInt := ⟨n, 0, 0, 0⟩

/-- Addition in `KInt`. -/
def add (x y : KInt) : KInt :=
  ⟨x.c0 + y.c0, x.c2 + y.c2, x.c3 + y.c3, x.c6 + y.c6⟩

/-- Negation in `KInt`. -/
def neg (x : KInt) : KInt :=
  ⟨-x.c0, -x.c2, -x.c3, -x.c6⟩

/-- Subtraction in `KInt`. -/
def sub (x y : KInt) : KInt :=
  ⟨x.c0 - y.c0, x.c2 - y.c2, x.c3 - y.c3, x.c6 - y.c6⟩

/-- Multiplication in `KInt` using `sqrt 2 * sqrt 3 = sqrt 6`. -/
def mul (x y : KInt) : KInt :=
  ⟨x.c0 * y.c0 + 2 * (x.c2 * y.c2) + 3 * (x.c3 * y.c3) + 6 * (x.c6 * y.c6),
   x.c0 * y.c2 + x.c2 * y.c0 + 3 * (x.c3 * y.c6 + x.c6 * y.c3),
   x.c0 * y.c3 + x.c3 * y.c0 + 2 * (x.c2 * y.c6 + x.c6 * y.c2),
   x.c0 * y.c6 + x.c6 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2⟩

/-- Real evaluation of an element of `KInt`. -/
noncomputable def toReal (x : KInt) : ℝ :=
  (x.c0 : ℝ) + (x.c2 : ℝ) * Real.sqrt 2 + (x.c3 : ℝ) * Real.sqrt 3 +
    (x.c6 : ℝ) * Real.sqrt 6

@[simp, grind =]
theorem toReal_zero : zero.toReal = 0 := by
  simp [toReal, zero]

@[simp, grind =]
theorem toReal_one : one.toReal = 1 := by
  simp [toReal, one]

@[simp, grind =]
theorem toReal_ofInt (n : Int) : (ofInt n).toReal = (n : ℝ) := by
  simp [toReal, ofInt]

@[simp, grind =]
theorem toReal_add (x y : KInt) : (x.add y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add, Int.cast_add]
  ring

@[simp, grind =]
theorem toReal_neg (x : KInt) : x.neg.toReal = -x.toReal := by
  simp only [toReal, neg, Int.cast_neg]
  ring

@[simp, grind =]
theorem toReal_sub (x y : KInt) : (x.sub y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub, Int.cast_sub]
  ring

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt6_sq : Real.sqrt 6 ^ 2 = 6 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt2_mul_sqrt3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma sqrt2_mul_sqrt6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← sqrt2_mul_sqrt3]
  have h : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 3) = Real.sqrt 2 ^ 2 * Real.sqrt 3 := by ring
  rw [h, sqrt2_sq]

private lemma sqrt3_mul_sqrt6 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
  rw [← sqrt2_mul_sqrt3]
  have h : Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = Real.sqrt 3 ^ 2 * Real.sqrt 2 := by ring
  rw [h, sqrt3_sq]

@[simp, grind =]
theorem toReal_mul (x y : KInt) : (x.mul y).toReal = x.toReal * y.toReal := by
  simp only [toReal, mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    (x.c0 : ℝ) * y.c0 + 2 * ((x.c2 : ℝ) * y.c2) + 3 * ((x.c3 : ℝ) * y.c3) +
        6 * ((x.c6 : ℝ) * y.c6) +
      ((x.c0 : ℝ) * y.c2 + (x.c2 : ℝ) * y.c0 +
        3 * ((x.c3 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c3)) * Real.sqrt 2 +
      ((x.c0 : ℝ) * y.c3 + (x.c3 : ℝ) * y.c0 +
        2 * ((x.c2 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c2)) * Real.sqrt 3 +
      ((x.c0 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c0 +
        (x.c2 : ℝ) * y.c3 + (x.c3 : ℝ) * y.c2) * Real.sqrt 6
      = (x.c0 : ℝ) * y.c0 + (x.c2 : ℝ) * y.c2 * Real.sqrt 2 ^ 2 +
          (x.c3 : ℝ) * y.c3 * Real.sqrt 3 ^ 2 + (x.c6 : ℝ) * y.c6 * Real.sqrt 6 ^ 2 +
          ((x.c0 : ℝ) * y.c2 + (x.c2 : ℝ) * y.c0) * Real.sqrt 2 +
          ((x.c3 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c3) * (Real.sqrt 3 * Real.sqrt 6) +
          ((x.c0 : ℝ) * y.c3 + (x.c3 : ℝ) * y.c0) * Real.sqrt 3 +
          ((x.c2 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c2) * (Real.sqrt 2 * Real.sqrt 6) +
          ((x.c0 : ℝ) * y.c6 + (x.c6 : ℝ) * y.c0) * Real.sqrt 6 +
          ((x.c2 : ℝ) * y.c3 + (x.c3 : ℝ) * y.c2) * (Real.sqrt 2 * Real.sqrt 3) := by
            rw [sqrt2_sq, sqrt3_sq, sqrt6_sq, sqrt3_mul_sqrt6, sqrt2_mul_sqrt6, sqrt2_mul_sqrt3]
            ring
    _ = ((x.c0 : ℝ) + x.c2 * Real.sqrt 2 + x.c3 * Real.sqrt 3 + x.c6 * Real.sqrt 6) *
          ((y.c0 : ℝ) + y.c2 * Real.sqrt 2 + y.c3 * Real.sqrt 3 + y.c6 * Real.sqrt 6) := by ring

/-- Fixed decimal scaling factor `10^16` for certified interval arithmetic. -/
def scalePow : Int := 10000000000000000

/-- Lower integer bound for `10^16 * sqrt 2`. -/
def sq2Lo : Int := 14142135623730950

/-- Upper integer bound for `10^16 * sqrt 2`. -/
def sq2Hi : Int := 14142135623730952

/-- Lower integer bound for `10^16 * sqrt 3`. -/
def sq3Lo : Int := 17320508075688772

/-- Upper integer bound for `10^16 * sqrt 3`. -/
def sq3Hi : Int := 17320508075688774

/-- Lower integer bound for `10^16 * sqrt 6`. -/
def sq6Lo : Int := 24494897427831780

/-- Upper integer bound for `10^16 * sqrt 6`. -/
def sq6Hi : Int := 24494897427831782

private lemma sqrt_enclosure {k : ℝ} (hk : 0 ≤ k) {lo hi : Int}
    (hlo : (lo : ℝ) ^ 2 ≤ (scalePow : ℝ) ^ 2 * k)
    (hhi : (scalePow : ℝ) ^ 2 * k ≤ (hi : ℝ) ^ 2)
    (hhi_pos : 0 ≤ (hi : ℝ)) :
    (lo : ℝ) ≤ (scalePow : ℝ) * Real.sqrt k ∧
      (scalePow : ℝ) * Real.sqrt k ≤ (hi : ℝ) := by
  have hs_pos : (0 : ℝ) ≤ (scalePow : ℝ) * Real.sqrt k := by
    refine mul_nonneg ?_ (Real.sqrt_nonneg k)
    norm_num [scalePow]
  have hsq : ((scalePow : ℝ) * Real.sqrt k) ^ 2 = (scalePow : ℝ) ^ 2 * k := by
    rw [mul_pow, Real.sq_sqrt hk]
  exact ⟨le_of_sq_le_sq (hsq ▸ hlo) hs_pos, le_of_sq_le_sq (hsq ▸ hhi) hhi_pos⟩

private lemma sq2_bounds :
    (sq2Lo : ℝ) ≤ (scalePow : ℝ) * Real.sqrt 2 ∧
      (scalePow : ℝ) * Real.sqrt 2 ≤ (sq2Hi : ℝ) :=
  sqrt_enclosure (by norm_num) (by norm_num [sq2Lo, scalePow])
    (by norm_num [sq2Hi, scalePow]) (by norm_num [sq2Hi])

private lemma sq3_bounds :
    (sq3Lo : ℝ) ≤ (scalePow : ℝ) * Real.sqrt 3 ∧
      (scalePow : ℝ) * Real.sqrt 3 ≤ (sq3Hi : ℝ) :=
  sqrt_enclosure (by norm_num) (by norm_num [sq3Lo, scalePow])
    (by norm_num [sq3Hi, scalePow]) (by norm_num [sq3Hi])

private lemma sq6_bounds :
    (sq6Lo : ℝ) ≤ (scalePow : ℝ) * Real.sqrt 6 ∧
      (scalePow : ℝ) * Real.sqrt 6 ≤ (sq6Hi : ℝ) :=
  sqrt_enclosure (by norm_num) (by norm_num [sq6Lo, scalePow])
    (by norm_num [sq6Hi, scalePow]) (by norm_num [sq6Hi])

/-- Certified lower integer bound for `10^16 * x.toReal`. -/
def lowerScaled (x : KInt) : Int :=
  scalePow * x.c0 +
    (if 0 ≤ x.c2 then x.c2 * sq2Lo else x.c2 * sq2Hi) +
    (if 0 ≤ x.c3 then x.c3 * sq3Lo else x.c3 * sq3Hi) +
    (if 0 ≤ x.c6 then x.c6 * sq6Lo else x.c6 * sq6Hi)

/-- Certified upper integer bound for `10^16 * x.toReal`. -/
def upperScaled (x : KInt) : Int :=
  scalePow * x.c0 +
    (if 0 ≤ x.c2 then x.c2 * sq2Hi else x.c2 * sq2Lo) +
    (if 0 ≤ x.c3 then x.c3 * sq3Hi else x.c3 * sq3Lo) +
    (if 0 ≤ x.c6 then x.c6 * sq6Hi else x.c6 * sq6Lo)

private lemma mul_interval_bounds (c lo hi : Int) {r : ℝ}
    (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) :
    ((if 0 ≤ c then c * lo else c * hi : Int) : ℝ) ≤ (c : ℝ) * r ∧
      (c : ℝ) * r ≤ ((if 0 ≤ c then c * hi else c * lo : Int) : ℝ) := by
  by_cases hc : 0 ≤ c
  · have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [hc, ↓reduceIte, Int.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hlo hcr, mul_le_mul_of_nonneg_left hhi hcr⟩
  · have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    simp only [hc, ↓reduceIte, Int.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left hhi hcr, mul_le_mul_of_nonpos_left hlo hcr⟩

/-- Soundness of `KInt.lowerScaled`. -/
theorem lowerScaled_le (x : KInt) :
    (x.lowerScaled : ℝ) ≤ (scalePow : ℝ) * x.toReal := by
  have h2 := (mul_interval_bounds x.c2 sq2Lo sq2Hi sq2_bounds.1 sq2_bounds.2).1
  have h3 := (mul_interval_bounds x.c3 sq3Lo sq3Hi sq3_bounds.1 sq3_bounds.2).1
  have h6 := (mul_interval_bounds x.c6 sq6Lo sq6Hi sq6_bounds.1 sq6_bounds.2).1
  simp only [lowerScaled, toReal, Int.cast_add, Int.cast_mul]
  linarith

/-- Soundness of `KInt.upperScaled`. -/
theorem le_upperScaled (x : KInt) :
    (scalePow : ℝ) * x.toReal ≤ (x.upperScaled : ℝ) := by
  have h2 := (mul_interval_bounds x.c2 sq2Lo sq2Hi sq2_bounds.1 sq2_bounds.2).2
  have h3 := (mul_interval_bounds x.c3 sq3Lo sq3Hi sq3_bounds.1 sq3_bounds.2).2
  have h6 := (mul_interval_bounds x.c6 sq6Lo sq6Hi sq6_bounds.1 sq6_bounds.2).2
  simp only [upperScaled, toReal, Int.cast_add, Int.cast_mul]
  linarith

end KInt

/-! ### Algebraic constants in `12 * Z[sqrt 2, sqrt 3, sqrt 6]` -/

/-- Exact `12 * 1` in `KInt`. -/
def kOne12 : KInt := ⟨12, 0, 0, 0⟩

/-- Exact `-12` in `KInt`. -/
def kNegOne12 : KInt := ⟨-12, 0, 0, 0⟩

/-- Exact `12 * b = 8 + 2 * sqrt 3` in `KInt`. -/
def kB12 : KInt := ⟨8, 0, 2, 0⟩

/-- Exact `-12 * b = -8 - 2 * sqrt 3` in `KInt`. -/
def kNegB12 : KInt := ⟨-8, 0, -2, 0⟩

/-- Exact `12 * tan 30° = 4 * sqrt 3` in `KInt`. -/
def kTan30_12 : KInt := ⟨0, 0, 4, 0⟩

/-- Exact `-12 * tan 30° = -4 * sqrt 3` in `KInt`. -/
def kNegTan30_12 : KInt := ⟨0, 0, -4, 0⟩

/-- Exact `12 * tan 60° = 12 * sqrt 3` in `KInt`. -/
def kTan60_12 : KInt := ⟨0, 0, 12, 0⟩

/-- Exact `-12 * tan 60° = -12 * sqrt 3` in `KInt`. -/
def kNegTan60_12 : KInt := ⟨0, 0, -12, 0⟩

/-- Exact `12 * tan 75° = 24 + 12 * sqrt 3` in `KInt`. -/
def kTan75_12 : KInt := ⟨24, 0, 12, 0⟩

/-- Exact `-12 * tan 75° = -24 - 12 * sqrt 3` in `KInt`. -/
def kNegTan75_12 : KInt := ⟨-24, 0, -12, 0⟩

/-- Exact `12 * cos 30° = 6 * sqrt 3` in `KInt`. -/
def kCos30_12 : KInt := ⟨0, 0, 6, 0⟩

/-- Exact `-12 * cos 30° = -6 * sqrt 3` in `KInt`. -/
def kNegCos30_12 : KInt := ⟨0, 0, -6, 0⟩

/-- Exact `12 * sin 30° = 6` in `KInt`. -/
def kSin30_12 : KInt := ⟨6, 0, 0, 0⟩

/-- Exact `-12 * sin 30° = -6` in `KInt`. -/
def kNegSin30_12 : KInt := ⟨-6, 0, 0, 0⟩

/-- Exact `12 * cos 75° = -3 * sqrt 2 + 3 * sqrt 6` in `KInt`. -/
def kCos75_12 : KInt := ⟨0, -3, 0, 3⟩

/-- Exact `-12 * cos 75° = 3 * sqrt 2 - 3 * sqrt 6` in `KInt`. -/
def kNegCos75_12 : KInt := ⟨0, 3, 0, -3⟩

/-- Exact `12 * sin 75° = 3 * sqrt 2 + 3 * sqrt 6` in `KInt`. -/
def kSin75_12 : KInt := ⟨0, 3, 0, 3⟩

/-- Exact `-12 * sin 75° = -3 * sqrt 2 - 3 * sqrt 6` in `KInt`. -/
def kNegSin75_12 : KInt := ⟨0, -3, 0, -3⟩

/-! ### Branch grammar and closed SOCP constraint generator -/

/-- Variable tags in the normalized coordinate system (point indices scaled by `2`). -/
inductive VarTag where
  /-- Horizontal coordinate `x_k` of contact point `P_{k2/2}` (`k2 ≠ -6`). -/
  | px (k2 : Int)
  /-- Vertical coordinate `y_k` of contact point `P_{k2/2}` (`k2 ≠ -6, 6`). -/
  | py (k2 : Int)
  /-- Floor anchor horizontal coordinate `x_L`. -/
  | xL
  /-- Floor anchor horizontal coordinate `x_R`. -/
  | xR
  /-- Left wall anchor vertical coordinate `y_S`. -/
  | yS
  /-- Right wall anchor vertical coordinate `y_T`. -/
  | yT
  /-- Left ceiling anchor horizontal coordinate `x_U`. -/
  | xU
  /-- Right ceiling anchor horizontal coordinate `x_V`. -/
  | xV
  /-- Wedge anchor horizontal coordinate `x_W`. -/
  | xW
  /-- Wedge anchor vertical coordinate `y_W`. -/
  | yW
  deriving DecidableEq, Repr

/-- Closed second-order cone model specification with `12`-scaled `KInt` constraint rows. -/
structure BranchModel where
  /-- Number of scalar coordinate variables. -/
  numVars : Nat
  /-- Polygonal chain segments `(dx_row, dy_row)` with unit integer coefficients. -/
  segments : List (List (Nat × Int) × List (Nat × Int))
  /-- Homogeneous affine equality rows `a_k · z = 0` (scaled by `12`). -/
  eqs12 : List (List (Nat × KInt))
  /-- Affine inequality rows `(g_l, d_l)` for `g_l · z + d_l ≥ 0` (scaled by `12`). -/
  ineqs12 : List (List (Nat × KInt) × KInt)
  deriving DecidableEq, Repr

/-- Exact algebraic dual certificate for a closed `BranchModel`. -/
structure DualWitness where
  /-- Common positive integer denominator of the dual vector. -/
  den : Nat
  /-- Segment dual pairs `(D * q_{j,x}, D * q_{j,y})`. -/
  qVecs : List (KInt × KInt)
  /-- Scaled equality multipliers `D * λ_k`. -/
  lambdas : List KInt
  /-- Sparse active inequality multipliers `(l, D * μ_l)`. -/
  mus : List (Nat × KInt)
  deriving DecidableEq, Repr

/-- Index lookup helper in a `VarTag` table. -/
def varIndex (vars : List VarTag) (v : VarTag) : Option Nat :=
  vars.findIdx? (· == v)

/-- Encodes a symbolic linear form `∑ (v, c) * v` as a sparse indexed row. -/
def encodeRow (vars : List VarTag) (terms : List (VarTag × KInt)) : List (Nat × KInt) :=
  terms.filterMap fun (v, c) => (varIndex vars v).map (·, c)

/-- Encodes a coordinate difference `v2 - v1` between optional coordinates. -/
def encodeDiff (vars : List VarTag) (v1 v2 : Option VarTag) : List (Nat × Int) :=
  let t2 := match v2 with
    | some v => match varIndex vars v with | some i => [(i, 1)] | none => []
    | none => []
  let t1 := match v1 with
    | some v => match varIndex vars v with | some i => [(i, -1)] | none => []
    | none => []
  t2 ++ t1

/-- Horizontal coordinate variable tag of doubled index `k2` (`none` for `k2 = -6`). -/
def pxOpt (k2 : Int) : Option VarTag :=
  if k2 == -6 then none else some (.px k2)

/-- Vertical coordinate variable tag of doubled index `k2` (`none` for `k2 = ±6`). -/
def pyOpt (k2 : Int) : Option VarTag :=
  if k2 == -6 || k2 == 6 then none else some (.py k2)

/-- Builds the canonical variable ordering for a branch configuration. -/
def buildVarList (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) : List VarTag :=
  let base := pts2.foldl (fun acc k2 =>
    let acc1 := match pxOpt k2 with
      | some vx => if acc.contains vx then acc else acc ++ [vx]
      | none => acc
    match pyOpt k2 with
    | some vy => if acc1.contains vy then acc1 else acc1 ++ [vy]
    | none => acc1) []
  let addOpt (b : Bool) (v : VarTag) (acc : List VarTag) : List VarTag :=
    if b && !acc.contains v then acc ++ [v] else acc
  base
    |> addOpt hasY0 (.py 0)
    |> addOpt hasXmin6 (.px (-12))
    |> addOpt hasXmax6 (.px 12)
    |> addOpt hasL .xL
    |> addOpt hasR .xR
    |> addOpt hasS .yS
    |> addOpt hasT .yT
    |> addOpt hasU .xU
    |> addOpt hasV .xV
    |> addOpt hasW .xW
    |> addOpt hasW .yW

/-- Builds the polygonal segment rows for consecutive contacts in `pts2`. -/
def buildSegRows (vars : List VarTag) :
    List Int → List (List (Nat × Int) × List (Nat × Int))
  | k1 :: k2 :: rest =>
      (encodeDiff vars (pxOpt k1) (pxOpt k2), encodeDiff vars (pyOpt k1) (pyOpt k2)) ::
        buildSegRows vars (k2 :: rest)
  | _ => []

/-- Point `P_k` lies on the `30°` side of `T_L`. -/
def rowOnlineL (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kTan30_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.xL, kNegTan30_12)]

/-- Point `P_k` lies on the `150°` side of `T_R`. -/
def rowOnlineR (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kNegTan30_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.xR, kTan30_12)]

/-- Point `P_k` lies on the `120°` side of `T_S`. -/
def rowOnlineS (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kNegTan60_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.px (-12), kTan60_12), (.yS, kOne12)]

/-- Point `P_k` lies on the `60°` side of `T_T`. -/
def rowOnlineT (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kTan60_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.px 12, kNegTan60_12), (.yT, kOne12)]

/-- Point `P_k` lies on the left steep side of `T_W`. -/
def rowOnlineWl (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kTan75_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.xW, kNegTan75_12), (.yW, kOne12)]

/-- Point `P_k` lies on the right steep side of `T_W`. -/
def rowOnlineWr (vars : List VarTag) (k2 : Int) : List (Nat × KInt) :=
  encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kNegTan75_12)] | none => []) ++
    (match pyOpt k2 with | some vy => [(vy, kNegOne12)] | none => []) ++
    [(.xW, kTan75_12), (.yW, kOne12)]

/-- Point `P_{-4}` lies on the `-30°` side of `T_U`. -/
def rowOnlineU (vars : List VarTag) : List (Nat × KInt) :=
  encodeRow vars
    [(.px (-8), kNegTan30_12), (.py (-8), kNegOne12), (.py 0, kOne12), (.xU, kTan30_12)]

/-- Point `P_4` lies on the `30°` side of `T_V`. -/
def rowOnlineV (vars : List VarTag) : List (Nat × KInt) :=
  encodeRow vars
    [(.px 8, kTan30_12), (.py 8, kNegOne12), (.py 0, kOne12), (.xV, kNegTan30_12)]

/-- Floor escape row `d(L P_k, 30°) ≥ b`. -/
def rowFarL (vars : List VarTag) (k2 : Int) : List (Nat × KInt) × KInt :=
  (encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kCos30_12)] | none => []) ++
    [(.xL, kNegCos30_12)] ++
    (match pyOpt k2 with | some vy => [(vy, kSin30_12)] | none => []), kNegB12)

/-- Floor escape row `d(R P_k, 150°) ≥ b`. -/
def rowFarR (vars : List VarTag) (k2 : Int) : List (Nat × KInt) × KInt :=
  (encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kNegCos30_12)] | none => []) ++
    [(.xR, kCos30_12)] ++
    (match pyOpt k2 with | some vy => [(vy, kSin30_12)] | none => []), kNegB12)

/-- Ceiling escape row `d(U P_5, -30°) ≥ b`. -/
def rowFarU (vars : List VarTag) : List (Nat × KInt) × KInt :=
  (encodeRow vars
    [(.px 10, kCos30_12), (.xU, kNegCos30_12), (.py 10, kNegSin30_12), (.py 0, kSin30_12)],
    kNegB12)

/-- Ceiling escape row `d(V P_{-5}, -150°) ≥ b`. -/
def rowFarV (vars : List VarTag) : List (Nat × KInt) × KInt :=
  (encodeRow vars
    [(.px (-10), kNegCos30_12), (.xV, kCos30_12), (.py (-10), kNegSin30_12),
     (.py 0, kSin30_12)], kNegB12)

/-- Wedge escape row `d(W P_k, -75°) ≥ b`. -/
def rowFarWr (vars : List VarTag) (k2 : Int) : List (Nat × KInt) × KInt :=
  (encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kCos75_12)] | none => []) ++
    [(.xW, kNegCos75_12)] ++
    (match pyOpt k2 with | some vy => [(vy, kNegSin75_12)] | none => []) ++
    [(.yW, kSin75_12)], kNegB12)

/-- Wedge escape row `d(W P_k, -105°) ≥ b`. -/
def rowFarWl (vars : List VarTag) (k2 : Int) : List (Nat × KInt) × KInt :=
  (encodeRow vars <|
    (match pxOpt k2 with | some vx => [(vx, kNegCos75_12)] | none => []) ++
    [(.xW, kCos75_12)] ++
    (match pyOpt k2 with | some vy => [(vy, kNegSin75_12)] | none => []) ++
    [(.yW, kSin75_12)], kNegB12)

/-- Standard support half-plane and gauge inequalities shared across canonical placements. -/
def buildSupportInequalities (vars : List VarTag) (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool) :
    List (List (Nat × KInt) × KInt) :=
  let yNonneg := pts2.filterMap fun k2 =>
    (pyOpt k2).map fun vy => (encodeRow vars [(vy, kOne12)], KInt.zero)
  let x3Nonneg := if pts2.contains 6 then [(encodeRow vars [(.px 6, kOne12)], KInt.zero)] else []
  let y0Bounds := if !hasY0 then [] else
    let upper := pts2.filterMap fun k2 =>
      (pyOpt k2).bind fun vy =>
        if vy == .py 0 then none
        else some (encodeRow vars [(.py 0, kOne12), (vy, kNegOne12)], KInt.zero)
    upper ++ [(encodeRow vars [(.py 0, kOne12)], KInt.zero)]
  let xmin6Bounds := if !hasXmin6 then [] else
    pts2.filterMap fun k2 =>
      if k2 == -12 then none
      else some (encodeRow vars <|
        [(.px (-12), kNegOne12)] ++
        (match pxOpt k2 with | some vx => [(vx, kOne12)] | none => []), KInt.zero)
  let xmax6Bounds := if !hasXmax6 then [] else
    pts2.filterMap fun k2 =>
      if k2 == 12 then none
      else some (encodeRow vars <|
        [(.px 12, kOne12)] ++
        (match pxOpt k2 with | some vx => [(vx, kNegOne12)] | none => []), KInt.zero)
  let hpForPoint (k2 : Int) : List (List (Nat × KInt) × KInt) :=
    let vxOpt := pxOpt k2
    let vyOpt := pyOpt k2
    (if !hasL then [] else [(encodeRow vars <|
      [(.xL, kNegTan30_12)] ++
      (match vxOpt with | some vx => [(vx, kTan30_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero)]) ++
    (if !hasR then [] else [(encodeRow vars <|
      [(.xR, kTan30_12)] ++
      (match vxOpt with | some vx => [(vx, kNegTan30_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero)]) ++
    (if !hasS then [] else [(encodeRow vars <|
      [(.px (-12), kTan60_12), (.yS, kOne12)] ++
      (match vxOpt with | some vx => [(vx, kNegTan60_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero)]) ++
    (if !hasT then [] else [(encodeRow vars <|
      [(.px 12, kNegTan60_12), (.yT, kOne12)] ++
      (match vxOpt with | some vx => [(vx, kTan60_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero)]) ++
    (if !hasU then [] else [(encodeRow vars <|
      [(.py 0, kNegOne12), (.xU, kNegTan30_12)] ++
      (match vxOpt with | some vx => [(vx, kTan30_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kOne12)] | none => []), KInt.zero)]) ++
    (if !hasV then [] else [(encodeRow vars <|
      [(.py 0, kNegOne12), (.xV, kTan30_12)] ++
      (match vxOpt with | some vx => [(vx, kNegTan30_12)] | none => []) ++
      (match vyOpt with | some vy => [(vy, kOne12)] | none => []), KInt.zero)]) ++
    (if !hasW then [] else
      [(encodeRow vars <|
        [(.xW, kNegTan75_12), (.yW, kOne12)] ++
        (match vxOpt with | some vx => [(vx, kTan75_12)] | none => []) ++
        (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero),
       (encodeRow vars <|
        [(.xW, kTan75_12), (.yW, kOne12)] ++
        (match vxOpt with | some vx => [(vx, kNegTan75_12)] | none => []) ++
        (match vyOpt with | some vy => [(vy, kNegOne12)] | none => []), KInt.zero)])
  yNonneg ++ x3Nonneg ++ y0Bounds ++ xmin6Bounds ++ xmax6Bounds ++ (pts2.flatMap hpForPoint)

/-- Builds a full closed `BranchModel` from its chain, active placements, equations, and
branch-specific escape/guard inequalities. -/
def assembleModel (pts2 : List Int)
    (hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW : Bool)
    (mkEqs : List VarTag → List (List (Nat × KInt)))
    (mkIneqs : List VarTag → List (List (Nat × KInt) × KInt)) : BranchModel :=
  let vars := buildVarList pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
  let segs := buildSegRows vars pts2
  let eqs := mkEqs vars
  let ineqs := mkIneqs vars ++
    buildSupportInequalities vars pts2 hasY0 hasXmin6 hasXmax6 hasL hasR hasS hasT hasU hasV hasW
  ⟨vars.length, segs, eqs, ineqs⟩

/-- Enumeration of all canonical and raw-order branch models in the proof tree. -/
inductive BranchKind where
  | case11a
  | case11b
  | case11c
  | case12
  | case13
  | case21 (rightOrder : List Int)
  | case22 (leftAlt : Bool) (rightOrder : List Int)
  | case3 (leftOrder rightOrder : List Int)
  deriving DecidableEq, Repr

/-- Builds the canonical `BranchModel` for any `BranchKind`. -/
def buildBranchModel : BranchKind → BranchModel
  | .case11a =>
      assembleModel [-12, -7, -6, -5, -4, -2, 2, 4, 5, 6, 7, 12]
        false true true true true true true false false true
        (fun v => [rowOnlineL v (-2), rowOnlineR v 2, rowOnlineT v (-4), rowOnlineS v 4,
          rowOnlineWl v (-5), rowOnlineWr v 5])
        (fun v => [
          (encodeRow v [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
          (encodeRow v [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
          (encodeRow v [(.yT, kOne12)], kNegB12),
          (encodeRow v [(.yS, kOne12)], kNegB12),
          rowFarR v (-4), rowFarL v 4, rowFarWr v 7, rowFarWl v (-7)])
  | .case11b =>
      assembleModel [-13, -12, -6, -4, -2, 2, 4, 6, 7, 12]
        false true true true true true true false false true
        (fun v => [rowOnlineL v (-2), rowOnlineR v 2, rowOnlineT v (-4), rowOnlineS v 4,
          rowOnlineWl v (-13)])
        (fun v => [
          (encodeRow v [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
          (encodeRow v [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
          (encodeRow v [(.yT, kOne12)], kNegB12),
          (encodeRow v [(.yS, kOne12)], kNegB12),
          rowFarR v (-4), rowFarL v 4, rowFarWr v 7])
  | .case11c =>
      assembleModel [-13, -12, -6, -4, -2, 2, 4, 6, 12, 13]
        false true true true true true true false false true
        (fun v => [rowOnlineL v (-2), rowOnlineR v 2, rowOnlineT v (-4), rowOnlineS v 4,
          rowOnlineWl v (-13), rowOnlineWr v 13])
        (fun v => [
          (encodeRow v [(.px 12, kOne12), (.xL, kNegOne12)], kNegB12),
          (encodeRow v [(.xR, kOne12), (.px (-12), kNegOne12)], kNegB12),
          (encodeRow v [(.yT, kOne12)], kNegB12),
          (encodeRow v [(.yS, kOne12)], kNegB12),
          rowFarR v (-4), rowFarL v 4, rowFarWl v (-13), rowFarWr v 13])
  | .case12 =>
      assembleModel [-6, -4, -2, 2, 6, 14]
        false false false true true false false false false false
        (fun v => [rowOnlineL v (-2), rowOnlineR v 2])
        (fun v => [rowFarR v (-4), rowFarL v 14])
  | .case13 =>
      assembleModel [-14, -6, -2, 2, 6, 14]
        false false false true true false false false false false
        (fun v => [rowOnlineL v (-2), rowOnlineR v 2])
        (fun v => [rowFarR v (-14), rowFarL v 14])
  | .case21 rp =>
      assembleModel ([-10, -6, -4, -2, 0, 6] ++ rp)
        true false false true true false false false true false
        (fun v => [rowOnlineL v (-2), rowOnlineR v 16, rowOnlineV v])
        (fun v => [rowFarR v (-4), rowFarL v 14, rowFarV v])
  | .case22 leftAlt rp =>
      let lp : List Int := if leftAlt then [-12, -14, -6] else [-14, -12, -6]
      assembleModel (lp ++ [-2, 0, 6] ++ rp)
        true true false true true false false false true false
        (fun v => [rowOnlineL v (-2), rowOnlineR v 16, rowOnlineV v])
        (fun v => [
          rowFarR v (-14), rowFarL v 14,
          (encodeRow v [(.xV, kOne12), (.px (-12), kNegOne12)], kNegB12)])
  | .case3 lp rp =>
      assembleModel (lp ++ [-6, 0, 6] ++ rp)
        true false false true true false false true true false
        (fun v => [rowOnlineL v (-16), rowOnlineR v 16, rowOnlineU v, rowOnlineV v])
        (fun v => [rowFarR v (-14), rowFarL v 14, rowFarU v, rowFarV v])

/-! ### Kernel-decidable exact dual certificate verifier and soundness -/

/-- Pure structural optional lookup on a `List`. -/
def getListAt? {α : Type*} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getListAt? xs n

/-- Sum of integer coefficients attached to variable index `v` in a sparse integer row. -/
def rowCoeffInt (v : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, c) :: rest =>
      let tail := rowCoeffInt v rest
      if i == v then c + tail else tail

/-- Sum of `KInt` coefficients attached to variable index `v` in a sparse `KInt` row. -/
def rowCoeffK (v : Nat) : List (Nat × KInt) → KInt
  | [] => KInt.zero
  | (i, c) :: rest =>
      let tail := rowCoeffK v rest
      if i == v then c.add tail else tail

/-- Check that every dual segment vector `q_j = Q_j / D` satisfies `‖Q_j‖² ≤ D²`. -/
def checkSegmentNorms (denSqScaled : Int) : List (KInt × KInt) → Bool
  | [] => true
  | (qx, qy) :: rest =>
      let n2 := (qx.mul qx).add (qy.mul qy)
      (n2.upperScaled <= denSqScaled) && checkSegmentNorms denSqScaled rest

/-- Segment stationarity contribution `12 * ∑_j (S_{j,x}[v] Q_{j,x} + S_{j,y}[v] Q_{j,y})`
at variable `v`. -/
def segStationarityAt (v : Nat) :
    List (List (Nat × Int) × List (Nat × Int)) → List (KInt × KInt) → KInt
  | (sx, sy) :: srest, (qx, qy) :: qrest =>
      let cx := rowCoeffInt v sx
      let cy := rowCoeffInt v sy
      let tx := if cx == 0 then KInt.zero else qx.mul (KInt.ofInt (12 * cx))
      let ty := if cy == 0 then KInt.zero else qy.mul (KInt.ofInt (12 * cy))
      (tx.add ty).add (segStationarityAt v srest qrest)
  | _, _ => KInt.zero

/-- Equality stationarity contribution `∑_k a_k[v] Λ_k` at `v`. -/
def eqStationarityAt (v : Nat) : List (List (Nat × KInt)) → List KInt → KInt
  | row :: rrest, lam :: lrest =>
      let c := rowCoeffK v row
      let t := if c == KInt.zero then KInt.zero else c.mul lam
      t.add (eqStationarityAt v rrest lrest)
  | _, _ => KInt.zero

/-- Inequality stationarity contribution `∑_{(l, M) ∈ μ} g_l[v] M` at `v`. -/
def ineqStationarityAt (v : Nat) (ineqs : List (List (Nat × KInt) × KInt)) :
    List (Nat × KInt) → KInt
  | [] => KInt.zero
  | (lIdx, mu) :: rest =>
      let tail := ineqStationarityAt v ineqs rest
      match getListAt? ineqs lIdx with
      | none => tail
      | some (row, _) =>
          let c := rowCoeffK v row
          if c == KInt.zero then tail else (c.mul mu).add tail

/-- Validate all inequality multipliers `M_l ≥ 0`, index bounds,
and dual objective `-∑ d_{12,l} M_l`. -/
def checkDualObjective (ineqs : List (List (Nat × KInt) × KInt)) :
    List (Nat × KInt) → Option KInt
  | [] => some KInt.zero
  | (lIdx, mu) :: rest =>
      if mu.lowerScaled < 0 then none
      else match getListAt? ineqs lIdx with
        | none => none
        | some (_, d12) =>
            match checkDualObjective ineqs rest with
            | none => none
            | some restObj => some ((mu.mul d12.neg).add restObj)

/-- Pre-resolve active inequality indices `(lIdx, mu)` against `ineqs` once before
looping over variable indices `v`. -/
def resolveIneqs (ineqs : List (List (Nat × KInt) × KInt)) :
    List (Nat × KInt) → List (List (Nat × KInt) × KInt)
  | [] => []
  | (lIdx, mu) :: rest =>
      match getListAt? ineqs lIdx with
      | none => resolveIneqs ineqs rest
      | some (row, _) => (row, mu) :: resolveIneqs ineqs rest

/-- Pre-resolved inequality stationarity contribution at variable index `v`. -/
def resolvedIneqStationarityAt (v : Nat) :
    List (List (Nat × KInt) × KInt) → KInt
  | [] => KInt.zero
  | (row, mu) :: rest =>
      let tail := resolvedIneqStationarityAt v rest
      let c := rowCoeffK v row
      if c == KInt.zero then tail else (c.mul mu).add tail

/-- Verify exact stationarity `segStationarityAt v = eqStationarityAt v + ineqStationarityAt v`
for all variable indices `v < n`. -/
def checkAllStationarityVars (m : BranchModel) (w : DualWitness) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let lhs := segStationarityAt n m.segments w.qVecs
      let rhs := (eqStationarityAt n m.eqs12 w.lambdas).add
        (ineqStationarityAt n m.ineqs12 w.mus)
      (lhs == rhs) && checkAllStationarityVars m w n

/-- Fast kernel stationarity check using pre-resolved active inequality rows. -/
def checkAllStationarityVarsFast (segs : List (List (Nat × Int) × List (Nat × Int)))
    (qs : List (KInt × KInt)) (eqs : List (List (Nat × KInt))) (lams : List KInt)
    (resIneqs : List (List (Nat × KInt) × KInt)) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let lhs := segStationarityAt n segs qs
      let rhs := (eqStationarityAt n eqs lams).add (resolvedIneqStationarityAt n resIneqs)
      (lhs == rhs) && checkAllStationarityVarsFast segs qs eqs lams resIneqs n

/-- Kernel-decidable exact certificate checker for `DualWitness` against `BranchModel`.
Verifies:
1. `w.den > 0` and exact block dimensions match `m`;
2. every segment dual vector `q_j = Q_j / D` satisfies the upper interval enclosure `‖q_j‖₂² ≤ 1`;
3. every active inequality multiplier `μ_l = M_l / D` satisfies the lower enclosure `μ_l ≥ 0`;
4. exact stationarity `∑ (12 S_j)ᵀ Q_j = ∑ (12 a_k) Λ_k + ∑ (12 g_l) M_l` in `KInt`;
5. strict lower bound `-∑ d_{12,l} M_l > (10048 / 10000) * 12 * D`. -/
def verifyDualWitness (m : BranchModel) (w : DualWitness) : Bool :=
  if w.den == 0 then false
  else if w.qVecs.length != m.segments.length then false
  else if w.lambdas.length != m.eqs12.length then false
  else
    let denInt : Int := Int.ofNat w.den
    let denSqScaled : Int := KInt.scalePow * (denInt * denInt)
    if !checkSegmentNorms denSqScaled w.qVecs then false
    else
      match checkDualObjective m.ineqs12 w.mus with
      | none => false
      | some objVal =>
          let resIneqs := resolveIneqs m.ineqs12 w.mus
          checkAllStationarityVarsFast m.segments w.qVecs m.eqs12 w.lambdas resIneqs m.numVars &&
            (10048 * 12 * KInt.scalePow * denInt < 10000 * objVal.lowerScaled)

/-- Real evaluation of an integer sparse linear row. -/
noncomputable def evalIntRow (z : Nat → ℝ) (row : List (Nat × Int)) : ℝ :=
  (row.map fun (i, c) => (c : ℝ) * z i).sum

/-- Real evaluation of a `KInt` sparse linear row. -/
noncomputable def evalKRow (z : Nat → ℝ) (row : List (Nat × KInt)) : ℝ :=
  (row.map fun (i, c) => c.toReal * z i).sum

/-- Feasibility predicate for a closed `BranchModel`. -/
def ModelFeasible (m : BranchModel) (z : Nat → ℝ) : Prop :=
  (∀ row ∈ m.eqs12, evalKRow z row = 0) ∧
    (∀ entry ∈ m.ineqs12, 0 ≤ evalKRow z entry.1 + entry.2.toReal)

/-- Total Euclidean polygonal chain length of a `BranchModel`. -/
noncomputable def modelChainLength (m : BranchModel) (z : Nat → ℝ) : ℝ :=
  (m.segments.map fun (sx, sy) => Real.sqrt (evalIntRow z sx ^ 2 + evalIntRow z sy ^ 2)).sum

private lemma getListAt?_mem {α : Type*} {xs : List α} {i : Nat} {x : α}
    (h : getListAt? xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a rest ih =>
      cases i with
      | zero =>
          simp only [getListAt?, Option.some.injEq] at h
          exact h ▸ List.mem_cons_self
      | succ k =>
          exact List.mem_cons_of_mem a (ih h)

private lemma sum_rowCoeffInt (z : Nat → ℝ) (N : Nat) (row : List (Nat × Int))
    (hb : ∀ p ∈ row, p.1 < N) :
    (∑ v ∈ Finset.range N, (rowCoeffInt v row : ℝ) * z v) = evalIntRow z row := by
  induction row with
  | nil => simp [rowCoeffInt, evalIntRow]
  | cons p rest ih =>
      rcases p with ⟨i, c⟩
      have hi : i < N := hb (i, c) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hb q (by simp [hq])
      have hsplit :
          (∑ v ∈ Finset.range N, (rowCoeffInt v ((i, c) :: rest) : ℝ) * z v) =
            (∑ v ∈ Finset.range N, (if i == v then (c : ℝ) * z v else 0)) +
            (∑ v ∈ Finset.range N, (rowCoeffInt v rest : ℝ) * z v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [rowCoeffInt]
        split_ifs <;> push_cast <;> ring
      have hsingle : (∑ v ∈ Finset.range N, (if i == v then (c : ℝ) * z v else 0)) =
          (c : ℝ) * z i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro v _ hvi
          simp [beq_iff_eq, Ne.symm hvi]
        · intro hni
          exact absurd (Finset.mem_range.mpr hi) hni
      rw [hsplit, hsingle, ih hrest]
      simp [evalIntRow]

private lemma sum_rowCoeffK (z : Nat → ℝ) (N : Nat) (row : List (Nat × KInt))
    (hb : ∀ p ∈ row, p.1 < N) :
    (∑ v ∈ Finset.range N, (rowCoeffK v row).toReal * z v) = evalKRow z row := by
  induction row with
  | nil => simp [rowCoeffK, evalKRow]
  | cons p rest ih =>
      rcases p with ⟨i, c⟩
      have hi : i < N := hb (i, c) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hb q (by simp [hq])
      have hsplit :
          (∑ v ∈ Finset.range N, (rowCoeffK v ((i, c) :: rest)).toReal * z v) =
            (∑ v ∈ Finset.range N, (if i == v then c.toReal * z v else 0)) +
            (∑ v ∈ Finset.range N, (rowCoeffK v rest).toReal * z v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [rowCoeffK]
        split_ifs
        · simp only [KInt.toReal_add]; ring
        · ring
      have hsingle : (∑ v ∈ Finset.range N, (if i == v then c.toReal * z v else 0)) =
          c.toReal * z i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro v _ hvi
          simp [beq_iff_eq, Ne.symm hvi]
        · intro hni
          exact absurd (Finset.mem_range.mpr hi) hni
      rw [hsplit, hsingle, ih hrest]
      simp [evalKRow]

private lemma sum_segStationarity (z : Nat → ℝ) (N : Nat)
    (segs : List (List (Nat × Int) × List (Nat × Int))) (qs : List (KInt × KInt))
    (hb : ∀ s ∈ segs, (∀ p ∈ s.1, p.1 < N) ∧ (∀ p ∈ s.2, p.1 < N)) :
    (∑ v ∈ Finset.range N, (segStationarityAt v segs qs).toReal * z v) =
      12 * (List.zipWith (fun (sx, sy) (qx, qy) =>
        qx.toReal * evalIntRow z sx + qy.toReal * evalIntRow z sy) segs qs).sum := by
  induction segs generalizing qs with
  | nil => simp [segStationarityAt]
  | cons s srest ihs =>
      rcases s with ⟨sx, sy⟩
      cases qs with
      | nil => simp [segStationarityAt]
      | cons q qrest =>
          rcases q with ⟨qx, qy⟩
          have hbs : (∀ p ∈ sx, p.1 < N) ∧ (∀ p ∈ sy, p.1 < N) := hb (sx, sy) (by simp)
          have hbrest : ∀ s' ∈ srest, (∀ p ∈ s'.1, p.1 < N) ∧ (∀ p ∈ s'.2, p.1 < N) :=
            fun s' hs' => hb s' (by simp [hs'])
          have hsplit :
              (∑ v ∈ Finset.range N,
                (segStationarityAt v ((sx, sy) :: srest) ((qx, qy) :: qrest)).toReal * z v) =
                (∑ v ∈ Finset.range N,
                  12 * ((rowCoeffInt v sx : ℝ) * qx.toReal +
                    (rowCoeffInt v sy : ℝ) * qy.toReal) * z v) +
                (∑ v ∈ Finset.range N, (segStationarityAt v srest qrest).toReal * z v) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [segStationarityAt, KInt.toReal_add]
            have htx :
                (if rowCoeffInt v sx == 0 then KInt.zero
                else qx.mul (KInt.ofInt (12 * rowCoeffInt v sx))).toReal =
                  12 * ((rowCoeffInt v sx : ℝ) * qx.toReal) := by
              split_ifs with hcx
              · simp [beq_iff_eq.mp hcx]
              · simp [KInt.toReal_mul, KInt.toReal_ofInt]; ring
            have hty :
                (if rowCoeffInt v sy == 0 then KInt.zero
                else qy.mul (KInt.ofInt (12 * rowCoeffInt v sy))).toReal =
                  12 * ((rowCoeffInt v sy : ℝ) * qy.toReal) := by
              split_ifs with hcy
              · simp [beq_iff_eq.mp hcy]
              · simp [KInt.toReal_mul, KInt.toReal_ofInt]; ring
            rw [htx, hty]
            ring
          rw [hsplit, ihs qrest hbrest, List.zipWith_cons_cons, List.sum_cons]
          have hx_row := sum_rowCoeffInt z N sx hbs.1
          have hy_row := sum_rowCoeffInt z N sy hbs.2
          have h12 :
              (∑ v ∈ Finset.range N,
                12 * ((rowCoeffInt v sx : ℝ) * qx.toReal +
                  (rowCoeffInt v sy : ℝ) * qy.toReal) * z v) =
                12 * (qx.toReal * (∑ v ∈ Finset.range N, (rowCoeffInt v sx : ℝ) * z v) +
                  qy.toReal * (∑ v ∈ Finset.range N, (rowCoeffInt v sy : ℝ) * z v)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            ring
          rw [h12, hx_row, hy_row]
          ring

private lemma sum_eqStationarity (z : Nat → ℝ) (N : Nat)
    (rows : List (List (Nat × KInt))) (lams : List KInt)
    (hb : ∀ r ∈ rows, ∀ p ∈ r, p.1 < N)
    (hz : ∀ r ∈ rows, evalKRow z r = 0) :
    (∑ v ∈ Finset.range N, (eqStationarityAt v rows lams).toReal * z v) = 0 := by
  induction rows generalizing lams with
  | nil => simp [eqStationarityAt]
  | cons r rrest ihr =>
      cases lams with
      | nil => simp [eqStationarityAt]
      | cons lam lrest =>
          have hbr : ∀ p ∈ r, p.1 < N := hb r (by simp)
          have hbrest : ∀ r' ∈ rrest, ∀ p ∈ r', p.1 < N := fun r' hr' => hb r' (by simp [hr'])
          have hzrest : ∀ r' ∈ rrest, evalKRow z r' = 0 := fun r' hr' => hz r' (by simp [hr'])
          have hsplit :
              (∑ v ∈ Finset.range N,
                (eqStationarityAt v (r :: rrest) (lam :: lrest)).toReal * z v) =
                lam.toReal * (∑ v ∈ Finset.range N, (rowCoeffK v r).toReal * z v) +
                (∑ v ∈ Finset.range N, (eqStationarityAt v rrest lrest).toReal * z v) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [eqStationarityAt, KInt.toReal_add]
            split_ifs with hc
            · simp [beq_iff_eq.mp hc, KInt.toReal_zero]
            · simp only [KInt.toReal_mul]; ring
          rw [hsplit, sum_rowCoeffK z N r hbr, hz r (by simp), ihr lrest hbrest hzrest]
          ring

private lemma sum_ineqStationarity_le (z : Nat → ℝ) (N : Nat)
    (ineqs : List (List (Nat × KInt) × KInt)) (mus : List (Nat × KInt)) (objVal : KInt)
    (hb : ∀ entry ∈ ineqs, ∀ p ∈ entry.1, p.1 < N)
    (hz : ∀ entry ∈ ineqs, 0 ≤ evalKRow z entry.1 + entry.2.toReal)
    (hobj : checkDualObjective ineqs mus = some objVal) :
    objVal.toReal ≤ ∑ v ∈ Finset.range N, (ineqStationarityAt v ineqs mus).toReal * z v := by
  induction mus generalizing objVal with
  | nil =>
      simp only [checkDualObjective, Option.some.injEq] at hobj
      subst hobj
      simp [ineqStationarityAt, KInt.toReal_zero]
  | cons pair mrest ihm =>
      rcases pair with ⟨lIdx, mu⟩
      simp only [checkDualObjective] at hobj
      by_cases hneg : mu.lowerScaled < 0
      · simp [hneg] at hobj
      · simp only [hneg, ↓reduceIte] at hobj
        cases hget : getListAt? ineqs lIdx with
        | none =>
            rw [hget] at hobj
            simp at hobj
        | some entry =>
            rw [hget] at hobj
            cases hrest : checkDualObjective ineqs mrest with
            | none =>
                rw [hrest] at hobj
                simp at hobj
            | some restObj =>
                rw [hrest] at hobj
                simp only [Option.some.injEq] at hobj
                subst hobj
                have ih_step := ihm restObj hrest
                have hentry_mem : entry ∈ ineqs := getListAt?_mem hget
                have hbentry : ∀ p ∈ entry.1, p.1 < N := hb entry hentry_mem
                have hsplit :
                    (∑ v ∈ Finset.range N,
                      (ineqStationarityAt v ineqs ((lIdx, mu) :: mrest)).toReal * z v) =
                      mu.toReal * (∑ v ∈ Finset.range N, (rowCoeffK v entry.1).toReal * z v) +
                      (∑ v ∈ Finset.range N, (ineqStationarityAt v ineqs mrest).toReal * z v) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp only [ineqStationarityAt, hget]
                  split_ifs with hc
                  · simp [beq_iff_eq.mp hc, KInt.toReal_zero]
                  · simp only [KInt.toReal_add, KInt.toReal_mul]; ring
                rw [hsplit, sum_rowCoeffK z N entry.1 hbentry, KInt.toReal_add, KInt.toReal_mul,
                  KInt.toReal_neg]
                have hmu_nonneg : 0 ≤ mu.toReal := by
                  have h1 : (0 : ℝ) ≤ (mu.lowerScaled : ℝ) := by
                    exact_mod_cast not_lt.mp hneg
                  have h2 := KInt.lowerScaled_le mu
                  have hsp : (0 : ℝ) < (KInt.scalePow : ℝ) := by norm_num [KInt.scalePow]
                  nlinarith
                have hineq_nonneg : 0 ≤ evalKRow z entry.1 + entry.2.toReal :=
                  hz entry hentry_mem
                nlinarith

private lemma resolvedIneqStationarityAt_eq (v : Nat)
    (ineqs : List (List (Nat × KInt) × KInt)) (mus : List (Nat × KInt)) :
    resolvedIneqStationarityAt v (resolveIneqs ineqs mus) =
      ineqStationarityAt v ineqs mus := by
  induction mus with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨lIdx, mu⟩
      simp only [resolveIneqs, ineqStationarityAt]
      cases hget : getListAt? ineqs lIdx with
      | none => exact ih
      | some entry =>
          rcases entry with ⟨row, _⟩
          simp [resolvedIneqStationarityAt, ih]

private lemma checkAllStationarityVarsFast_eq (m : BranchModel) (w : DualWitness) (n : Nat) :
    checkAllStationarityVarsFast m.segments w.qVecs m.eqs12 w.lambdas
      (resolveIneqs m.ineqs12 w.mus) n = checkAllStationarityVars m w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [checkAllStationarityVarsFast, checkAllStationarityVars,
        resolvedIneqStationarityAt_eq, ih]

private lemma checkAllStationarityVars_spec (m : BranchModel) (w : DualWitness)
    (h : checkAllStationarityVars m w m.numVars = true) :
    ∀ v < m.numVars,
      (segStationarityAt v m.segments w.qVecs).toReal =
        (eqStationarityAt v m.eqs12 w.lambdas).toReal +
        (ineqStationarityAt v m.ineqs12 w.mus).toReal := by
  suffices gen : ∀ n : Nat, checkAllStationarityVars m w n = true →
      ∀ v < n,
        (segStationarityAt v m.segments w.qVecs).toReal =
          (eqStationarityAt v m.eqs12 w.lambdas).toReal +
          (ineqStationarityAt v m.ineqs12 w.mus).toReal from
    gen m.numVars h
  intro n hn
  induction n with
  | zero =>
      intro v hv
      omega
  | succ k ih =>
      simp only [checkAllStationarityVars, Bool.and_eq_true, beq_iff_eq] at hn
      rcases hn with ⟨hk, hrest⟩
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv_lt | rfl
      · exact ih hrest v hv_lt
      · rw [hk, KInt.toReal_add]

private lemma cauchy_schwarz_two (qx qy sx sy den : ℝ) (hden : 0 < den)
    (hq : qx ^ 2 + qy ^ 2 ≤ den ^ 2) :
    qx * sx + qy * sy ≤ den * Real.sqrt (sx ^ 2 + sy ^ 2) := by
  have hcs : (qx * sx + qy * sy) ^ 2 ≤ (qx ^ 2 + qy ^ 2) * (sx ^ 2 + sy ^ 2) := by
    nlinarith [sq_nonneg (qx * sy - qy * sx)]
  have hs_nn : 0 ≤ sx ^ 2 + sy ^ 2 := by positivity
  have hden_nn : 0 ≤ den := le_of_lt hden
  have hprod : (qx * sx + qy * sy) ^ 2 ≤ (den * Real.sqrt (sx ^ 2 + sy ^ 2)) ^ 2 := by
    calc
      (qx * sx + qy * sy) ^ 2 ≤ (qx ^ 2 + qy ^ 2) * (sx ^ 2 + sy ^ 2) := hcs
      _ ≤ den ^ 2 * (sx ^ 2 + sy ^ 2) := mul_le_mul_of_nonneg_right hq hs_nn
      _ = den ^ 2 * Real.sqrt (sx ^ 2 + sy ^ 2) ^ 2 := by rw [Real.sq_sqrt hs_nn]
      _ = (den * Real.sqrt (sx ^ 2 + sy ^ 2)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ den * Real.sqrt (sx ^ 2 + sy ^ 2) :=
    mul_nonneg hden_nn (Real.sqrt_nonneg _)
  exact le_of_sq_le_sq hprod hrhs_nn

/-- Predicate asserting all sparse variable indices in `m` are strictly below `m.numVars`. -/
def ModelWellScoped (m : BranchModel) : Prop :=
  (∀ s ∈ m.segments, (∀ p ∈ s.1, p.1 < m.numVars) ∧ (∀ p ∈ s.2, p.1 < m.numVars)) ∧
    (∀ row ∈ m.eqs12, ∀ p ∈ row, p.1 < m.numVars) ∧
    (∀ entry ∈ m.ineqs12, ∀ p ∈ entry.1, p.1 < m.numVars)

/-- Helper combining two verified witness sub-batches under `List.all`. -/
theorem listAll_append {α : Type*} (p : α → Bool) (xs ys : List α)
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

/-- **Soundness of Exact Dual Certificate Verifier (`prop:dual-certificate`)**:
If `verifyDualWitness m w = true` for a well-scoped closed SOCP model `m`, then every feasible
coordinate vector `z` of `m` has polygonal chain length strictly greater than `1.0048 > 1`. -/
theorem verifyDualWitness_sound (m : BranchModel) (hm : ModelWellScoped m)
    (w : DualWitness) (hw : verifyDualWitness m w = true)
    (z : Nat → ℝ) (hz : ModelFeasible m z) :
    (10048 : ℝ) / 10000 < modelChainLength m z := by
  dsimp only [verifyDualWitness] at hw
  split at hw
  · simp at hw
  next hden0 =>
    have hden_pos : 0 < w.den := Nat.pos_of_ne_zero (by simpa using hden0)
    have hdenR_pos : (0 : ℝ) < (w.den : ℝ) := Nat.cast_pos.mpr hden_pos
    split at hw
    · simp at hw
    next hqlen =>
      have hqlen_eq : w.qVecs.length = m.segments.length := by simpa using hqlen
      split at hw
      · simp at hw
      next hllen =>
        have hllen_eq : w.lambdas.length = m.eqs12.length := by simpa using hllen
        set denInt : Int := Int.ofNat w.den
        set denSqScaled : Int := KInt.scalePow * (denInt * denInt)
        split at hw
        · simp at hw
        next hnorms =>
          have hnorms_ok : checkSegmentNorms denSqScaled w.qVecs = true := by simpa using hnorms
          cases hobj : checkDualObjective m.ineqs12 w.mus with
          | none =>
              rw [hobj] at hw
              simp at hw
          | some objVal =>
              rw [hobj] at hw
              simp only [Bool.and_eq_true, decide_eq_true_eq,
                checkAllStationarityVarsFast_eq] at hw
              rcases hw with ⟨hstat_ok, hobj_lt⟩
              have hseg_cs :
                  ∀ (segs : List (List (Nat × Int) × List (Nat × Int))) (qs : List (KInt × KInt)),
                    segs.length = qs.length →
                    checkSegmentNorms denSqScaled qs = true →
                    (List.zipWith (fun (sx, sy) (qx, qy) =>
                      qx.toReal * evalIntRow z sx + qy.toReal * evalIntRow z sy) segs qs).sum ≤
                      (w.den : ℝ) * (segs.map fun (sx, sy) =>
                        Real.sqrt (evalIntRow z sx ^ 2 + evalIntRow z sy ^ 2)).sum := by
                intro segs qs hlen hck
                induction segs generalizing qs with
                | nil => simp
                | cons s srest ihs =>
                    rcases s with ⟨sx, sy⟩
                    cases qs with
                    | nil => simp at hlen
                    | cons q qrest =>
                        rcases q with ⟨qx, qy⟩
                        simp only [List.length_cons, Nat.succ.injEq] at hlen
                        simp only [checkSegmentNorms, Bool.and_eq_true, decide_eq_true_eq] at hck
                        rcases hck with ⟨hq_le, hck_rest⟩
                        have hn2_upper := KInt.le_upperScaled ((qx.mul qx).add (qy.mul qy))
                        have hq_real_le : (qx.toReal ^ 2 + qy.toReal ^ 2) ≤ (w.den : ℝ) ^ 2 := by
                          have h1 : (KInt.scalePow : ℝ) * (qx.toReal ^ 2 + qy.toReal ^ 2) =
                              (KInt.scalePow : ℝ) * ((qx.mul qx).add (qy.mul qy)).toReal := by
                            simp only [KInt.toReal_add, KInt.toReal_mul]; ring
                          have h2 : ((qx.mul qx).add (qy.mul qy)).upperScaled ≤
                              KInt.scalePow * (Int.ofNat w.den * Int.ofNat w.den) := hq_le
                          have h2R :
                              (((qx.mul qx).add (qy.mul qy)).upperScaled : ℝ) ≤
                              ((KInt.scalePow * (Int.ofNat w.den * Int.ofNat w.den) :
                                Int) : ℝ) := by
                            exact_mod_cast h2
                          have h3 : (((qx.mul qx).add (qy.mul qy)).upperScaled : ℝ) ≤
                              (KInt.scalePow : ℝ) * (w.den : ℝ) ^ 2 := by
                            simpa [Int.cast_mul, Int.cast_natCast, sq] using h2R
                          have hsp : (0 : ℝ) < (KInt.scalePow : ℝ) := by norm_num [KInt.scalePow]
                          nlinarith
                        have hsingle := cauchy_schwarz_two qx.toReal qy.toReal
                          (evalIntRow z sx) (evalIntRow z sy) (w.den : ℝ) hdenR_pos hq_real_le
                        have hrest := ihs qrest hlen hck_rest
                        simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
                        linarith
              have hvar_eq := checkAllStationarityVars_spec m w hstat_ok
              have hsum_vars :
                  (∑ v ∈ Finset.range m.numVars,
                    (segStationarityAt v m.segments w.qVecs).toReal * z v) =
                  (∑ v ∈ Finset.range m.numVars,
                    (eqStationarityAt v m.eqs12 w.lambdas).toReal * z v) +
                  (∑ v ∈ Finset.range m.numVars,
                    (ineqStationarityAt v m.ineqs12 w.mus).toReal * z v) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v hv => ?_
                rw [hvar_eq v (Finset.mem_range.mp hv), add_mul]
              rw [sum_segStationarity z m.numVars m.segments w.qVecs hm.1,
                sum_eqStationarity z m.numVars m.eqs12 w.lambdas hm.2.1 hz.1,
                zero_add] at hsum_vars
              have hineq_le := sum_ineqStationarity_le z m.numVars m.ineqs12 w.mus objVal
                hm.2.2 hz.2 hobj
              have hseg_sum_le := hseg_cs m.segments w.qVecs hqlen_eq.symm hnorms_ok
              have hobj_lt_real : (10048 : ℝ) * 12 * (KInt.scalePow : ℝ) * (w.den : ℝ) <
                  10000 * (objVal.lowerScaled : ℝ) := by
                exact_mod_cast hobj_lt
              have hobj_scale := KInt.lowerScaled_le objVal
              have hsp : (0 : ℝ) < (KInt.scalePow : ℝ) := by norm_num [KInt.scalePow]
              unfold modelChainLength at hseg_sum_le ⊢
              nlinarith [mul_pos hsp hdenR_pos]

end Papers.arxiv_2606_14625
