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

public import Papers.arxiv_2605_14702.CBall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symbolic Exponential-Linear Function Enclosures and Exact Integration on `[0, 1]`

This module provides a symbolic exponential-linear function representation `ExpTerm` / `ExpBall`
indexed by 5-tuple integer frequency keys `ExpKey` (`k₁ r₁ + k₂ r₂ + k₃ r₁* + k₄ r₂* + k₅ iλ`)
backed by `CBall` enclosures, together with exact algebraic, differentiation, point evaluation, and
definite-integral `[0, 1]` soundness proofs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.ExpKey`, `Papers.arxiv_2605_14702.ExpTerm`,
  `Papers.arxiv_2605_14702.ExpBall`, `Papers.arxiv_2605_14702.ExpEnv`,
  `Papers.arxiv_2605_14702.ExpEnvBall`: symbolic 5-frequency exponential-linear carrier and
  complex ball enclosure environment.
* `Papers.arxiv_2605_14702.CBall.rhpSqrt`, `Papers.arxiv_2605_14702.CBall.rhpSqrt_contains`:
  kernel-computable right-half-plane complex square root enclosure.
* `Papers.arxiv_2605_14702.Encloses`, `Papers.arxiv_2605_14702.PureEncloses`:
  verified exact symbolic exponential-linear enclosure predicates with global $C^\infty$ regularity
  (`PureEncloses.contDiff`) and exact operations for addition, subtraction, scaling, product,
  conjugation, real part, differentiation, point evaluation at $u = 1$, and definite integration on
  $[0, 1]$.

## Source correspondence

* Analytical evaluation of the spectral basis, normalization constant $\mathcal{N}$, and Landau
  coefficients $\alpha, \beta$ (`sec:stuartlandau`, Appendix B.2–B.4 of `manuscript.tex` (`v2`)).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Computable `ExpKey`, `ExpTerm`, `CBall.rhpSqrt`, and `ExpBall` Operations -/

@[expose] public section

/-- Symbolic 5-integer frequency key representing
`k₁ r₁ + k₂ r₂ + k₃ r₁* + k₄ r₂* + k₅ (I * λ)`. -/
@[ext]
structure ExpKey where
  /-- Coefficient of `r₁`. -/
  k1 : ℤ
  /-- Coefficient of `r₂`. -/
  k2 : ℤ
  /-- Coefficient of `star r₁`. -/
  k3 : ℤ
  /-- Coefficient of `star r₂`. -/
  k4 : ℤ
  /-- Coefficient of `Complex.I * λ`. -/
  k5 : ℤ
  deriving DecidableEq, Repr

namespace ExpKey

/-- Zero frequency key `(0, 0, 0, 0, 0)`. -/
def zero : ExpKey := ⟨0, 0, 0, 0, 0⟩

/-- Componentwise addition of frequency keys. -/
def add (a b : ExpKey) : ExpKey :=
  ⟨a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4, a.k5 + b.k5⟩

/-- Conjugate of a frequency key with `k5 = 0` (swapping `r₁ ↔ star r₁`, `r₂ ↔ star r₂`). -/
def conj (a : ExpKey) : ExpKey := ⟨a.k3, a.k4, a.k1, a.k2, 0⟩

/-- Fast lexicographic ordering on `ExpKey`. -/
def cmp (a b : ExpKey) : Ordering :=
  match compare a.k1 b.k1 with
  | .eq =>
    match compare a.k2 b.k2 with
    | .eq =>
      match compare a.k3 b.k3 with
      | .eq =>
        match compare a.k4 b.k4 with
        | .eq => compare a.k5 b.k5
        | o => o
      | o => o
    | o => o
  | o => o

/-- Key `+r₁`. -/
def kr1 : ExpKey := ⟨1, 0, 0, 0, 0⟩
/-- Key `-r₁`. -/
def knr1 : ExpKey := ⟨-1, 0, 0, 0, 0⟩
/-- Key `+r₂`. -/
def kr2 : ExpKey := ⟨0, 1, 0, 0, 0⟩
/-- Key `-r₂`. -/
def knr2 : ExpKey := ⟨0, -1, 0, 0, 0⟩
/-- Key `+star r₁`. -/
def ks1 : ExpKey := ⟨0, 0, 1, 0, 0⟩
/-- Key `-star r₁`. -/
def kns1 : ExpKey := ⟨0, 0, -1, 0, 0⟩
/-- Key `+star r₂`. -/
def ks2 : ExpKey := ⟨0, 0, 0, 1, 0⟩
/-- Key `-star r₂`. -/
def kns2 : ExpKey := ⟨0, 0, 0, -1, 0⟩
/-- Key `+Complex.I * λ`. -/
def kil : ExpKey := ⟨0, 0, 0, 0, 1⟩
/-- Key `-Complex.I * λ`. -/
def knil : ExpKey := ⟨0, 0, 0, 0, -1⟩

end ExpKey

/-- Symbolic exponential-linear term `(c₀ + c₁ u) exp(key · u)`. -/
structure ExpTerm (α : Type*) where
  /-- Frequency key. -/
  key : ExpKey
  /-- Constant coefficient. -/
  c0 : α
  /-- Linear coefficient multiplying `u`. -/
  c1 : α
  deriving DecidableEq, Repr

/-- List of complex-ball exponential-linear terms representing a function on `ℝ`. -/
abbrev ExpBall := List (ExpTerm CBall)

/-- Ball environment enclosing the base frequencies `(r₁, r₂, Complex.I * λ)`. -/
structure ExpEnvBall where
  /-- Ball enclosing `r₁`. -/
  r1 : CBall
  /-- Ball enclosing `r₂`. -/
  r2 : CBall
  /-- Ball enclosing `Complex.I * λ`. -/
  ilam : CBall
  deriving DecidableEq, Repr

namespace ExpEnvBall

/-- Conditionally accumulate `k * z` onto `acc` inside `ExpEnvBall.evalKey`. -/
def addTermIf (acc : CBall) (k : ℤ) (z : CBall) : CBall :=
  if k = 0 then acc else acc.add (z.scaleInt k)

/-- Evaluate the ball enclosing `k₁ r₁ + k₂ r₂ + k₃ r₁* + k₄ r₂* + k₅ (I λ)`. -/
def evalKey (B : ExpEnvBall) (k : ExpKey) : CBall :=
  let a1 := addTermIf CBall.zero k.k1 B.r1
  let a2 := addTermIf a1 k.k2 B.r2
  let a3 := addTermIf a2 k.k3 B.r1.conj
  let a4 := addTermIf a3 k.k4 B.r2.conj
  addTermIf a4 k.k5 B.ilam

end ExpEnvBall

namespace CBall

/-- Guard check ensuring `CBall.exp` precondition `2 * (a.divNat 512).normUb ≤ cballScale`. -/
def expSafe (a : CBall) : Bool :=
  decide (2 * (a.divNat 512).normUb ≤ cballScale)

/-- Guard check for `CBall.rhpSqrt`. -/
def canRhpSqrt (a : CBall) : Bool :=
  let nrmSq := (a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)
  let nrm := nrmSq.sqrtReal
  let halfSum := (nrm.add a.rePart).divNat 2
  let u := halfSum.sqrtReal
  nrmSq.posRe && halfSum.posRe && (u.scaleNat 2).canInv

/-- Right-half-plane complex square root ball enclosure `rhpSqrt` when `a.canRhpSqrt = true`. -/
def rhpSqrt (a : CBall) : CBall :=
  let nrm := ((a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)).sqrtReal
  let u := ((nrm.add a.rePart).divNat 2).sqrtReal
  u.add (a.imPart.div (u.scaleNat 2)).mulI

end CBall

namespace ExpTerm

/-- Insert a term into a list while merging equal keys via `addFn`. -/
def insertMerge {α : Type*} (addFn : α → α → α) (t : ExpTerm α) :
    List (ExpTerm α) → List (ExpTerm α)
  | [] => [t]
  | h :: hs =>
    match ExpKey.cmp t.key h.key with
    | .lt => t :: h :: hs
    | .eq => ⟨h.key, addFn h.c0 t.c0, addFn h.c1 t.c1⟩ :: hs
    | .gt => h :: insertMerge addFn t hs

/-- Structural-recursion helper inserting one head term `x` into a sorted `ExpTerm` list `ys`
using `mergeTail` for the remaining left tail `xs`. -/
def mergeAddAux {α : Type*} (addFn : α → α → α) (xs : List (ExpTerm α))
    (mergeTail : List (ExpTerm α) → List (ExpTerm α)) (x : ExpTerm α) :
    List (ExpTerm α) → List (ExpTerm α)
  | [] => x :: xs
  | y :: ys =>
    match ExpKey.cmp x.key y.key with
    | .lt => x :: mergeTail (y :: ys)
    | .gt => y :: mergeAddAux addFn xs mergeTail x ys
    | .eq => ⟨x.key, addFn x.c0 y.c0, addFn x.c1 y.c1⟩ :: mergeTail ys

/-- Two-pointer sorted merge combining equal keys via `addFn` (structurally recursive for fast
kernel reduction under `decide`). -/
def mergeAdd {α : Type*} (addFn : α → α → α) :
    List (ExpTerm α) → List (ExpTerm α) → List (ExpTerm α)
  | [], ys => ys
  | x :: xs, ys => mergeAddAux addFn xs (mergeAdd addFn xs) x ys

/-- Negate coefficients in an `ExpTerm` list. -/
def mapNeg {α : Type*} (negFn : α → α) (L : List (ExpTerm α)) : List (ExpTerm α) :=
  L.map fun t ↦ ⟨t.key, negFn t.c0, negFn t.c1⟩

/-- Scale coefficients in an `ExpTerm` list on the left by `z`. -/
def mapSmul {α : Type*} (mulFn : α → α → α) (z : α) (L : List (ExpTerm α)) :
    List (ExpTerm α) :=
  L.map fun t ↦ ⟨t.key, mulFn z t.c0, mulFn z t.c1⟩

/-- Multiply a single pure-exponential term `t` (`c1 = 0`) against a list `L`. -/
def mulSingle {α : Type*} (mulFn : α → α → α) (t : ExpTerm α) (L : List (ExpTerm α)) :
    List (ExpTerm α) :=
  L.map fun u ↦ ⟨ExpKey.add t.key u.key, mulFn t.c0 u.c0, mulFn t.c0 u.c1⟩

/-- Multiply two `ExpTerm` lists where the first has `c1 = 0`. -/
def mulList {α : Type*} (addFn : α → α → α) (mulFn : α → α → α)
    (L1 L2 : List (ExpTerm α)) : List (ExpTerm α) :=
  L1.foldl (fun acc t ↦ mergeAdd addFn acc (mulSingle mulFn t L2)) []

/-- Conjugate a list of `k5 = 0` `ExpTerm`s while re-inserting in sorted key order. -/
def conjList {α : Type*} (addFn : α → α → α) (conjFn : α → α)
    (L : List (ExpTerm α)) : List (ExpTerm α) :=
  L.foldl (fun acc t ↦ insertMerge addFn ⟨t.key.conj, conjFn t.c0, conjFn t.c1⟩ acc) []

end ExpTerm

namespace ExpBall

/-- Constant `ExpBall` `c`. -/
def const (c : CBall) : ExpBall := [⟨ExpKey.zero, c, CBall.zero⟩]

/-- Linear monomial `ExpBall` `c * u`. -/
def linear (c : CBall) : ExpBall := [⟨ExpKey.zero, CBall.zero, c⟩]

/-- Hyperbolic cosine `(exp(k u) + exp(nk u)) / 2` where `nk < k` in `ExpKey.cmp`. -/
def cosh (k nk : ExpKey) : ExpBall :=
  let half := CBall.one.divNat 2
  [⟨nk, half, CBall.zero⟩, ⟨k, half, CBall.zero⟩]

/-- Hyperbolic sine `(exp(k u) - exp(nk u)) / 2` where `nk < k` in `ExpKey.cmp`. -/
def sinh (k nk : ExpKey) : ExpBall :=
  let half := CBall.one.divNat 2
  [⟨nk, half.neg, CBall.zero⟩, ⟨k, half, CBall.zero⟩]

/-- Addition of `ExpBall`s. -/
def add (A B : ExpBall) : ExpBall := ExpTerm.mergeAdd CBall.add A B

/-- Negation of an `ExpBall`. -/
def neg (A : ExpBall) : ExpBall := ExpTerm.mapNeg CBall.neg A

/-- Subtraction of `ExpBall`s. -/
def sub (A B : ExpBall) : ExpBall := A.add B.neg

/-- Scalar multiplication of an `ExpBall`. -/
def smul (z : CBall) (A : ExpBall) : ExpBall := ExpTerm.mapSmul CBall.mul z A

/-- Multiplication of `ExpBall`s (requiring the first operand to have `c1 = 0`). -/
def mul (A B : ExpBall) : ExpBall := ExpTerm.mulList CBall.add CBall.mul A B

/-- Conjugation of a `k5 = 0` `ExpBall`. -/
def conj (A : ExpBall) : ExpBall := ExpTerm.conjList CBall.add CBall.conj A

/-- Real part `(A + A^*) / 2` of a `k5 = 0` `ExpBall`. -/
def rePart (A : ExpBall) : ExpBall := (A.add A.conj).smul (CBall.one.divNat 2)

/-- Differentiation of an `ExpBall` with respect to `u`. -/
def deriv (B : ExpEnvBall) (A : ExpBall) : ExpBall :=
  A.map fun t ↦
    let mu := B.evalKey t.key
    ⟨t.key, (mu.mul t.c0).add t.c1, mu.mul t.c1⟩

/-- Guard check that every term in `A` has `key = 0` or `evalKey.expSafe`. -/
def allExpSafe (B : ExpEnvBall) (A : ExpBall) : Bool :=
  A.all fun t ↦ t.key == ExpKey.zero || (B.evalKey t.key).expSafe

/-- Guard check for exact definite integration on `[0, 1]`. -/
def allIntSafe (B : ExpEnvBall) (A : ExpBall) : Bool :=
  A.all fun t ↦
    let mu := B.evalKey t.key
    t.key == ExpKey.zero || (mu.canInv && (mu.mul mu).canInv && mu.expSafe)

/-- Evaluate an `ExpBall` at `u = 1` whenever `A.allExpSafe B = true`. -/
def evalAt1 (B : ExpEnvBall) (A : ExpBall) : CBall :=
  A.foldl
    (fun acc t ↦
      let val := t.c0.add t.c1
      let term := if t.key == ExpKey.zero then val else val.mul (B.evalKey t.key).exp
      acc.add term)
    CBall.zero

/-- Integrate an `ExpBall` over `[0, 1]` whenever `A.allIntSafe B = true`. -/
def integrate01 (B : ExpEnvBall) (A : ExpBall) : CBall :=
  A.foldl
    (fun acc t ↦
      let contrib :=
        if t.key == ExpKey.zero then
          t.c0.add (t.c1.divNat 2)
        else
          let mu := B.evalKey t.key
          let mu2 := mu.mul mu
          let c1m2 := t.c1.div mu2
          let term1 := ((t.c0.add t.c1).div mu).sub c1m2
          let term0 := (t.c0.div mu).sub c1m2
          (term1.mul mu.exp).sub term0
      acc.add contrib)
    CBall.zero

end ExpBall

end

/-! ### Section 2: Complex Semantics, Containment, and Exact Soundness Proofs -/

public section

/-- Soundness of `CBall.rhpSqrt` whenever `a.canRhpSqrt = true`. -/
theorem CBall.rhpSqrt_contains {a : CBall} (hcan : a.canRhpSqrt = true) {z : ℂ}
    (hz : a.contains z) :
    0 < ‖z‖ + z.re ∧ a.rhpSqrt.contains (Papers.arxiv_2605_14702.rhpSqrt z) := by
  have hcan' : (((a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)).posRe = true ∧
      (((((a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)).sqrtReal.add
        a.rePart).divNat 2).posRe = true)) ∧
      (((((a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)).sqrtReal.add
        a.rePart).divNat 2).sqrtReal.scaleNat 2).canInv = true := by
    simpa [CBall.canRhpSqrt, Bool.and_eq_true] using hcan
  set nrmSq := (a.rePart.mul a.rePart).add (a.imPart.mul a.imPart)
  set nrm := nrmSq.sqrtReal
  set halfSum := (nrm.add a.rePart).divNat 2
  set u := halfSum.sqrtReal
  have hnrmSq_c : nrmSq.contains ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    have hr := CBall.rePart_contains hz
    have hi := CBall.imPart_contains hz
    have hsq := CBall.add_contains (CBall.mul_contains hr hr) (CBall.mul_contains hi hi)
    simpa only [nrmSq, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, sq] using hsq
  have hnrmSq_eq : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; push_cast; ring
  rw [hnrmSq_eq] at hnrmSq_c
  have hnrm_c : nrm.contains (‖z‖ : ℂ) := by
    simpa [nrm, Real.sqrt_sq (norm_nonneg z)] using
      CBall.sqrtReal_contains hcan'.1.1 hnrmSq_c
  have hhs_c : halfSum.contains (((‖z‖ + z.re) / 2 : ℝ) : ℂ) := by
    have h := CBall.divNat_contains (d := 2) (by decide)
      (CBall.add_contains hnrm_c (CBall.rePart_contains hz))
    simpa [halfSum] using h
  have hhs_pos : 0 < (‖z‖ + z.re) / 2 := by
    simpa using CBall.posRe_spec hcan'.1.2 hhs_c
  have hu_c : u.contains (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) :=
    CBall.sqrtReal_contains hcan'.1.2 hhs_c
  have him_c : (a.imPart.div (u.scaleNat 2)).contains
      ((z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2)) : ℝ) : ℂ) := by
    have h2u := CBall.scaleNat_contains 2 hu_c
    have hd := CBall.div_contains hcan'.2 (CBall.imPart_contains hz) h2u
    simpa [mul_comm] using hd
  refine ⟨by linarith, ?_⟩
  rw [CBall.rhpSqrt, rhpSqrt_def]
  exact CBall.add_contains hu_c (CBall.mulI_contains him_c)

/-- Complex square-root branch equality `z ^ (1/2) = rhpSqrt z` whenever `0 < ‖z‖ + z.re`. -/
theorem cpow_half_eq_rhpSqrt {z : ℂ} (hz : 0 < ‖z‖ + z.re) :
    z ^ ((1 : ℂ) / 2) = rhpSqrt z := by
  have hz0 : z ≠ 0 := by
    intro h0; subst h0; simp at hz
  have hw1_sq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
    rw [Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_nat_mul]
    have hm : ((2 : ℕ) : ℂ) * (Complex.log z * ((1 : ℂ) / 2)) = Complex.log z := by ring
    rw [hm, Complex.exp_log hz0]
  have hw2_sq : (rhpSqrt z) ^ 2 = z := rhpSqrt_sq hz
  have hdiff : (z ^ ((1 : ℂ) / 2) - rhpSqrt z) * (z ^ ((1 : ℂ) / 2) + rhpSqrt z) = 0 := by
    linear_combination hw1_sq - hw2_sq
  have hw1_re : 0 < (z ^ ((1 : ℂ) / 2)).re := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.log,
      show (↑(Real.log ‖z‖) + ↑(Complex.arg z) * Complex.I) * ((1 : ℂ) / 2) =
        (((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im, Complex.mul_im, mul_one]
    have hcos : 0 < Real.cos (Complex.arg z / 2) := by
      have harg_ne : Complex.arg z ≠ Real.pi := by
        intro hpi
        have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have hre : z.re = -‖z‖ := by
          have := Complex.norm_mul_cos_arg z
          rw [hpi, Real.cos_pi, mul_neg_one] at this; exact this.symm
        linarith
      have hlb : -(Real.pi / 2) < Complex.arg z / 2 := by
        linarith [Complex.neg_pi_lt_arg z]
      have hub : Complex.arg z / 2 < Real.pi / 2 := by
        have := lt_of_le_of_ne (Complex.arg_le_pi z) harg_ne
        linarith
      exact Real.cos_pos_of_mem_Ioo ⟨hlb, hub⟩
    have hexp : 0 < Real.exp (Real.log ‖z‖ / 2) := Real.exp_pos _
    nlinarith
  have hw2_re : 0 < (rhpSqrt z).re := rhpSqrt_re_pos hz
  have hsum_ne : z ^ ((1 : ℂ) / 2) + rhpSqrt z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_ne)

/-- Exact complex frequency environment `(r₁, r₂, Complex.I * λ)`. -/
structure ExpEnv where
  /-- Exact root `r₁`. -/
  r1 : ℂ
  /-- Exact root `r₂`. -/
  r2 : ℂ
  /-- Exact frequency `Complex.I * λ`. -/
  ilam : ℂ

/-- Ball environment containment predicate. -/
def ExpEnvBall.contains (B : ExpEnvBall) (E : ExpEnv) : Prop :=
  B.r1.contains E.r1 ∧ B.r2.contains E.r2 ∧ B.ilam.contains E.ilam

/-- Unfolding characterization of `ExpEnvBall.contains`. -/
theorem ExpEnvBall.contains_iff (B : ExpEnvBall) (E : ExpEnv) :
    B.contains E ↔ B.r1.contains E.r1 ∧ B.r2.contains E.r2 ∧ B.ilam.contains E.ilam := Iff.rfl

/-- Exact frequency evaluation of `ExpKey` in `E`. -/
def ExpEnv.evalKey (E : ExpEnv) (k : ExpKey) : ℂ :=
  (k.k1 : ℂ) * E.r1 + (k.k2 : ℂ) * E.r2 + (k.k3 : ℂ) * star E.r1 +
    (k.k4 : ℂ) * star E.r2 + (k.k5 : ℂ) * E.ilam

/-- Unfolding identity for `ExpEnv.evalKey`. -/
theorem ExpEnv.evalKey_def (E : ExpEnv) (k : ExpKey) :
    E.evalKey k = (k.k1 : ℂ) * E.r1 + (k.k2 : ℂ) * E.r2 + (k.k3 : ℂ) * star E.r1 +
      (k.k4 : ℂ) * star E.r2 + (k.k5 : ℂ) * E.ilam := by rfl

/-- Unfolding identity for `ExpKey.zero`. -/
theorem ExpKey.zero_def : ExpKey.zero = ⟨0, 0, 0, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.add`. -/
theorem ExpKey.add_def (a b : ExpKey) :
    a.add b = ⟨a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4, a.k5 + b.k5⟩ := by rfl
/-- Unfolding identity for `ExpKey.conj`. -/
theorem ExpKey.conj_def (a : ExpKey) : a.conj = ⟨a.k3, a.k4, a.k1, a.k2, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.kr1`. -/
theorem ExpKey.kr1_def : ExpKey.kr1 = ⟨1, 0, 0, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.knr1`. -/
theorem ExpKey.knr1_def : ExpKey.knr1 = ⟨-1, 0, 0, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.kr2`. -/
theorem ExpKey.kr2_def : ExpKey.kr2 = ⟨0, 1, 0, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.knr2`. -/
theorem ExpKey.knr2_def : ExpKey.knr2 = ⟨0, -1, 0, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.ks1`. -/
theorem ExpKey.ks1_def : ExpKey.ks1 = ⟨0, 0, 1, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.kns1`. -/
theorem ExpKey.kns1_def : ExpKey.kns1 = ⟨0, 0, -1, 0, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.ks2`. -/
theorem ExpKey.ks2_def : ExpKey.ks2 = ⟨0, 0, 0, 1, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.kns2`. -/
theorem ExpKey.kns2_def : ExpKey.kns2 = ⟨0, 0, 0, -1, 0⟩ := by rfl
/-- Unfolding identity for `ExpKey.kil`. -/
theorem ExpKey.kil_def : ExpKey.kil = ⟨0, 0, 0, 0, 1⟩ := by rfl
/-- Unfolding identity for `ExpKey.knil`. -/
theorem ExpKey.knil_def : ExpKey.knil = ⟨0, 0, 0, 0, -1⟩ := by rfl

/-- Unfolding identity for `CBall.expSafe`. -/
theorem CBall.expSafe_def (a : CBall) :
    a.expSafe = decide (2 * (a.divNat 512).normUb ≤ cballScale) := by rfl

/-- Characterization of `CBall.expSafe = true`. -/
theorem CBall.expSafe_eq_true {a : CBall} :
    a.expSafe = true ↔ 2 * (a.divNat 512).normUb ≤ cballScale := by
  rw [CBall.expSafe_def, decide_eq_true_eq]

/-- Exponential ball soundness directly from `CBall.expSafe = true`. -/
theorem CBall.exp_contains_of_expSafe {a : CBall} (hsafe : a.expSafe = true)
    {z : ℂ} (hz : a.contains z) : a.exp.contains (Complex.exp z) :=
  CBall.exp_contains (CBall.expSafe_eq_true.mp hsafe) hz

theorem ExpEnv.evalKey_zero (E : ExpEnv) : E.evalKey ExpKey.zero = 0 := by
  simp [ExpEnv.evalKey, ExpKey.zero]

theorem ExpEnv.evalKey_add (E : ExpEnv) (a b : ExpKey) :
    E.evalKey (a.add b) = E.evalKey a + E.evalKey b := by
  simp only [ExpEnv.evalKey, ExpKey.add, Int.cast_add]; ring

theorem ExpEnv.evalKey_conj {E : ExpEnv} {a : ExpKey} (ha : a.k5 = 0) :
    E.evalKey a.conj = star (E.evalKey a) := by
  simp only [ExpEnv.evalKey, ExpKey.conj, ha, Int.cast_zero, zero_mul, add_zero, star_add,
    star_mul, star_intCast, star_star]
  ring

private theorem ExpEnvBall.addTermIf_contains {acc : CBall} {x : ℂ} (hacc : acc.contains x)
    (k : ℤ) {b : CBall} {y : ℂ} (hy : b.contains y) :
    (ExpEnvBall.addTermIf acc k b).contains (x + (k : ℂ) * y) := by
  rw [ExpEnvBall.addTermIf]
  split_ifs with h0
  · subst h0; simpa using hacc
  · exact CBall.add_contains hacc (CBall.scaleInt_contains k hy)

/-- Soundness of `ExpEnvBall.evalKey`. -/
theorem ExpEnvBall.evalKey_contains {B : ExpEnvBall} {E : ExpEnv} (hBE : B.contains E)
    (k : ExpKey) :
    (B.evalKey k).contains (E.evalKey k) := by
  rcases hBE with ⟨hr1, hr2, hil⟩
  rw [ExpEnvBall.evalKey, ExpEnv.evalKey]
  have h1 := addTermIf_contains CBall.zero_contains k.k1 hr1
  have h2 := addTermIf_contains h1 k.k2 hr2
  have h3 := addTermIf_contains h2 k.k3 (CBall.conj_contains hr1)
  have h4 := addTermIf_contains h3 k.k4 (CBall.conj_contains hr2)
  have h5 := addTermIf_contains h4 k.k5 hil
  simpa only [zero_add] using h5

private theorem ExpKey.eq_of_cmp_eq {a b : ExpKey} (h : ExpKey.cmp a b = .eq) : a = b := by
  unfold ExpKey.cmp at h
  cases hk1 : compare a.k1 b.k1 <;> rw [hk1] at h <;> dsimp only at h
  · exact absurd h (by decide)
  · cases hk2 : compare a.k2 b.k2 <;> rw [hk2] at h <;> dsimp only at h
    · exact absurd h (by decide)
    · cases hk3 : compare a.k3 b.k3 <;> rw [hk3] at h <;> dsimp only at h
      · exact absurd h (by decide)
      · cases hk4 : compare a.k4 b.k4 <;> rw [hk4] at h <;> dsimp only at h
        · exact absurd h (by decide)
        · have e1 := Int.compare_eq_eq.mp hk1
          have e2 := Int.compare_eq_eq.mp hk2
          have e3 := Int.compare_eq_eq.mp hk3
          have e4 := Int.compare_eq_eq.mp hk4
          have e5 := Int.compare_eq_eq.mp h
          ext <;> assumption
        · exact absurd h (by decide)
      · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Evaluate an exact `ExpTerm ℂ` at `u : ℝ`. -/
noncomputable def ExpEnv.evalTerm (E : ExpEnv) (t : ExpTerm ℂ) (u : ℝ) : ℂ :=
  (t.c0 + t.c1 * (u : ℂ)) * Complex.exp (E.evalKey t.key * (u : ℂ))

/-- Unfolding identity for `ExpEnv.evalTerm`. -/
theorem ExpEnv.evalTerm_def (E : ExpEnv) (t : ExpTerm ℂ) (u : ℝ) :
    E.evalTerm t u = (t.c0 + t.c1 * (u : ℂ)) * Complex.exp (E.evalKey t.key * (u : ℂ)) := by rfl

/-- Evaluate a list of exact `ExpTerm ℂ` at `u : ℝ`. -/
noncomputable def ExpEnv.eval (E : ExpEnv) (L : List (ExpTerm ℂ)) (u : ℝ) : ℂ :=
  (L.map (E.evalTerm · u)).sum

/-- Unfolding identity for `ExpEnv.eval`. -/
theorem ExpEnv.eval_def (E : ExpEnv) (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval L u = (L.map (E.evalTerm · u)).sum := by rfl

theorem ExpEnv.eval_nil (E : ExpEnv) (u : ℝ) : E.eval [] u = 0 := by simp [ExpEnv.eval]

theorem ExpEnv.eval_cons (E : ExpEnv) (t : ExpTerm ℂ) (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (t :: L) u = E.evalTerm t u + E.eval L u := by
  simp [ExpEnv.eval]

theorem ExpEnv.eval_append (E : ExpEnv) (L1 L2 : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (L1 ++ L2) u = E.eval L1 u + E.eval L2 u := by
  simp [ExpEnv.eval]

/-- Componentwise ball containment between an `ExpBall` and an exact `List (ExpTerm ℂ)`. -/
def PolyContains (B : ExpBall) (L : List (ExpTerm ℂ)) : Prop :=
  List.Forall₂ (fun b c ↦ b.key = c.key ∧ b.c0.contains c.c0 ∧ b.c1.contains c.c1) B L

/-- Unfolding characterization of `PolyContains`. -/
theorem polyContains_iff (B : ExpBall) (L : List (ExpTerm ℂ)) :
    PolyContains B L ↔
      List.Forall₂ (fun b c ↦ b.key = c.key ∧ b.c0.contains c.c0 ∧ b.c1.contains c.c1) B L :=
  Iff.rfl

/-- Exact exponential-linear enclosure `Encloses E B f`. -/
def Encloses (E : ExpEnv) (B : ExpBall) (f : ℝ → ℂ) : Prop :=
  ∃ L : List (ExpTerm ℂ), PolyContains B L ∧ ∀ u : ℝ, f u = E.eval L u

/-- Unfolding characterization of `Encloses`. -/
theorem encloses_iff (E : ExpEnv) (B : ExpBall) (f : ℝ → ℂ) :
    Encloses E B f ↔ ∃ L : List (ExpTerm ℂ), PolyContains B L ∧ ∀ u : ℝ, f u = E.eval L u :=
  Iff.rfl

/-- Pure-exponential (no linear `u` factor) enclosure `PureEncloses E B f`. -/
def PureEncloses (E : ExpEnv) (B : ExpBall) (f : ℝ → ℂ) : Prop :=
  ∃ L : List (ExpTerm ℂ), PolyContains B L ∧ (∀ t ∈ L, t.c1 = 0) ∧ ∀ u : ℝ, f u = E.eval L u

/-- Unfolding characterization of `PureEncloses`. -/
theorem pureEncloses_iff (E : ExpEnv) (B : ExpBall) (f : ℝ → ℂ) :
    PureEncloses E B f ↔
      ∃ L : List (ExpTerm ℂ), PolyContains B L ∧ (∀ t ∈ L, t.c1 = 0) ∧
        ∀ u : ℝ, f u = E.eval L u :=
  Iff.rfl

/-- Any `PureEncloses` witness coerces to `Encloses`. -/
theorem PureEncloses.encloses {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : PureEncloses E B f) : Encloses E B f :=
  let ⟨L, hBL, _, hfe⟩ := h; ⟨L, hBL, hfe⟩

/-- Congruence on functions in `PureEncloses`. -/
theorem PureEncloses.congr {E : ExpEnv} {B : ExpBall} {f g : ℝ → ℂ}
    (h : PureEncloses E B f) (hfg : ∀ u : ℝ, g u = f u) : PureEncloses E B g :=
  let ⟨L, hBL, hc1, hfe⟩ := h; ⟨L, hBL, hc1, fun u ↦ (hfg u).trans (hfe u)⟩

/-- Congruence on functions in `Encloses`. -/
theorem Encloses.congr {E : ExpEnv} {B : ExpBall} {f g : ℝ → ℂ}
    (h : Encloses E B f) (hfg : ∀ u : ℝ, g u = f u) : Encloses E B g :=
  let ⟨L, hBL, hfe⟩ := h; ⟨L, hBL, fun u ↦ (hfg u).trans (hfe u)⟩

private theorem contDiff_eval (E : ExpEnv) (L : List (ExpTerm ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (E.eval L) := by
  induction L with
  | nil =>
    rw [show E.eval [] = fun _ ↦ 0 from funext (E.eval_nil)]
    exact contDiff_const
  | cons t ts ih =>
    rw [show E.eval (t :: ts) = fun u ↦ E.evalTerm t u + E.eval ts u from
      funext (E.eval_cons t ts)]
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ E.evalTerm t u) := by
      simp only [ExpEnv.evalTerm]
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
      have hexpC : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
      have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp (E.evalKey t.key * (u : ℂ))) :=
        (hexpC.restrict_scalars ℝ).comp ((contDiff_const (c := E.evalKey t.key)).mul hlin)
      exact ((contDiff_const (c := t.c0)).add ((contDiff_const (c := t.c1)).mul hlin)).mul hexp
    exact ht.add ih

/-- Any function enclosed by `Encloses` is globally $C^\infty$ on `ℝ`. -/
theorem Encloses.contDiff {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : Encloses E B f) : ContDiff ℝ (⊤ : ℕ∞) f := by
  rcases h with ⟨L, _, hfe⟩
  rw [funext hfe]
  exact contDiff_eval E L

/-- Any function enclosed by `PureEncloses` is globally $C^\infty$ on `ℝ`. -/
theorem PureEncloses.contDiff {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : PureEncloses E B f) : ContDiff ℝ (⊤ : ℕ∞) f :=
  h.encloses.contDiff

private theorem PolyContains.insertMerge {B : ExpBall} {L : List (ExpTerm ℂ)}
    (hBL : PolyContains B L) {tB : ExpTerm CBall} {tC : ExpTerm ℂ}
    (ht : tB.key = tC.key ∧ tB.c0.contains tC.c0 ∧ tB.c1.contains tC.c1) :
    PolyContains (ExpTerm.insertMerge CBall.add tB B) (ExpTerm.insertMerge (· + ·) tC L) := by
  unfold PolyContains at *
  induction hBL with
  | nil => exact List.Forall₂.cons ht List.Forall₂.nil
  | @cons b c bs cs hbc hrest ih =>
    dsimp only [ExpTerm.insertMerge]
    rw [ht.1, hbc.1]
    cases ExpKey.cmp tC.key c.key with
    | lt => exact List.Forall₂.cons ht (List.Forall₂.cons hbc hrest)
    | eq =>
      exact List.Forall₂.cons ⟨rfl, CBall.add_contains hbc.2.1 ht.2.1,
        CBall.add_contains hbc.2.2 ht.2.2⟩ hrest
    | gt => exact List.Forall₂.cons hbc ih

private theorem eval_insertMerge (E : ExpEnv) (t : ExpTerm ℂ) (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (ExpTerm.insertMerge (· + ·) t L) u = E.evalTerm t u + E.eval L u := by
  induction L with
  | nil => simp [ExpTerm.insertMerge, ExpEnv.eval]
  | cons h hs ih =>
    dsimp only [ExpTerm.insertMerge]
    cases hcmp : ExpKey.cmp t.key h.key with
    | lt => simp [ExpEnv.eval_cons]
    | eq =>
      have hk := ExpKey.eq_of_cmp_eq hcmp
      simp only [ExpEnv.eval_cons, ExpEnv.evalTerm, hk]
      ring
    | gt =>
      rw [ExpEnv.eval_cons, ih, ExpEnv.eval_cons]
      ring

private theorem insertMerge_c1_zero {t : ExpTerm ℂ} {L : List (ExpTerm ℂ)}
    (ht : t.c1 = 0) (hL : ∀ x ∈ L, x.c1 = 0) :
    ∀ x ∈ ExpTerm.insertMerge (· + ·) t L, x.c1 = 0 := by
  induction L with
  | nil =>
    intro x hx; simp only [ExpTerm.insertMerge, List.mem_singleton] at hx; subst hx; exact ht
  | cons h hs ih =>
    intro x hx
    dsimp only [ExpTerm.insertMerge] at hx
    cases hcmp : ExpKey.cmp t.key h.key <;> rw [hcmp] at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hxh | hx
      · exact ht
      · rw [hxh]; exact hL h List.mem_cons_self
      · exact hL x (List.mem_cons_of_mem h hx)
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [hL h List.mem_cons_self, ht]
      · exact hL x (List.mem_cons_of_mem h hx)
    · simp only [List.mem_cons] at hx
      rcases hx with hxh | hx
      · rw [hxh]; exact hL h List.mem_cons_self
      · exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem h hy)) x hx

/-- Unfolding equation for `ExpTerm.mergeAdd` on an empty left list. -/
theorem ExpTerm.mergeAdd_nil_left {α : Type*} (addFn : α → α → α) (ys : List (ExpTerm α)) :
    ExpTerm.mergeAdd addFn [] ys = ys := by rfl

/-- Unfolding equation for `ExpTerm.mergeAdd` on a cons left list and empty right list. -/
theorem ExpTerm.mergeAdd_cons_nil {α : Type*} (addFn : α → α → α) (x : ExpTerm α)
    (xs : List (ExpTerm α)) :
    ExpTerm.mergeAdd addFn (x :: xs) [] = x :: xs := by rfl

/-- Unfolding equation for `ExpTerm.mergeAdd` on an empty right list. -/
theorem ExpTerm.mergeAdd_nil_right {α : Type*} (addFn : α → α → α) :
    ∀ xs : List (ExpTerm α), ExpTerm.mergeAdd addFn xs [] = xs
  | [] => rfl
  | _ :: _ => rfl

/-- Unfolding equation for `ExpTerm.mergeAdd` on two cons lists. -/
theorem ExpTerm.mergeAdd_cons_cons {α : Type*} (addFn : α → α → α)
    (x : ExpTerm α) (xs : List (ExpTerm α)) (y : ExpTerm α) (ys : List (ExpTerm α)) :
    ExpTerm.mergeAdd addFn (x :: xs) (y :: ys) =
      match ExpKey.cmp x.key y.key with
      | .lt => x :: ExpTerm.mergeAdd addFn xs (y :: ys)
      | .gt => y :: ExpTerm.mergeAdd addFn (x :: xs) ys
      | .eq => ⟨x.key, addFn x.c0 y.c0, addFn x.c1 y.c1⟩ :: ExpTerm.mergeAdd addFn xs ys := by
  cases hcmp : ExpKey.cmp x.key y.key <;>
    simp only [ExpTerm.mergeAdd, ExpTerm.mergeAddAux, hcmp]

/-- Singleton merge equation when `x.key < y.key`. -/
theorem ExpTerm.mergeAdd_singleton_lt {α : Type*} (addFn : α → α → α)
    {x y : ExpTerm α} (h : ExpKey.cmp x.key y.key = .lt) :
    ExpTerm.mergeAdd addFn [x] [y] = [x, y] := by
  rw [ExpTerm.mergeAdd_cons_cons, h]
  rfl

/-- Unfolding identity for `ExpBall.add`. -/
theorem ExpBall.add_def (A B : ExpBall) :
    A.add B = ExpTerm.mergeAdd CBall.add A B := by rfl

/-- Singleton `ExpBall.add` equation when `x.key < y.key`. -/
theorem ExpBall.add_singleton_lt {x y : ExpTerm CBall} (h : ExpKey.cmp x.key y.key = .lt) :
    ExpBall.add [x] [y] = [x, y] :=
  ExpTerm.mergeAdd_singleton_lt CBall.add h

private theorem PolyContains.mergeAdd {B1 B2 : ExpBall} {L1 L2 : List (ExpTerm ℂ)}
    (h1 : PolyContains B1 L1) (h2 : PolyContains B2 L2) :
    PolyContains (ExpTerm.mergeAdd CBall.add B1 B2) (ExpTerm.mergeAdd (· + ·) L1 L2) := by
  unfold PolyContains at *
  induction h1 generalizing B2 L2 with
  | nil =>
    cases h2 <;> rw [ExpTerm.mergeAdd_nil_left, ExpTerm.mergeAdd_nil_left]
    · exact List.Forall₂.nil
    · exact List.Forall₂.cons ‹_› ‹_›
  | @cons b1 c1 bs1 cs1 hbc1 hrest1 ih1 =>
    induction h2 with
    | nil =>
      rw [ExpTerm.mergeAdd_cons_nil, ExpTerm.mergeAdd_cons_nil]
      exact List.Forall₂.cons hbc1 hrest1
    | @cons b2 c2 bs2 cs2 hbc2 hrest2 ih2 =>
      rw [ExpTerm.mergeAdd_cons_cons, ExpTerm.mergeAdd_cons_cons]
      rw [hbc1.1, hbc2.1]
      cases ExpKey.cmp c1.key c2.key with
      | lt =>
        exact List.Forall₂.cons hbc1 (ih1 (List.Forall₂.cons hbc2 hrest2))
      | gt => exact List.Forall₂.cons hbc2 ih2
      | eq =>
        exact List.Forall₂.cons ⟨rfl, CBall.add_contains hbc1.2.1 hbc2.2.1,
          CBall.add_contains hbc1.2.2 hbc2.2.2⟩ (ih1 hrest2)

private theorem eval_mergeAdd (E : ExpEnv) (L1 L2 : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (ExpTerm.mergeAdd (· + ·) L1 L2) u = E.eval L1 u + E.eval L2 u := by
  induction L1 generalizing L2 with
  | nil => simp [ExpTerm.mergeAdd_nil_left, ExpEnv.eval]
  | cons x xs ihx =>
    induction L2 with
    | nil => simp [ExpTerm.mergeAdd_cons_nil, ExpEnv.eval]
    | cons y ys ihy =>
      rw [ExpTerm.mergeAdd_cons_cons]
      cases hcmp : ExpKey.cmp x.key y.key with
      | lt =>
        rw [ExpEnv.eval_cons, ihx (y :: ys)]
        simp only [ExpEnv.eval_cons]; ring
      | gt =>
        rw [ExpEnv.eval_cons, ihy]
        simp only [ExpEnv.eval_cons]; ring
      | eq =>
        have hk := ExpKey.eq_of_cmp_eq hcmp
        simp only [ExpEnv.eval_cons, ExpEnv.evalTerm, hk]
        rw [ihx ys]
        ring

private theorem mergeAdd_c1_zero {L1 L2 : List (ExpTerm ℂ)}
    (h1 : ∀ x ∈ L1, x.c1 = 0) (h2 : ∀ x ∈ L2, x.c1 = 0) :
    ∀ x ∈ ExpTerm.mergeAdd (· + ·) L1 L2, x.c1 = 0 := by
  induction L1 generalizing L2 with
  | nil => simpa [ExpTerm.mergeAdd_nil_left] using h2
  | cons x xs ihx =>
    induction L2 with
    | nil => simpa [ExpTerm.mergeAdd_cons_nil] using h1
    | cons y ys ihy =>
      intro z hz
      rw [ExpTerm.mergeAdd_cons_cons] at hz
      cases hcmp : ExpKey.cmp x.key y.key <;> rw [hcmp] at hz <;> dsimp only at hz
      · simp only [List.mem_cons] at hz
        rcases hz with hzx | hz
        · rw [hzx]; exact h1 x List.mem_cons_self
        · exact ihx (fun w hw ↦ h1 w (List.mem_cons_of_mem x hw)) h2 z hz
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · simp [h1 x List.mem_cons_self, h2 y List.mem_cons_self]
        · exact ihx (fun w hw ↦ h1 w (List.mem_cons_of_mem x hw))
            (fun w hw ↦ h2 w (List.mem_cons_of_mem y hw)) z hz
      · simp only [List.mem_cons] at hz
        rcases hz with hzy | hz
        · rw [hzy]; exact h2 y List.mem_cons_self
        · exact ihy (fun w hw ↦ h2 w (List.mem_cons_of_mem y hw)) z hz

/-- Constant enclosure `ExpBall.const`. -/
theorem ExpBall.const_pureEncloses (E : ExpEnv) {b : CBall} {c : ℂ} (hc : b.contains c) :
    PureEncloses E (ExpBall.const b) (fun _ ↦ c) :=
  ⟨[⟨ExpKey.zero, c, 0⟩], List.Forall₂.cons ⟨rfl, hc, CBall.zero_contains⟩ List.Forall₂.nil,
    fun _ hx ↦ by simp only [List.mem_singleton] at hx; subst hx; rfl,
    fun _ ↦ by simp [ExpEnv.eval, ExpEnv.evalTerm, E.evalKey_zero]⟩

/-- Linear monomial enclosure `ExpBall.linear`. -/
theorem ExpBall.linear_encloses (E : ExpEnv) {b : CBall} {c : ℂ} (hc : b.contains c) :
    Encloses E (ExpBall.linear b) (fun u ↦ c * (u : ℂ)) :=
  ⟨[⟨ExpKey.zero, 0, c⟩], List.Forall₂.cons ⟨rfl, CBall.zero_contains, hc⟩ List.Forall₂.nil,
    fun _ ↦ by simp [ExpEnv.eval, ExpEnv.evalTerm, E.evalKey_zero]⟩

/-- Exponential key enclosure. -/
theorem ExpBall.expKey_pureEncloses (E : ExpEnv) (k : ExpKey) {b : CBall} {c : ℂ}
    (hc : b.contains c) :
    PureEncloses E [⟨k, b, CBall.zero⟩] (fun u ↦ c * Complex.exp (E.evalKey k * (u : ℂ))) :=
  ⟨[⟨k, c, 0⟩], List.Forall₂.cons ⟨rfl, hc, CBall.zero_contains⟩ List.Forall₂.nil,
    fun _ hx ↦ by simp only [List.mem_singleton] at hx; subst hx; rfl,
    fun _ ↦ by simp [ExpEnv.eval, ExpEnv.evalTerm]⟩

/-- Hyperbolic cosine enclosure `ExpBall.cosh`. -/
theorem ExpBall.cosh_pureEncloses (E : ExpEnv) (k nk : ExpKey)
    (hnk : E.evalKey nk = -E.evalKey k) :
    PureEncloses E (ExpBall.cosh k nk) (fun u ↦ Complex.cosh (E.evalKey k * (u : ℂ))) := by
  have half_c : (CBall.one.divNat 2).contains ((1 : ℂ) / 2) :=
    CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  refine ⟨[⟨nk, 1 / 2, 0⟩, ⟨k, 1 / 2, 0⟩],
    List.Forall₂.cons ⟨rfl, half_c, CBall.zero_contains⟩
      (List.Forall₂.cons ⟨rfl, half_c, CBall.zero_contains⟩ List.Forall₂.nil),
    fun t ht ↦ ?_, fun u ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · simp only [ExpEnv.eval, ExpEnv.evalTerm, hnk, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_mul, add_zero, Complex.cosh]
    ring

/-- Hyperbolic sine enclosure `ExpBall.sinh`. -/
theorem ExpBall.sinh_pureEncloses (E : ExpEnv) (k nk : ExpKey)
    (hnk : E.evalKey nk = -E.evalKey k) :
    PureEncloses E (ExpBall.sinh k nk) (fun u ↦ Complex.sinh (E.evalKey k * (u : ℂ))) := by
  have half_c : (CBall.one.divNat 2).contains ((1 : ℂ) / 2) :=
    CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  refine ⟨[⟨nk, -(1 / 2), 0⟩, ⟨k, 1 / 2, 0⟩],
    List.Forall₂.cons ⟨rfl, CBall.neg_contains half_c, CBall.zero_contains⟩
      (List.Forall₂.cons ⟨rfl, half_c, CBall.zero_contains⟩ List.Forall₂.nil),
    fun t ht ↦ ?_, fun u ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · simp only [ExpEnv.eval, ExpEnv.evalTerm, hnk, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, zero_mul, add_zero, Complex.sinh]
    ring

/-- Addition soundness for `Encloses`. -/
theorem ExpBall.add_encloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : Encloses E B1 f1) (h2 : Encloses E B2 f2) :
    Encloses E (B1.add B2) (fun u ↦ f1 u + f2 u) := by
  rcases h1 with ⟨L1, hBL1, hf1⟩
  rcases h2 with ⟨L2, hBL2, hf2⟩
  exact ⟨ExpTerm.mergeAdd (· + ·) L1 L2, hBL1.mergeAdd hBL2,
    fun u ↦ by dsimp only; rw [eval_mergeAdd, hf1 u, hf2 u]⟩

/-- Addition soundness for `PureEncloses`. -/
theorem ExpBall.add_pureEncloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : PureEncloses E B1 f1) (h2 : PureEncloses E B2 f2) :
    PureEncloses E (B1.add B2) (fun u ↦ f1 u + f2 u) := by
  rcases h1 with ⟨L1, hBL1, hc1, hf1⟩
  rcases h2 with ⟨L2, hBL2, hc2, hf2⟩
  exact ⟨ExpTerm.mergeAdd (· + ·) L1 L2, hBL1.mergeAdd hBL2, mergeAdd_c1_zero hc1 hc2,
    fun u ↦ by dsimp only; rw [eval_mergeAdd, hf1 u, hf2 u]⟩

private theorem PolyContains.mapNeg {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L) :
    PolyContains (ExpTerm.mapNeg CBall.neg B) (ExpTerm.mapNeg (-·) L) := by
  induction hBL with
  | nil => exact List.Forall₂.nil
  | @cons b c bs cs hbc hrest ih =>
    exact List.Forall₂.cons ⟨hbc.1, CBall.neg_contains hbc.2.1, CBall.neg_contains hbc.2.2⟩ ih

private theorem eval_mapNeg (E : ExpEnv) (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (ExpTerm.mapNeg (-·) L) u = -E.eval L u := by
  induction L with
  | nil => simp [ExpTerm.mapNeg, ExpEnv.eval]
  | cons t ts ih =>
    rw [ExpTerm.mapNeg, List.map_cons, ExpEnv.eval_cons]
    rw [ExpTerm.mapNeg] at ih
    rw [ih, ExpEnv.eval_cons, ExpEnv.evalTerm, ExpEnv.evalTerm]
    ring

/-- Negation soundness for `Encloses`. -/
theorem ExpBall.neg_encloses {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ} (h : Encloses E B f) :
    Encloses E B.neg (fun u ↦ -f u) := by
  rcases h with ⟨L, hBL, hf⟩
  exact ⟨ExpTerm.mapNeg (-·) L, hBL.mapNeg, fun u ↦ by dsimp only; rw [eval_mapNeg, hf u]⟩

/-- Negation soundness for `PureEncloses`. -/
theorem ExpBall.neg_pureEncloses {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : PureEncloses E B f) : PureEncloses E B.neg (fun u ↦ -f u) := by
  rcases h with ⟨L, hBL, hc1, hf⟩
  refine ⟨ExpTerm.mapNeg (-·) L, hBL.mapNeg, fun t ht ↦ ?_,
    fun u ↦ by dsimp only; rw [eval_mapNeg, hf u]⟩
  simp only [ExpTerm.mapNeg, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  simp [hc1 s hs]

/-- Subtraction soundness for `Encloses`. -/
theorem ExpBall.sub_encloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : Encloses E B1 f1) (h2 : Encloses E B2 f2) :
    Encloses E (B1.sub B2) (fun u ↦ f1 u - f2 u) := by
  simpa [ExpBall.sub, sub_eq_add_neg] using add_encloses h1 (neg_encloses h2)

/-- Subtraction soundness for `PureEncloses`. -/
theorem ExpBall.sub_pureEncloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : PureEncloses E B1 f1) (h2 : PureEncloses E B2 f2) :
    PureEncloses E (B1.sub B2) (fun u ↦ f1 u - f2 u) := by
  simpa [ExpBall.sub, sub_eq_add_neg] using add_pureEncloses h1 (neg_pureEncloses h2)

private theorem PolyContains.mapSmul {zB : CBall} {zC : ℂ} (hz : zB.contains zC)
    {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L) :
    PolyContains (ExpTerm.mapSmul CBall.mul zB B) (ExpTerm.mapSmul (· * ·) zC L) := by
  induction hBL with
  | nil => exact List.Forall₂.nil
  | @cons b c bs cs hbc hrest ih =>
    exact List.Forall₂.cons
      ⟨hbc.1, CBall.mul_contains hz hbc.2.1, CBall.mul_contains hz hbc.2.2⟩ ih

private theorem eval_mapSmul (E : ExpEnv) (z : ℂ) (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (ExpTerm.mapSmul (· * ·) z L) u = z * E.eval L u := by
  induction L with
  | nil => simp [ExpTerm.mapSmul, ExpEnv.eval]
  | cons t ts ih =>
    rw [ExpTerm.mapSmul, List.map_cons, ExpEnv.eval_cons]
    rw [ExpTerm.mapSmul] at ih
    rw [ih, ExpEnv.eval_cons, ExpEnv.evalTerm, ExpEnv.evalTerm]
    ring

/-- Left scalar multiplication soundness for `Encloses`. -/
theorem ExpBall.smul_encloses {E : ExpEnv} {zB : CBall} {z : ℂ} (hz : zB.contains z)
    {B : ExpBall} {f : ℝ → ℂ} (h : Encloses E B f) :
    Encloses E (B.smul zB) (fun u ↦ z * f u) := by
  rcases h with ⟨L, hBL, hf⟩
  exact ⟨ExpTerm.mapSmul (· * ·) z L, hBL.mapSmul hz,
    fun u ↦ by dsimp only; rw [eval_mapSmul, hf u]⟩

/-- Left scalar multiplication soundness for `PureEncloses`. -/
theorem ExpBall.smul_pureEncloses {E : ExpEnv} {zB : CBall} {z : ℂ} (hz : zB.contains z)
    {B : ExpBall} {f : ℝ → ℂ} (h : PureEncloses E B f) :
    PureEncloses E (B.smul zB) (fun u ↦ z * f u) := by
  rcases h with ⟨L, hBL, hc1, hf⟩
  refine ⟨ExpTerm.mapSmul (· * ·) z L, hBL.mapSmul hz, fun t ht ↦ ?_,
    fun u ↦ by dsimp only; rw [eval_mapSmul, hf u]⟩
  simp only [ExpTerm.mapSmul, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  simp [hc1 s hs]

private theorem PolyContains.mulSingle {tB : ExpTerm CBall} {tC : ExpTerm ℂ}
    (ht : tB.key = tC.key ∧ tB.c0.contains tC.c0 ∧ tB.c1.contains tC.c1)
    {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L) :
    PolyContains (ExpTerm.mulSingle CBall.mul tB B) (ExpTerm.mulSingle (· * ·) tC L) := by
  induction hBL with
  | nil => exact List.Forall₂.nil
  | @cons b c bs cs hbc hrest ih =>
    exact List.Forall₂.cons ⟨by simp [ExpKey.add, ht.1, hbc.1],
      CBall.mul_contains ht.2.1 hbc.2.1, CBall.mul_contains ht.2.1 hbc.2.2⟩ ih

private theorem eval_mulSingle (E : ExpEnv) {t : ExpTerm ℂ} (ht1 : t.c1 = 0)
    (L : List (ExpTerm ℂ)) (u : ℝ) :
    E.eval (ExpTerm.mulSingle (· * ·) t L) u = E.evalTerm t u * E.eval L u := by
  induction L with
  | nil => simp [ExpTerm.mulSingle, ExpEnv.eval]
  | cons s ss ih =>
    rw [ExpTerm.mulSingle, List.map_cons, ExpEnv.eval_cons]
    rw [ExpTerm.mulSingle] at ih
    rw [ih, ExpEnv.eval_cons]
    simp only [ExpEnv.evalTerm, ht1, zero_mul, add_zero, E.evalKey_add, add_mul, Complex.exp_add]
    ring

private theorem PolyContains.mulList {B1 B2 : ExpBall} {L1 L2 : List (ExpTerm ℂ)}
    (h1 : PolyContains B1 L1) (h2 : PolyContains B2 L2) :
    PolyContains (ExpTerm.mulList CBall.add CBall.mul B1 B2)
      (ExpTerm.mulList (· + ·) (· * ·) L1 L2) := by
  unfold ExpTerm.mulList
  have gen : ∀ (accB : ExpBall) (accL : List (ExpTerm ℂ)), PolyContains accB accL →
      PolyContains (B1.foldl (fun acc t ↦ ExpTerm.mergeAdd CBall.add acc
        (ExpTerm.mulSingle CBall.mul t B2)) accB)
      (L1.foldl (fun acc t ↦ ExpTerm.mergeAdd (· + ·) acc
        (ExpTerm.mulSingle (· * ·) t L2)) accL) := by
    induction h1 with
    | nil => intro accB accL hacc; exact hacc
    | @cons b c bs cs hbc hrest ih =>
      intro accB accL hacc
      exact ih _ _ (hacc.mergeAdd (h2.mulSingle hbc))
  exact gen [] [] List.Forall₂.nil

private theorem eval_mulList (E : ExpEnv) {L1 L2 : List (ExpTerm ℂ)}
    (hc1 : ∀ t ∈ L1, t.c1 = 0) (u : ℝ) :
    E.eval (ExpTerm.mulList (· + ·) (· * ·) L1 L2) u = E.eval L1 u * E.eval L2 u := by
  unfold ExpTerm.mulList
  have gen : ∀ acc : List (ExpTerm ℂ),
      E.eval (L1.foldl (fun a t ↦ ExpTerm.mergeAdd (· + ·) a (ExpTerm.mulSingle (· * ·) t L2))
        acc) u =
      E.eval acc u + E.eval L1 u * E.eval L2 u := by
    induction L1 with
    | nil => intro acc; simp [ExpEnv.eval]
    | cons x xs ih =>
      intro acc
      have hx1 : x.c1 = 0 := hc1 x List.mem_cons_self
      rw [List.foldl_cons, ih (fun y hy ↦ hc1 y (List.mem_cons_of_mem x hy)),
        eval_mergeAdd, eval_mulSingle E hx1 L2 u, ExpEnv.eval_cons]
      ring
  simpa [ExpEnv.eval] using gen []

/-- Product soundness when the left factor is `PureEncloses` and the right is `Encloses`. -/
theorem ExpBall.mul_encloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : PureEncloses E B1 f1) (h2 : Encloses E B2 f2) :
    Encloses E (B1.mul B2) (fun u ↦ f1 u * f2 u) := by
  rcases h1 with ⟨L1, hBL1, hc1, hf1⟩
  rcases h2 with ⟨L2, hBL2, hf2⟩
  exact ⟨ExpTerm.mulList (· + ·) (· * ·) L1 L2, hBL1.mulList hBL2,
    fun u ↦ by dsimp only; rw [eval_mulList E hc1 u, hf1 u, hf2 u]⟩

/-- Product soundness when both factors are `PureEncloses`. -/
theorem ExpBall.mul_pureEncloses {E : ExpEnv} {B1 B2 : ExpBall} {f1 f2 : ℝ → ℂ}
    (h1 : PureEncloses E B1 f1) (h2 : PureEncloses E B2 f2) :
    PureEncloses E (B1.mul B2) (fun u ↦ f1 u * f2 u) := by
  rcases h1 with ⟨L1, hBL1, hc1, hf1⟩
  rcases h2 with ⟨L2, hBL2, hc2, hf2⟩
  refine ⟨ExpTerm.mulList (· + ·) (· * ·) L1 L2, hBL1.mulList hBL2, ?_,
    fun u ↦ by dsimp only; rw [eval_mulList E hc1 u, hf1 u, hf2 u]⟩
  unfold ExpTerm.mulList
  clear hc1 hBL1 hBL2 hf1 hf2
  have gen : ∀ acc : List (ExpTerm ℂ), (∀ t ∈ acc, t.c1 = 0) →
      ∀ t ∈ L1.foldl (fun a s ↦ ExpTerm.mergeAdd (· + ·) a (ExpTerm.mulSingle (· * ·) s L2)) acc,
        t.c1 = 0 := by
    induction L1 with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      refine ih _ (mergeAdd_c1_zero hacc fun y hy ↦ ?_)
      simp only [ExpTerm.mulSingle, List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      simp [hc2 z hz]
  exact gen [] (fun _ h ↦ by simp at h)

private theorem PolyContains.conjList {B : ExpBall} {L : List (ExpTerm ℂ)}
    (hBL : PolyContains B L) :
    PolyContains (ExpTerm.conjList CBall.add CBall.conj B)
      (ExpTerm.conjList (· + ·) star L) := by
  unfold ExpTerm.conjList
  have gen : ∀ accB accL, PolyContains accB accL →
      PolyContains (B.foldl (fun acc t ↦ ExpTerm.insertMerge CBall.add
        ⟨t.key.conj, t.c0.conj, t.c1.conj⟩ acc) accB)
      (L.foldl (fun acc t ↦ ExpTerm.insertMerge (· + ·)
        ⟨t.key.conj, star t.c0, star t.c1⟩ acc) accL) := by
    induction hBL with
    | nil => intro accB accL hacc; exact hacc
    | @cons b c bs cs hbc hrest ih =>
      intro accB accL hacc
      exact ih _ _ (hacc.insertMerge ⟨by simp [hbc.1],
        CBall.conj_contains hbc.2.1, CBall.conj_contains hbc.2.2⟩)
  exact gen [] [] List.Forall₂.nil

private theorem eval_conjList (E : ExpEnv) {L : List (ExpTerm ℂ)}
    (hk5 : ∀ t ∈ L, t.key.k5 = 0) (u : ℝ) :
    E.eval (ExpTerm.conjList (· + ·) star L) u = star (E.eval L u) := by
  unfold ExpTerm.conjList
  have gen : ∀ acc : List (ExpTerm ℂ),
      E.eval (L.foldl (fun a t ↦ ExpTerm.insertMerge (· + ·)
        ⟨t.key.conj, star t.c0, star t.c1⟩ a) acc) u =
      E.eval acc u + star (E.eval L u) := by
    induction L with
    | nil => intro acc; simp [ExpEnv.eval]
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih (fun y hy ↦ hk5 y (List.mem_cons_of_mem x hy)),
        eval_insertMerge, ExpEnv.eval_cons, star_add]
      have htx : E.evalTerm ⟨x.key.conj, star x.c0, star x.c1⟩ u = star (E.evalTerm x u) := by
        simp only [ExpEnv.evalTerm, E.evalKey_conj (hk5 x List.mem_cons_self), star_mul,
          star_add, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
        ring
      rw [htx]; ring
  simpa [ExpEnv.eval] using gen []

private theorem poly_all_k5_of_forall₂ {B : ExpBall} {L : List (ExpTerm ℂ)}
    (hBL : PolyContains B L) (hk : B.all (fun t ↦ t.key.k5 == 0) = true) :
    ∀ t ∈ L, t.key.k5 = 0 := by
  induction hBL with
  | nil => intro _ h; simp at h
  | @cons b c bs cs hbc hrest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hk
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hbc.1 ▸ hk.1
    · exact ih hk.2 t ht

/-- Conjugation soundness for `k5 = 0` `PureEncloses` balls. -/
theorem ExpBall.conj_pureEncloses {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : PureEncloses E B f) (hk : B.all (fun t ↦ t.key.k5 == 0) = true) :
    PureEncloses E B.conj (fun u ↦ star (f u)) := by
  rcases h with ⟨L, hBL, hc1, hf⟩
  have hk5 := poly_all_k5_of_forall₂ hBL hk
  refine ⟨ExpTerm.conjList (· + ·) star L, hBL.conjList, ?_,
    fun u ↦ by dsimp only; rw [eval_conjList E hk5 u, hf u]⟩
  unfold ExpTerm.conjList
  clear hBL hk hf hk5
  have gen : ∀ acc : List (ExpTerm ℂ), (∀ t ∈ acc, t.c1 = 0) →
      ∀ t ∈ L.foldl (fun a s ↦ ExpTerm.insertMerge (· + ·)
        ⟨s.key.conj, star s.c0, star s.c1⟩ a) acc, t.c1 = 0 := by
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      exact ih (fun y hy ↦ hc1 y (List.mem_cons_of_mem x hy)) _
        (insertMerge_c1_zero (by simp [hc1 x List.mem_cons_self]) hacc)
  exact gen [] (fun _ h ↦ by simp at h)

/-- Real-part soundness for `k5 = 0` `PureEncloses` balls. -/
theorem ExpBall.rePart_pureEncloses {E : ExpEnv} {B : ExpBall} {f : ℝ → ℂ}
    (h : PureEncloses E B f) (hk : B.all (fun t ↦ t.key.k5 == 0) = true) :
    PureEncloses E B.rePart (fun u ↦ (((f u).re : ℝ) : ℂ)) := by
  have h12 : (CBall.one.divNat 2).contains ((1 / 2 : ℝ) : ℂ) := by
    simpa [one_div] using CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  refine (smul_pureEncloses h12 (add_pureEncloses h (conj_pureEncloses h hk))).congr fun u ↦ ?_
  apply Complex.ext
  · simp; ring
  · simp

private theorem hasDerivAt_evalTerm_pure (E : ExpEnv) {t : ExpTerm ℂ} (ht1 : t.c1 = 0) (u : ℝ) :
    HasDerivAt (fun s ↦ E.evalTerm t s) (E.evalTerm ⟨t.key, E.evalKey t.key * t.c0, 0⟩ u) u := by
  simp only [ExpEnv.evalTerm, ht1, zero_mul, add_zero]
  have hlin : HasDerivAt (fun s : ℝ ↦ E.evalKey t.key * (s : ℂ)) (E.evalKey t.key) u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul (E.evalKey t.key)
  exact ((Complex.hasDerivAt_exp _).comp u hlin |>.const_mul t.c0).congr_deriv (by ring)

/-- Derivative soundness for `PureEncloses` balls. -/
theorem ExpBall.deriv_pureEncloses {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    {B : ExpBall} {f : ℝ → ℂ} (h : PureEncloses E B f) :
    PureEncloses E (B.deriv Benv) (_root_.deriv f) := by
  rcases h with ⟨L, hBL, hc1, hf⟩
  have hL' : PolyContains (B.deriv Benv)
      (L.map fun t ↦ ⟨t.key, E.evalKey t.key * t.c0 + t.c1, E.evalKey t.key * t.c1⟩) := by
    clear hc1 hf
    unfold PolyContains ExpBall.deriv
    induction hBL with
    | nil => exact List.Forall₂.nil
    | @cons b c bs cs hbc hrest ih =>
      exact List.Forall₂.cons ⟨hbc.1,
        CBall.add_contains
          (CBall.mul_contains (hbc.1 ▸ ExpEnvBall.evalKey_contains hBE c.key) hbc.2.1)
          hbc.2.2,
        CBall.mul_contains (hbc.1 ▸ ExpEnvBall.evalKey_contains hBE c.key) hbc.2.2⟩ ih
  refine ⟨L.map fun t ↦ ⟨t.key, E.evalKey t.key * t.c0 + t.c1, E.evalKey t.key * t.c1⟩,
    hL', ?_, fun u ↦ ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩
    simp [hc1 s hs]
  · rw [funext hf]
    clear hf hBL hL'
    induction L with
    | nil =>
      rw [show E.eval [] = fun _ ↦ 0 from funext (E.eval_nil), deriv_const]
      simp [ExpEnv.eval]
    | cons t ts ih =>
      have hd1 := hasDerivAt_evalTerm_pure E (hc1 t List.mem_cons_self) u
      have hts_diff : DifferentiableAt ℝ (E.eval ts) u :=
        (contDiff_eval E ts).differentiable (by decide) u
      have hd_tot : HasDerivAt (E.eval (t :: ts))
          (E.evalTerm ⟨t.key, E.evalKey t.key * t.c0, 0⟩ u + _root_.deriv (E.eval ts) u) u := by
        simpa [funext (E.eval_cons t ts)] using hd1.fun_add hts_diff.hasDerivAt
      rw [hd_tot.deriv, ih (fun s hs ↦ hc1 s (List.mem_cons_of_mem t hs))]
      simp only [List.map_cons, ExpEnv.eval_cons, hc1 t List.mem_cons_self, add_zero, mul_zero]

/-- Point evaluation soundness at `u = 1` whenever `A.allExpSafe Benv = true`. -/
theorem ExpBall.evalAt1_contains {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    {B : ExpBall} {f : ℝ → ℂ} (h : Encloses E B f) (hsafe : B.allExpSafe Benv = true) :
    (B.evalAt1 Benv).contains (f 1) := by
  rcases h with ⟨L, hBL, hf⟩
  rw [hf 1]
  clear hf
  unfold ExpBall.evalAt1
  have gen : ∀ (accB : CBall) (accC : ℂ), accB.contains accC →
      ∀ (B1 : ExpBall) (L1 : List (ExpTerm ℂ)),
        PolyContains B1 L1 → B1.allExpSafe Benv = true →
        (B1.foldl (fun acc t ↦ acc.add (if t.key == ExpKey.zero then t.c0.add t.c1
          else (t.c0.add t.c1).mul (Benv.evalKey t.key).exp)) accB).contains
          (accC + E.eval L1 1) := by
    intro accB accC hacc B1 L1 hB1L1 hsf
    induction hB1L1 generalizing accB accC with
    | nil => simpa [ExpEnv.eval] using hacc
    | @cons b c bs cs hbc hrest ih =>
      simp only [ExpBall.allExpSafe, List.all_cons, Bool.and_eq_true] at hsf
      rw [List.foldl_cons, ExpEnv.eval_cons, ← add_assoc]
      refine ih _ _ ?_ hsf.2
      refine CBall.add_contains hacc ?_
      have hc01 : (b.c0.add b.c1).contains (c.c0 + c.c1) := CBall.add_contains hbc.2.1 hbc.2.2
      simp only [ExpEnv.evalTerm, Complex.ofReal_one, mul_one]
      split_ifs with h0
      · have hk0 : c.key = ExpKey.zero := hbc.1 ▸ (beq_iff_eq.mp h0)
        simpa [hk0, E.evalKey_zero] using hc01
      · have hsafe_e : (Benv.evalKey b.key).expSafe = true :=
          (Bool.or_eq_true _ _).mp hsf.1 |>.resolve_left h0
        have hmu : (Benv.evalKey b.key).contains (E.evalKey c.key) :=
          hbc.1 ▸ ExpEnvBall.evalKey_contains hBE c.key
        exact CBall.mul_contains hc01
          (CBall.exp_contains (by simpa [CBall.expSafe] using hsafe_e) hmu)
  simpa [zero_add] using gen CBall.zero 0 CBall.zero_contains B L hBL hsafe

/-! ### Section 3: Exact Definite Integration on `[0, 1]` -/

private theorem integral_lin_exp_01 {μ : ℂ} (hμ : μ ≠ 0) (c0 c1 : ℂ) :
    ∫ u in (0 : ℝ)..1, (c0 + c1 * (u : ℂ)) * Complex.exp (μ * (u : ℂ)) =
      (((c0 + c1) / μ - c1 / μ ^ 2) * Complex.exp μ) - (c0 / μ - c1 / μ ^ 2) := by
  let F : ℝ → ℂ := fun u ↦ ((c0 + c1 * (u : ℂ)) / μ - c1 / μ ^ 2) * Complex.exp (μ * (u : ℂ))
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((c0 + c1 * (u : ℂ)) * Complex.exp (μ * (u : ℂ))) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ ↦ (c0 + c1 * (s : ℂ)) / μ - c1 / μ ^ 2) (c1 / μ) u := by
      simpa using
        (((hasDerivAt_id u).ofReal_comp.const_mul c1).const_add c0 |>.div_const μ).sub_const
          (c1 / μ ^ 2)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
        (Complex.exp (μ * (u : ℂ)) * μ) u :=
      (Complex.hasDerivAt_exp _).comp u
        (by simpa using (hasDerivAt_id u).ofReal_comp.const_mul μ)
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hμ]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (c0 + c1 * (u : ℂ)) * Complex.exp (μ * (u : ℂ))) MeasureTheory.volume 0 1 := by
    have : Continuous (fun u : ℝ ↦ (c0 + c1 * (u : ℂ)) * Complex.exp (μ * (u : ℂ))) := by
      fun_prop
    exact this.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [F]

private theorem integral_lin_zero_01 (c0 c1 : ℂ) :
    ∫ u in (0 : ℝ)..1, (c0 + c1 * (u : ℂ)) * Complex.exp (0 * (u : ℂ)) = c0 + c1 / 2 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c0 * (s : ℂ) + c1 * ((s : ℂ) ^ 2 / 2))
        ((c0 + c1 * (u : ℂ)) * Complex.exp (0 * (u : ℂ))) u := by
    intro u _
    have hs := (hasDerivAt_id u).ofReal_comp
    have h1 := hs.const_mul c0
    have h2 := ((hs.pow 2).div_const 2).const_mul c1
    refine (h1.add h2).congr_deriv ?_
    simp
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (c0 + c1 * (u : ℂ)) * Complex.exp (0 * (u : ℂ))) MeasureTheory.volume 0 1 := by
    have : Continuous (fun u : ℝ ↦ (c0 + c1 * (u : ℂ)) * Complex.exp (0 * (u : ℂ))) := by
      fun_prop
    exact this.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp; ring

private theorem integral_eval_sum (E : ExpEnv) (L : List (ExpTerm ℂ)) (a b : ℝ) :
    ∫ u in a..b, E.eval L u = (L.map fun t ↦ ∫ u in a..b, E.evalTerm t u).sum := by
  induction L with
  | nil => simp [ExpEnv.eval]
  | cons t ts ih =>
    have htc : IntervalIntegrable (E.evalTerm t) MeasureTheory.volume a b := by
      have : Continuous (E.evalTerm t) := by unfold ExpEnv.evalTerm; fun_prop
      exact this.intervalIntegrable a b
    have htsc : IntervalIntegrable (E.eval ts) MeasureTheory.volume a b :=
      (contDiff_eval E ts).continuous.intervalIntegrable a b
    rw [show (fun u ↦ E.eval (t :: ts) u) = fun u ↦ E.evalTerm t u + E.eval ts u from
        funext (E.eval_cons t ts),
      intervalIntegral.integral_add htc htsc, ih, List.map_cons, List.sum_cons]

/-- Soundness of `ExpBall.integrate01` whenever `A.allIntSafe Benv = true`. -/
theorem ExpBall.integrate01_contains {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    {B : ExpBall} {f : ℝ → ℂ} (h : Encloses E B f) (hsafe : B.allIntSafe Benv = true) :
    (B.integrate01 Benv).contains (∫ u in (0 : ℝ)..1, f u) := by
  rcases h with ⟨L, hBL, hf⟩
  rw [funext hf, integral_eval_sum]
  clear hf
  unfold ExpBall.integrate01
  have gen : ∀ (accB : CBall) (accC : ℂ), accB.contains accC →
      ∀ (B1 : ExpBall) (L1 : List (ExpTerm ℂ)),
        PolyContains B1 L1 → B1.allIntSafe Benv = true →
        (B1.foldl (fun acc t ↦ acc.add (if t.key == ExpKey.zero then t.c0.add (t.c1.divNat 2)
          else
            let mu := Benv.evalKey t.key
            let mu2 := mu.mul mu
            let c1m2 := t.c1.div mu2
            ((((t.c0.add t.c1).div mu).sub c1m2).mul mu.exp).sub
              ((t.c0.div mu).sub c1m2))) accB).contains
          (accC + (L1.map fun t ↦ ∫ u in (0 : ℝ)..1, E.evalTerm t u).sum) := by
    intro accB accC hacc B1 L1 hB1L1 hsf
    induction hB1L1 generalizing accB accC with
    | nil => simpa using hacc
    | @cons b c bs cs hbc hrest ih =>
      simp only [ExpBall.allIntSafe, List.all_cons, Bool.and_eq_true] at hsf
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
      refine ih _ _ ?_ hsf.2
      refine CBall.add_contains hacc ?_
      split_ifs with h0
      · have hk0 : c.key = ExpKey.zero := hbc.1 ▸ (beq_iff_eq.mp h0)
        simp only [ExpEnv.evalTerm, hk0, E.evalKey_zero, integral_lin_zero_01]
        exact CBall.add_contains hbc.2.1 (CBall.divNat_contains (d := 2) (by decide) hbc.2.2)
      · have hsf_t : (Benv.evalKey b.key).canInv = true ∧
            ((Benv.evalKey b.key).mul (Benv.evalKey b.key)).canInv = true ∧
            (Benv.evalKey b.key).expSafe = true := by
          simpa [Bool.and_assoc] using (Bool.or_eq_true _ _).mp hsf.1 |>.resolve_left h0
        have hmu : (Benv.evalKey b.key).contains (E.evalKey c.key) :=
          hbc.1 ▸ ExpEnvBall.evalKey_contains hBE c.key
        have hmu_ne : E.evalKey c.key ≠ 0 :=
          CBall.neZero_spec (CBall.neZero_of_canInv hsf_t.1) hmu
        simp only [ExpEnv.evalTerm, integral_lin_exp_01 hmu_ne]
        have hmu2 : ((Benv.evalKey b.key).mul (Benv.evalKey b.key)).contains
            (E.evalKey c.key ^ 2) := by
          rw [sq]; exact CBall.mul_contains hmu hmu
        have hc1m2 := CBall.div_contains hsf_t.2.1 hbc.2.2 hmu2
        have hc01 := CBall.add_contains hbc.2.1 hbc.2.2
        have hterm1 := CBall.sub_contains (CBall.div_contains hsf_t.1 hc01 hmu) hc1m2
        have hterm0 := CBall.sub_contains (CBall.div_contains hsf_t.1 hbc.2.1 hmu) hc1m2
        have hexp := CBall.exp_contains (by simpa [CBall.expSafe] using hsf_t.2.2) hmu
        exact CBall.sub_contains (CBall.mul_contains hterm1 hexp) hterm0
  simpa [zero_add] using gen CBall.zero 0 CBall.zero_contains B L hBL hsafe

end

end Papers.arxiv_2605_14702
