module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
public import Papers.arxiv_2609_14064.KatreWadikar
public import Papers.arxiv_2609_14064.MatrixTracePowers
public import Papers.arxiv_2609_14064.TracePoly
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 3: Matrix Sums of Seventh Powers over Non-Commutative Rings

Formalizes Section 3 (`p = 7`) of Kochrekar and Garge (*Matrices over non-commutative rings as
sums of fifth and seventh powers*, `arXiv:2609.14064`, lines 389–532) over an arbitrary
associative unital ring `R` under standard Lean axioms.

## Main declarations
* `lem_l7` — `[G, Lemma 2.8]`: `7 • r ∈ tracePowerSubmonoid R 2 7`.
* `lcalc73_M1234_identity`, `lem_lcalc73_first`, `commutator_mem_tracePowerSubmonoid_three_seven`,
  `cyclicSum_seven_mem_tracePowerSubmonoid_three`, `lem_lcalc73` — Lemma `\label{lcalc73}` (all
  three `7`-cycles, together with full commutator and `7`-cycle membership in `T_{7, 3}`).
* `lbi7_add`, `lbi7_add_eq`, `lem_lbi7` — Lemma `\label{lbi7}` (exact `18`-cycle non-commutative
  seventh-power difference formula and finite-sum reduction).
* `t74_M1234_identity`, `thm_t74`, `thm_t74_of_le` — Theorem `\label{t74}` with the sign-corrected
  `-M₁ ^ 7 + M₂ ^ 7 + M₃ ^ 7 - M₄ ^ 7` identity (proved for all `4 ≤ n`).
* `thm_tcalc74_i`..`thm_tcalc74_v`, `thm_tcalc74` — Theorem `\label{tcalc74}` (`4 ≤ n`, covering
  the paper's range `4 ≤ n ≤ 6`).
* `thm_seventh_powers_final`, `thm_seventh_powers_final_commutator`, `thm_tcalc74_of_three_le`,
  `thm_seventh_powers_final_of_three_le`, `thm_seventh_powers_final_three` — unlabelled Final
  Theorem (lines 524–525, proved for `4 ≤ n`) and its unital-ring extension down to `n = 3`.

## Source correspondence
* `waring-noncomm-final.tex` Lemma `\label{l7}` (lines 392–394), Lemma `\label{lcalc73}`
  (lines 399–437), Lemma `\label{lbi7}` (lines 439–471), Theorem `\label{t74}` (lines 473–508),
  Theorem `\label{tcalc74}` (lines 509–521), and Final Theorem (lines 524–528).
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

private theorem sub_mem_seven {R : Type*} [Ring R] {n : ℕ} {x y : R}
    (hx : x ∈ tracePowerSubmonoid R n 7) (hy : y ∈ tracePowerSubmonoid R n 7) :
    x - y ∈ tracePowerSubmonoid R n 7 := by
  rw [sub_eq_add_neg]
  exact (tracePowerSubmonoid R n 7).add_mem hx
    (neg_mem_tracePowerSubmonoid (Or.inl (by decide)) hy)

private theorem neg_cyclicSum_seven_head {R : Type*} [Ring R]
    (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : R) :
    -cyclicSum ![x₁, x₂, x₃, x₄, x₅, x₆, x₇] =
      cyclicSum ![-x₁, x₂, x₃, x₄, x₅, x₆, x₇] := by
  rw [neg_cyclicSum]; congr 1; ext i; fin_cases i <;> rfl

section LemmaL7

private def companion2_7 {S : Type*} [Ring S] (t d : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of ![![t, -d], ![1, 0]]

private theorem companion2_7_trace_pow_seven {S : Type*} [CommRing S] (t d : S) :
    (companion2_7 t d ^ 7).trace =
      t ^ 7 - 7 * t ^ 5 * d + 14 * t ^ 3 * d ^ 2 - 7 * t * d ^ 3 := by
  let M := companion2_7 t d
  have h2 : M ^ 2 = Matrix.of ![![t ^ 2 - d, -(t * d)], ![t, -d]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, companion2_7, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h3 : M ^ 3 =
      Matrix.of ![![t ^ 3 - 2 * t * d, -(t ^ 2 * d - d ^ 2)], ![t ^ 2 - d, -(t * d)]] := by
    rw [pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, companion2_7, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  have h4 : M ^ 4 =
      Matrix.of ![![t ^ 4 - 3 * t ^ 2 * d + d ^ 2, -(t ^ 3 * d - 2 * t * d ^ 2)],
        ![t ^ 3 - 2 * t * d, -(t ^ 2 * d - d ^ 2)]] := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  change (M ^ 7).trace = _
  rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, Matrix.trace_fin_two, h4, h3]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem l7_poly_identity :
    ∃ B : Fin 7 → Matrix (Fin 2) (Fin 2) (Polynomial ℤ),
      ∑ i : Fin 7, (B i ^ 7).trace = 7 • Polynomial.X := by
  let X : Polynomial ℤ := Polynomial.X
  let Q7 : Polynomial ℤ := -2 * X ^ 10 + 28 * X ^ 9 - 122 * X ^ 8 + 215 * X ^ 7 -
    70 * X ^ 6 + 22 * X ^ 5 - 3 * X ^ 4 + X ^ 3 - X
  let B1 := companion2_7 (3 * X) (X ^ 3); let B2 := companion2_7 (3 * X) (X ^ 2 + X)
  let B3 := companion2_7 X (X ^ 3 + 1); let B4 := -(companion2_7 1 (Q7 + 1))
  let B5 := companion2_7 1 Q7; let B6 := companion2_7 1 (-Q7 + 1)
  let B7 := -(companion2_7 1 (-Q7))
  refine ⟨![B1, B2, B3, B4, B5, B6, B7], ?_⟩
  have hodd : Odd 7 := by decide
  rw [show (∑ i : Fin 7, (![B1, B2, B3, B4, B5, B6, B7] i ^ 7).trace) =
      (B1 ^ 7).trace + (B2 ^ 7).trace + (B3 ^ 7).trace + (B4 ^ 7).trace +
        (B5 ^ 7).trace + (B6 ^ 7).trace + (B7 ^ 7).trace by rw [Fin.sum_univ_seven]; rfl]
  dsimp only [B1, B2, B3, B4, B5, B6, B7]
  rw [hodd.neg_pow, Matrix.trace_neg, hodd.neg_pow, Matrix.trace_neg]
  simp only [companion2_7_trace_pow_seven]; dsimp only [Q7, X]
  rw [nsmul_eq_mul]; norm_num; ring

/-- `[G, Lemma 2.8]`: for any unital ring `R` and `r : R`, `7 • r` lies in
`tracePowerSubmonoid R 2 7`. -/
theorem lem_l7 {R : Type*} [Ring R] (r : R) :
    7 • r ∈ tracePowerSubmonoid R 2 7 := by
  rcases l7_poly_identity with ⟨B, hB⟩
  let φ : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) r fun a ↦ (Int.commute_cast r a).symm
  have hφ_sum : ∑ i : Fin 7, ((B i).map φ ^ 7).trace = 7 • r := by
    have h1 := congrArg φ hB
    rw [map_sum, map_nsmul, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X] at h1
    have hterm : ∀ i : Fin 7, φ ((B i ^ 7).trace) = ((B i).map φ ^ 7).trace := fun i ↦ by
      rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    simpa only [hterm] using h1
  rw [← hφ_sum]
  exact (tracePowerSubmonoid R 2 7).sum_mem fun i _ ↦
    trace_pow_mem_tracePowerSubmonoid 2 7 ((B i).map φ)

end LemmaL7

section LemmaLcalc73

private def lcalc73Mat (sa sf sg : Bool) : Fin 3 → Fin 3 → NCPoly 6 :=
  ![ ![ncVar 3, if sa then ncNeg (ncVar 0) else ncVar 0,
       if sf then ncNeg (ncVar 4) else ncVar 4]
   , ![ncZero, ncZero, ncVar 1]
   , ![if sg then ncNeg (ncVar 5) else ncVar 5, ncVar 2, ncZero] ]

private def lcalc73Poly : NCPoly 6 :=
  let vb := ncVar (1 : Fin 6); let vc := ncVar (2 : Fin 6); let ve := ncVar (3 : Fin 6)
  let vf := ncVar (4 : Fin 6); let vg := ncVar (5 : Fin 6)
  let lhs := ncSub
    (ncAdd (ncMatTracePow (lcalc73Mat false false false) 7)
      (ncMatTracePow (lcalc73Mat true false false) 7))
    (ncAdd (ncMatTracePow (lcalc73Mat false true false) 7)
      (ncMatTracePow (lcalc73Mat false false true) 7))
  let rhs := ncSmul 4 (ncSum
    [ ncCyclicSum7 ve ve ve ve ve vf vg, ncCyclicSum7 vb vg ve ve ve vf vc
    , ncCyclicSum7 vb vc vb vg ve vf vc, ncCyclicSum7 ve vf vg vf vg vf vg ])
  ncSub lhs rhs

private theorem lcalc73Poly_eq : lcalc73Poly = [] := by rfl

private theorem lcalc73Mat_eval {R : Type*} [Ring R] (a b c e f g : R) (sa sf sg : Bool) :
    (Matrix.of fun i j ↦ ncEval ![a, b, c, e, f, g] (lcalc73Mat sa sf sg i j)) =
      Matrix.of ![![e, if sa then -a else a, if sf then -f else f],
        ![0, 0, b], ![if sg then -g else g, c, 0]] := by
  cases sa <;> cases sf <;> cases sg <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [lcalc73Mat]

/-- Exact trace-power identity in the proof of Lemma `\label{lcalc73}` (lines 433–434). -/
theorem lcalc73_M1234_identity {R : Type*} [Ring R] (a b c e f g : R) :
    let M₁ : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![e, a, f], ![0, 0, b], ![g, c, 0]]
    let M₂ : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![e, -a, f], ![0, 0, b], ![g, c, 0]]
    let M₃ : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![e, a, -f], ![0, 0, b], ![g, c, 0]]
    let M₄ : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![e, a, f], ![0, 0, b], ![-g, c, 0]]
    (M₁ ^ 7 + M₂ ^ 7 - M₃ ^ 7 - M₄ ^ 7).trace =
      4 • (cyclicSum ![e, e, e, e, e, f, g] + cyclicSum ![b, g, e, e, e, f, c] +
        cyclicSum ![b, c, b, g, e, f, c] + cyclicSum ![e, f, g, f, g, f, g]) := by
  have h0 := ncEval_eq_zero_of_eq ![a, b, c, e, f, g] lcalc73Poly_eq
  simp only [lcalc73Poly, ncEval_ncSub, ncEval_ncAdd, ncEval_ncMatTracePow, ncEval_ncSmul,
    ncEval_ncSum, ncEval_ncCyclicSum7, ncEval_ncVar, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, lcalc73Mat_eval, Bool.false_eq_true, ite_true,
    ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val] at h0
  have hsub := sub_eq_zero.mp h0
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul] at hsub
  simp only [← add_assoc] at hsub
  dsimp only
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, ← sub_add_eq_sub_sub]
  exact hsub

/-- First seven-cycle in Lemma `\label{lcalc73}`: `C(b, g, e, e, e, f, c) ∈ T_{7, 3}`. -/
theorem lem_lcalc73_first {R : Type*} [Ring R] (b c e f g : R) :
    cyclicSum ![b, g, e, e, e, f, c] ∈ tracePowerSubmonoid R 3 7 := by
  let M : R → R → R → R → Matrix (Fin 3) (Fin 3) R := fun sa sf sg x ↦
    Matrix.of ![![e, sa, sf], ![0, 0, x], ![sg, c, 0]]
  let S : R → R := fun x ↦
    (M 0 f g x ^ 7 + M (-0) f g x ^ 7 - M 0 (-f) g x ^ 7 - M 0 f (-g) x ^ 7).trace
  have hS_mem : ∀ x : R, S x ∈ tracePowerSubmonoid R 3 7 := fun x ↦ by
    dsimp only [S]; rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
    exact sub_mem_seven (sub_mem_seven ((tracePowerSubmonoid R 3 7).add_mem
      (trace_pow_mem_tracePowerSubmonoid 3 7 _) (trace_pow_mem_tracePowerSubmonoid 3 7 _))
      (trace_pow_mem_tracePowerSubmonoid 3 7 _)) (trace_pow_mem_tracePowerSubmonoid 3 7 _)
  have hdiff_eq : S b - S (-b) = 8 • cyclicSum ![b, g, e, e, e, f, c] := by
    dsimp only [S, M]
    rw [lcalc73_M1234_identity 0 b c e f g, lcalc73_M1234_identity 0 (-b) c e f g]
    have h2 : cyclicSum ![-b, c, -b, g, e, f, c] = cyclicSum ![b, c, b, g, e, f, c] := by
      simp only [cyclicSum_seven, neg_mul, mul_neg, neg_neg]
    rw [← neg_cyclicSum_seven_head b g e e e f c, h2, show (8 : ℕ) = 4 + 4 from rfl, add_nsmul]
    simp only [smul_add, smul_neg]; abel
  have h8 : 8 • cyclicSum ![b, g, e, e, e, f, c] ∈ tracePowerSubmonoid R 3 7 :=
    hdiff_eq ▸ sub_mem_seven (hS_mem b) (hS_mem (-b))
  have h7 : 7 • cyclicSum ![b, g, e, e, e, f, c] ∈ tracePowerSubmonoid R 3 7 :=
    tracePowerSubmonoid_mono (by decide : 2 ≤ 3) (by decide : 7 ≠ 0) (lem_l7 _)
  exact cor_coprimecor_nat (by decide : Nat.Prime 7) (Or.inl (by decide : Odd 7))
    (by decide : Nat.Coprime 8 7) h8 h7

/-- Range version of the first cycle in Lemma `\label{lcalc73}` (line 436): `C(b,g,e,e,e,f,c)`
belongs to `T_{7, n}` for all `n ≥ 3` (in particular `3 ≤ n ≤ 5`). -/
theorem lem_lcalc73_first_of_le {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n)
    (b c e f g : R) :
    cyclicSum ![b, g, e, e, e, f, c] ∈ tracePowerSubmonoid R n 7 :=
  tracePowerSubmonoid_mono hn (by decide : 7 ≠ 0) (lem_lcalc73_first b c e f g)

/-- Every ring commutator `x * y - y * x` belongs to `T_{7, 3}`. -/
theorem commutator_mem_tracePowerSubmonoid_three_seven {R : Type*} [Ring R] (x y : R) :
    x * y - y * x ∈ tracePowerSubmonoid R 3 7 := by
  have hdiff : cyclicSum ![y, 1, 1, 1, 1, x, 1] - cyclicSum ![x, 1, 1, 1, 1, y, 1] =
      3 • (x * y - y * x) := by
    simp only [cyclicSum_seven, one_mul, mul_one]
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel
  have h3 : 3 • (x * y - y * x) ∈ tracePowerSubmonoid R 3 7 := by
    rw [← hdiff]; exact sub_mem_seven (lem_lcalc73_first y 1 1 x 1) (lem_lcalc73_first x 1 1 y 1)
  have h7 : 7 • (x * y - y * x) ∈ tracePowerSubmonoid R 3 7 :=
    tracePowerSubmonoid_mono (by decide : 2 ≤ 3) (by decide : 7 ≠ 0) (lem_l7 _)
  exact cor_coprimecor_nat (by decide : Nat.Prime 7) (Or.inl (by decide : Odd 7))
    (by decide : Nat.Coprime 3 7) h3 h7

/-- Every seven-cycle in any unital ring `R` belongs to `T_{7, 3}`. -/
theorem cyclicSum_seven_mem_tracePowerSubmonoid_three {R : Type*} [Ring R] (t : Fin 7 → R) :
    cyclicSum t ∈ tracePowerSubmonoid R 3 7 := by
  rcases prop_p1 t with ⟨c, hc, r, hct⟩
  rcases mem_commutatorSubgroup_iff_exists_sum.mp hc with ⟨q, a, b, _, rfl⟩
  have hcomm : (∑ j : Fin q, (a j * b j - b j * a j)) ∈ tracePowerSubmonoid R 3 7 :=
    (tracePowerSubmonoid R 3 7).sum_mem fun j _ ↦
      commutator_mem_tracePowerSubmonoid_three_seven (a j) (b j)
  have h7 : 7 • r ∈ tracePowerSubmonoid R 3 7 :=
    tracePowerSubmonoid_mono (by decide : 2 ≤ 3) (by decide : 7 ≠ 0) (lem_l7 r)
  rw [hct]; exact (tracePowerSubmonoid R 3 7).add_mem hcomm h7

/-- Lemma `\label{lcalc73}` (lines 399–403): all three `7`-cycles lie in `T_{7, 3}`. -/
theorem lem_lcalc73 {R : Type*} [Ring R] (a b c d e f g : R) :
    cyclicSum ![b, g, e, e, e, f, c] ∈ tracePowerSubmonoid R 3 7 ∧
      cyclicSum ![b, c, b, g, e, f, c] ∈ tracePowerSubmonoid R 3 7 ∧
      cyclicSum ![a, d, e, a, d, f, g] ∈ tracePowerSubmonoid R 3 7 :=
  ⟨lem_lcalc73_first b c e f g, cyclicSum_seven_mem_tracePowerSubmonoid_three _,
    cyclicSum_seven_mem_tracePowerSubmonoid_three _⟩

end LemmaLcalc73

section LemmaLbi7

private def lbi7Poly : NCPoly 2 :=
  let a := ncVar (0 : Fin 2); let b := ncVar (1 : Fin 2)
  let rhs := ncAdd (ncAdd (ncPow a 7) (ncPow b 7)) (ncSum
    [ ncCyclicSum7 a a a a a a b, ncCyclicSum7 a a a a a b b
    , ncCyclicSum7 a a a a b a b, ncCyclicSum7 a a a a b b b
    , ncCyclicSum7 a a a b a a b, ncCyclicSum7 a a a b a b b
    , ncCyclicSum7 a a a b b a b, ncCyclicSum7 a a a b b b b
    , ncCyclicSum7 a a b a a b b, ncCyclicSum7 a a b a b a b
    , ncCyclicSum7 a a b a b b b, ncCyclicSum7 a a b b a b b
    , ncCyclicSum7 a a b b b a b, ncCyclicSum7 a a b b b b b
    , ncCyclicSum7 a b a b a b b, ncCyclicSum7 a b a b b b b
    , ncCyclicSum7 a b b a b b b, ncCyclicSum7 a b b b b b b ])
  ncSub (ncPow (ncAdd a b) 7) rhs

private theorem lbi7Poly_eq : lbi7Poly = [] := by rfl

/-- Exact 18-cycle expansion of `(a + b) ^ 7` in Lemma `\label{lbi7}` (lines 445–463). -/
theorem lbi7_add {R : Type*} [Ring R] (a b : R) :
    (a + b) ^ 7 = a ^ 7 + b ^ 7 + (
      cyclicSum ![a, a, a, a, a, a, b] + cyclicSum ![a, a, a, a, a, b, b] +
      cyclicSum ![a, a, a, a, b, a, b] + cyclicSum ![a, a, a, a, b, b, b] +
      cyclicSum ![a, a, a, b, a, a, b] + cyclicSum ![a, a, a, b, a, b, b] +
      cyclicSum ![a, a, a, b, b, a, b] + cyclicSum ![a, a, a, b, b, b, b] +
      cyclicSum ![a, a, b, a, a, b, b] + cyclicSum ![a, a, b, a, b, a, b] +
      cyclicSum ![a, a, b, a, b, b, b] + cyclicSum ![a, a, b, b, a, b, b] +
      cyclicSum ![a, a, b, b, b, a, b] + cyclicSum ![a, a, b, b, b, b, b] +
      cyclicSum ![a, b, a, b, a, b, b] + cyclicSum ![a, b, a, b, b, b, b] +
      cyclicSum ![a, b, b, a, b, b, b] + cyclicSum ![a, b, b, b, b, b, b]) := by
  let ρ : Fin 2 → R := ![a, b]
  have h0 := ncEval_eq_zero_of_eq ρ lbi7Poly_eq
  simp only [lbi7Poly, ncEval_ncSub, ncEval_ncPow, ncEval_ncAdd, ncEval_ncSum,
    ncEval_ncCyclicSum7, ncEval_ncVar, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ρ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rw [sub_eq_zero.mp h0]; abel

/-- Negated-slot-0 identity in Lemma `\label{lbi7}` (line 469): `a ^ 7 + b ^ 7` expressed as
`(a + b) ^ 7` plus the 18 negated-slot-0 seven-cycles. -/
theorem lbi7_add_eq {R : Type*} [Ring R] (a b : R) :
    a ^ 7 + b ^ 7 = (a + b) ^ 7 + (
      cyclicSum ![-a, a, a, a, a, a, b] + cyclicSum ![-a, a, a, a, a, b, b] +
      cyclicSum ![-a, a, a, a, b, a, b] + cyclicSum ![-a, a, a, a, b, b, b] +
      cyclicSum ![-a, a, a, b, a, a, b] + cyclicSum ![-a, a, a, b, a, b, b] +
      cyclicSum ![-a, a, a, b, b, a, b] + cyclicSum ![-a, a, a, b, b, b, b] +
      cyclicSum ![-a, a, b, a, a, b, b] + cyclicSum ![-a, a, b, a, b, a, b] +
      cyclicSum ![-a, a, b, a, b, b, b] + cyclicSum ![-a, a, b, b, a, b, b] +
      cyclicSum ![-a, a, b, b, b, a, b] + cyclicSum ![-a, a, b, b, b, b, b] +
      cyclicSum ![-a, b, a, b, a, b, b] + cyclicSum ![-a, b, a, b, b, b, b] +
      cyclicSum ![-a, b, b, a, b, b, b] + cyclicSum ![-a, b, b, b, b, b, b]) := by
  rw [eq_sub_of_add_eq (lbi7_add a b).symm, sub_eq_add_neg]
  simp only [neg_add, neg_cyclicSum_seven_head]

/-- Lemma `\label{lbi7}` (lines 439–443): any finite sum of `l ≥ 1` seventh powers equals a
single seventh power plus a finite sum of seven-cycles. -/
theorem lem_lbi7 {R : Type*} [Ring R] {l : ℕ} (hl : 1 ≤ l) (c : Fin l → R) :
    ∃ S : Finset (Fin 7 → R),
      (∑ j, c j ^ 7) = (∑ j, c j) ^ 7 + ∑ t ∈ S, cyclicSum t :=
  finset_sum_pow_prime_eq_single_pow (by decide : Nat.Prime 7) hl c

end LemmaLbi7

section TheoremT74

private def t74Mat (sb se : Bool) : Fin 4 → Fin 4 → NCPoly 7 :=
  ![ ![ncZero, ncVar 0, ncZero, ncZero]
   , ![ncVar 6, ncZero, if sb then ncVar 1 else ncNeg (ncVar 1), ncZero]
   , ![ncZero, ncVar 5, ncZero, ncVar 2]
   , ![ncZero, ncZero, if se then ncNeg (ncVar 4) else ncVar 4, ncVar 3] ]

private def t74Poly : NCPoly 7 :=
  let va := ncVar (0 : Fin 7); let vb := ncVar (1 : Fin 7); let vc := ncVar (2 : Fin 7)
  let vd := ncVar (3 : Fin 7); let ve := ncVar (4 : Fin 7); let vf := ncVar (5 : Fin 7)
  let vg := ncVar (6 : Fin 7)
  let lhs := ncAdd
    (ncAdd (ncNeg (ncMatTracePow (t74Mat false false) 7)) (ncMatTracePow (t74Mat true false) 7))
    (ncSub (ncMatTracePow (t74Mat false true) 7) (ncMatTracePow (t74Mat true true) 7))
  let rhs := ncSmul 4 (ncAdd (ncCyclicSum7 vb vc vd vd vd ve vf)
    (ncCyclicSum7 va vb vc vd ve vf vg))
  ncSub lhs rhs

private theorem t74Poly_eq : t74Poly = [] := by rfl

private theorem t74Mat_eval {R : Type*} [Ring R] (a b c d e f g : R) (sb se : Bool) :
    (Matrix.of fun i j ↦ ncEval ![a, b, c, d, e, f, g] (t74Mat sb se i j)) =
      Matrix.of ![![0, a, 0, 0], ![g, 0, if sb then b else -b, 0], ![0, f, 0, c],
        ![0, 0, if se then -e else e, d]] := by
  cases sb <;> cases se <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [t74Mat]

/-- Sign-corrected trace-power identity in the proof of Theorem `\label{t74}` (line 505):
`(-M₁ ^ 7 + M₂ ^ 7 + M₃ ^ 7 - M₄ ^ 7).trace = 4 • (C(b,c,d,d,d,e,f) + C(a,b,c,d,e,f,g))`. -/
theorem t74_M1234_identity {R : Type*} [Ring R] (a b c d e f g : R) :
    let M₁ : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of ![![0, a, 0, 0], ![g, 0, -b, 0], ![0, f, 0, c], ![0, 0, e, d]]
    let M₂ : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of ![![0, a, 0, 0], ![g, 0, b, 0], ![0, f, 0, c], ![0, 0, e, d]]
    let M₃ : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of ![![0, a, 0, 0], ![g, 0, -b, 0], ![0, f, 0, c], ![0, 0, -e, d]]
    let M₄ : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of ![![0, a, 0, 0], ![g, 0, b, 0], ![0, f, 0, c], ![0, 0, -e, d]]
    (-M₁ ^ 7 + M₂ ^ 7 + M₃ ^ 7 - M₄ ^ 7).trace =
      4 • (cyclicSum ![b, c, d, d, d, e, f] + cyclicSum ![a, b, c, d, e, f, g]) := by
  have h0 := ncEval_eq_zero_of_eq ![a, b, c, d, e, f, g] t74Poly_eq
  simp only [t74Poly, ncEval_ncSub, ncEval_ncAdd, ncEval_ncNeg, ncEval_ncMatTracePow,
    ncEval_ncSmul, ncEval_ncCyclicSum7, ncEval_ncVar, t74Mat_eval, Bool.false_eq_true, ite_true,
    ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val] at h0
  have hsub := sub_eq_zero.mp h0
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul, ← add_sub_assoc] at hsub
  dsimp only; rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]
  exact hsub

/-- Theorem `\label{t74}` (lines 473–508): every seven-cycle `C(a, b, c, d, e, f, g)` belongs
to `T_{7, 4}`. -/
theorem thm_t74 {R : Type*} [Ring R] (a b c d e f g : R) :
    cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R 4 7 := by
  have hsum_mem : 4 • (cyclicSum ![b, c, d, d, d, e, f] + cyclicSum ![a, b, c, d, e, f, g]) ∈
      tracePowerSubmonoid R 4 7 := by
    rw [← t74_M1234_identity a b c d e f g, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_neg]
    refine sub_mem_seven ((tracePowerSubmonoid R 4 7).add_mem ((tracePowerSubmonoid R 4 7).add_mem
      (neg_mem_tracePowerSubmonoid (Or.inl (by decide)) (trace_pow_mem_tracePowerSubmonoid 4 7 _))
      (trace_pow_mem_tracePowerSubmonoid 4 7 _)) (trace_pow_mem_tracePowerSubmonoid 4 7 _))
      (trace_pow_mem_tracePowerSubmonoid 4 7 _)
  have h4 : 4 • cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R 4 7 := by
    rw [show 4 • cyclicSum ![a, b, c, d, e, f, g] =
        4 • (cyclicSum ![b, c, d, d, d, e, f] + cyclicSum ![a, b, c, d, e, f, g]) -
          4 • cyclicSum ![b, c, d, d, d, e, f] by rw [smul_add, add_sub_cancel_left]]
    exact sub_mem_seven hsum_mem ((tracePowerSubmonoid R 4 7).nsmul_mem
      (tracePowerSubmonoid_mono (by decide : 3 ≤ 4) (by decide : 7 ≠ 0)
        (lem_lcalc73_first b f d e c)) 4)
  have h7 : 7 • cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R 4 7 :=
    tracePowerSubmonoid_mono (by decide : 2 ≤ 4) (by decide : 7 ≠ 0) (lem_l7 _)
  exact cor_coprimecor_nat (by decide : Nat.Prime 7) (Or.inl (by decide : Odd 7))
    (by decide : Nat.Coprime 4 7) h4 h7

/-- General order `4 ≤ n` form of Theorem `\label{t74}` (covering the paper's `4 ≤ n ≤ 6`). -/
theorem thm_t74_of_le {R : Type*} [Ring R] {n : ℕ} (hn : 4 ≤ n) (a b c d e f g : R) :
    cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R n 7 :=
  tracePowerSubmonoid_mono hn (by decide : 7 ≠ 0) (thm_t74 a b c d e f g)

end TheoremT74

section TheoremTcalc74AndFinal

private theorem pow_seven_mem_of_one_le {R : Type*} [Ring R] {n : ℕ} (hn1 : 1 ≤ n) (a : R) :
    a ^ 7 ∈ tracePowerSubmonoid R n 7 := by
  let M : Matrix (Fin 1) (Fin 1) R := Matrix.diagonal fun _ ↦ a
  have hpow : (M ^ 7).trace = a ^ 7 := by simp [M, Matrix.diagonal_pow]
  rw [← hpow, ← embedMatrix_pow_trace (Fin.castLEEmb hn1) M (by decide : 7 ≠ 0)]
  exact trace_pow_mem_tracePowerSubmonoid n 7 (embedMatrix (Fin.castLEEmb hn1) M)

private theorem nsmul_seven_mem_of_cyc {R : Type*} [Ring R] {n : ℕ}
    (hcyc : ∀ t : Fin 7 → R, cyclicSum t ∈ tracePowerSubmonoid R n 7) (r : R) :
    7 • r ∈ tracePowerSubmonoid R n 7 := by
  have heq : cyclicSum ![r, 1, 1, 1, 1, 1, 1] = 7 • r := by
    simp only [cyclicSum_seven, one_mul, mul_one, succ_nsmul, zero_nsmul, zero_add]
  exact heq ▸ hcyc ![r, 1, 1, 1, 1, 1, 1]

private theorem commutator_mem_seven_of_cyc {R : Type*} [Ring R] {n : ℕ}
    (hcyc : ∀ t : Fin 7 → R, cyclicSum t ∈ tracePowerSubmonoid R n 7) (x y : R) :
    x * y - y * x ∈ tracePowerSubmonoid R n 7 := by
  have hsub : cyclicSum ![1, 1, 1, 1, 1, 1, x * y] - cyclicSum ![1, 1, 1, 1, 1, x, y] =
      x * y - y * x := by
    simp only [cyclicSum_seven, one_mul, mul_one]; abel
  exact hsub ▸ sub_mem_seven (hcyc ![1, 1, 1, 1, 1, 1, x * y]) (hcyc ![1, 1, 1, 1, 1, x, y])

private theorem cyclicSum_sum_finset_eq_finset_sum_seven {R : Type*} [Semiring R] :
    ∀ {m : ℕ} (S_f : Fin m → Finset (Fin 7 → R)),
      ∃ S : Finset (Fin 7 → R),
        (∑ k : Fin m, ∑ t ∈ S_f k, cyclicSum t) = ∑ t ∈ S, cyclicSum t
  | 0, _ => ⟨∅, by simp⟩
  | m + 1, S_f => by
    rcases cyclicSum_sum_finset_eq_finset_sum_seven fun k : Fin m ↦ S_f k.castSucc with ⟨S₁, hS₁⟩
    rcases cyclicSum_add_finset_eq_finset_sum (by decide : 1 ≤ 7) S₁ (S_f (Fin.last m)) with
      ⟨S, hS⟩
    exact ⟨S, by rw [Fin.sum_univ_castSucc, hS₁, hS]⟩

private theorem finset_cyclicSum_eq_commutator_add_seven {R : Type*} [Ring R]
    (S : Finset (Fin 7 → R)) :
    ∃ (q : ℕ) (a b : Fin q → R) (s : R),
      1 ≤ q ∧ (∑ t ∈ S, cyclicSum t) = (∑ j, (a j * b j - b j * a j)) + 7 • s := by
  choose u_t hu_mem hu_eq using fun t : Fin 7 → R ↦ cyclicSum_eq_sum_commutators_add_nsmul t
  rcases mem_commutatorSubgroup_iff_exists_sum.mp
      ((commutatorSubgroup R).sum_mem fun t _ ↦ hu_mem t) with ⟨q, a, b, hq, hcomm⟩
  refine ⟨q, a, b, ∑ t ∈ S, ((List.finRange 7).map t).prod, hq, ?_⟩
  rw [Finset.sum_congr rfl fun t _ ↦ hu_eq t, Finset.sum_add_distrib, hcomm, ← Finset.smul_sum]

private theorem tcalc74_of_cyc {R : Type*} [Ring R] {n : ℕ} (hn1 : 1 ≤ n)
    (hcyc : ∀ t : Fin 7 → R, cyclicSum t ∈ tracePowerSubmonoid R n 7) :
    (∀ a b c d e f g : R,
      cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R n 7 ∧
        a ^ 7 ∈ tracePowerSubmonoid R n 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 7) + 7 • s) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s) := by
  have hii : ∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 7 := by
    intro r; constructor
    · intro hr
      rcases (mem_tracePowerSubmonoid_iff_exists_sum (by decide : 7 ≠ 0)).mp hr with ⟨m, f, hm, rfl⟩
      choose S_f hS_f using fun k : Fin m ↦ prop_p3 (by decide : Nat.Prime 7) (f k)
      rcases cyclicSum_sum_finset_eq_finset_sum_seven S_f with ⟨S, hS⟩
      let c : Fin (m * n) → R := fun j ↦
        f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).2
      have hc_sum : (∑ k : Fin m, ∑ i : Fin n, (f k) i i ^ 7) = ∑ j : Fin (m * n), c j ^ 7 := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
          dsimp [c]; rw [finProdFinEquiv.symm_apply_apply]
      refine ⟨S, m * n, c, Nat.mul_pos hm hn1, ?_⟩
      rw [Finset.sum_congr rfl fun k _ ↦ hS_f k, Finset.sum_add_distrib, hc_sum, hS, add_comm]
    · rintro ⟨S, l, c, _, rfl⟩
      exact (tracePowerSubmonoid R n 7).add_mem
        ((tracePowerSubmonoid R n 7).sum_mem fun t _ ↦ hcyc t)
        ((tracePowerSubmonoid R n 7).sum_mem fun j _ ↦ pow_seven_mem_of_one_le hn1 (c j))
  have hiii : ∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 7 := by
    intro r; constructor
    · intro hr
      rcases (hii r).mp hr with ⟨S₁, l, c, hl, rfl⟩
      rcases lem_lbi7 hl c with ⟨S₂, hS₂⟩
      rcases cyclicSum_add_finset_eq_finset_sum (by decide : 1 ≤ 7) S₁ S₂ with ⟨S, hS⟩
      exact ⟨S, ∑ j, c j, by rw [hS₂, add_comm ((∑ j, c j) ^ 7), ← add_assoc, hS]⟩
    · rintro ⟨S, c, rfl⟩
      exact (hii _).mpr ⟨S, 1, fun _ ↦ c, le_rfl, by simp⟩
  have hiv : ∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧ r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 7) + 7 • s := by
    intro r; constructor
    · intro hr
      rcases (hii r).mp hr with ⟨S, l, c, hl, rfl⟩
      rcases finset_cyclicSum_eq_commutator_add_seven S with ⟨q, a, b, s, hq, hS_eq⟩
      exact ⟨q, l, a, b, c, s, hq, hl, by rw [hS_eq]; abel⟩
    · rintro ⟨q, l, a, b, c, s, _, _, rfl⟩
      exact (tracePowerSubmonoid R n 7).add_mem ((tracePowerSubmonoid R n 7).add_mem
        ((tracePowerSubmonoid R n 7).sum_mem fun j _ ↦ commutator_mem_seven_of_cyc hcyc (a j) (b j))
        ((tracePowerSubmonoid R n 7).sum_mem fun j _ ↦ pow_seven_mem_of_one_le hn1 (c j)))
        (nsmul_seven_mem_of_cyc hcyc s)
  have hv : ∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s := by
    intro r; constructor
    · intro hr
      rcases (hiii r).mp hr with ⟨S, c, rfl⟩
      rcases finset_cyclicSum_eq_commutator_add_seven S with ⟨q, a, b, s, hq, hS_eq⟩
      exact ⟨q, a, b, c, s, hq, by rw [hS_eq]; abel⟩
    · rintro ⟨q, a, b, c, s, hq, rfl⟩
      exact (hiv _).mpr ⟨q, 1, a, b, fun _ ↦ c, s, hq, le_rfl, by simp⟩
  exact ⟨fun a b c d e f g ↦ ⟨hcyc _, pow_seven_mem_of_one_le hn1 a⟩, hii, hiii, hiv, hv⟩

private theorem seven_tuple_eta {R : Type*} (t : Fin 7 → R) :
    t = ![t 0, t 1, t 2, t 3, t 4, t 5, t 6] := by ext i; fin_cases i <;> rfl

private theorem all_cyc_of_four_le {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n)
    (t : Fin 7 → R) : cyclicSum t ∈ tracePowerSubmonoid R n 7 :=
  seven_tuple_eta t ▸ thm_t74_of_le hn4 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)

/-- Combined statement of Theorem `\label{tcalc74}` (lines 509–518) for all `4 ≤ n` (covering
the paper's `4 ≤ n ≤ 6` range). -/
theorem thm_tcalc74 {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) :
    (∀ a b c d e f g : R,
      cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R n 7 ∧
        a ^ 7 ∈ tracePowerSubmonoid R n 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 7) + 7 • s) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s) :=
  tcalc74_of_cyc (by omega) (all_cyc_of_four_le hn4)

/-- Part (i) of Theorem `\label{tcalc74}` (line 512): for `4 ≤ n`, all seven-cycles and seventh
powers belong to `T_{7, n}`. -/
theorem thm_tcalc74_i {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) (a b c d e f g : R) :
    cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R n 7 ∧
      a ^ 7 ∈ tracePowerSubmonoid R n 7 :=
  (thm_tcalc74 hn4).1 a b c d e f g

/-- Part (ii) of Theorem `\label{tcalc74}` (line 513): characterization of `T_{7, n}` as sums
of seven-cycles and at least one seventh power for `4 ≤ n`. -/
theorem thm_tcalc74_ii {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 7 :=
  (thm_tcalc74 hn4).2.1 r

/-- Part (iii) of Theorem `\label{tcalc74}` (line 514): single-seventh-power and seven-cycle
characterization of `T_{7, n}` for `4 ≤ n`. -/
theorem thm_tcalc74_iii {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 7 :=
  (thm_tcalc74 hn4).2.2.1 r

/-- Part (iv) of Theorem `\label{tcalc74}` (line 515): commutator-and-power modulo `7R`
characterization of `T_{7, n}` for `4 ≤ n`. -/
theorem thm_tcalc74_iv {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 7) + 7 • s :=
  (thm_tcalc74 hn4).2.2.2.1 r

/-- Part (v) of Theorem `\label{tcalc74}` (line 516): commutator-and-single-power modulo `7R`
characterization of `T_{7, n}` for `4 ≤ n`. -/
theorem thm_tcalc74_v {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n) {r : R} :
    r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s :=
  (thm_tcalc74 hn4).2.2.2.2 r

/-- Unlabelled Final Theorem (lines 524–525): for `4 ≤ n`, `A : M_n(R)` is a sum of seventh
powers if and only if `A.trace` is a sum of seven-cycles and a single seventh power. -/
theorem thm_seventh_powers_final {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 7 A ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 7 :=
  (thm_t2 (by omega) (by decide) A).trans (thm_tcalc74_iii hn4)

/-- Commutator-modulo-`7R` form of the unlabelled Final Theorem (lines 524–525) for `4 ≤ n`. -/
theorem thm_seventh_powers_final_commutator {R : Type*} [Ring R] {n : ℕ} (hn4 : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsSumOfPowers 7 A ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s :=
  (thm_t2 (by omega) (by decide) A).trans (thm_tcalc74_v hn4)

private theorem all_cyc_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn3 : 3 ≤ n)
    (t : Fin 7 → R) : cyclicSum t ∈ tracePowerSubmonoid R n 7 :=
  tracePowerSubmonoid_mono hn3 (by decide : 7 ≠ 0)
    (cyclicSum_seven_mem_tracePowerSubmonoid_three t)

/-- Unital-ring extension of Theorem `\label{tcalc74}` to all `n ≥ 3` (including `n = 3`,
closing the `n = 3, p = 7` question in the closing remark via
`commutator_mem_tracePowerSubmonoid_three_seven`). -/
theorem thm_tcalc74_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn3 : 3 ≤ n) :
    (∀ a b c d e f g : R,
      cyclicSum ![a, b, c, d, e, f, g] ∈ tracePowerSubmonoid R n 7 ∧
        a ^ 7 ∈ tracePowerSubmonoid R n 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (l : ℕ) (c : Fin l → R),
        1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 7) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q l : ℕ) (a b : Fin q → R) (c : Fin l → R) (s : R),
        1 ≤ q ∧ 1 ≤ l ∧
        r = (∑ j, (a j * b j - b j * a j)) + (∑ j, c j ^ 7) + 7 • s) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R n 7 ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ r = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s) :=
  tcalc74_of_cyc (by omega) (all_cyc_of_three_le hn3)

/-- Unital-ring extension of the Final Theorem to all `n ≥ 3`: characterization of sums of
seventh powers in `M_n(R)` both via seven-cycles and via commutators modulo `7R`. -/
theorem thm_seventh_powers_final_of_three_le {R : Type*} [Ring R] {n : ℕ} (hn3 : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (IsSumOfPowers 7 A ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 7) ∧
    (IsSumOfPowers 7 A ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s) :=
  ⟨(thm_t2 (by omega) (by decide) A).trans ((thm_tcalc74_of_three_le hn3).2.2.1 A.trace),
    (thm_t2 (by omega) (by decide) A).trans ((thm_tcalc74_of_three_le hn3).2.2.2.2 A.trace)⟩

/-- Explicit `n = 3` specialization of `thm_seventh_powers_final_of_three_le`. -/
theorem thm_seventh_powers_final_three {R : Type*} [Ring R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    (IsSumOfPowers 7 A ↔
      ∃ (S : Finset (Fin 7 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 7) ∧
    (IsSumOfPowers 7 A ↔
      ∃ (q : ℕ) (a b : Fin q → R) (c s : R),
        1 ≤ q ∧ A.trace = (∑ j, (a j * b j - b j * a j)) + c ^ 7 + 7 • s) :=
  thm_seventh_powers_final_of_three_le (le_refl 3) A

end TheoremTcalc74AndFinal

end

end Papers.arxiv_2609_14064
