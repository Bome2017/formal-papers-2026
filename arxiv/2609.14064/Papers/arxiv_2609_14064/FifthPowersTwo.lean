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
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Subsection 2.1: Fifth Powers of `2 × 2` Matrices over Non-Commutative Rings

Formalizes Subsection 2.1 (`n = 2`, `p = 5`) of Kochrekar and Garge (*Matrices over
non-commutative rings as sums of fifth and seventh powers*, `arXiv:2609.14064`, lines 193–328)
over an arbitrary associative unital ring `R` under standard Lean axioms.

## Main declarations
* `r52_trace_formula`, `r52_cycles_mem_S52`, `rem_r52` — Remark `\label{r52}`: trace formula
  for `A ^ 5` (`A ∈ M_2(R)`), with the typo `C(x, x, x, z, y)` corrected to `C(x, x, x, y, z)`,
  and classification of `S_{5, 2}`.
* `lbi5_add`, `lbi5_add_eq`, `lbi5_cycles_mem_S52`, `lem_lbi5` — Lemma `\label{lbi5}`:
  non-commutative fifth-power binomial expansion and finite-sum reduction to a single fifth power
  modulo `S_{5, 2}` cyclic sums.
* `lem_pg5r` — `[G, Lemma 2.5]`: `5 • r ∈ tracePowerSubmonoid R 2 5` via an
  explicit five-matrix companion identity in `M_2(ℤ[X])`.
* `lcalc52_sub_C`, `lcalc52_add_D`, `lcalc52_typeA_diff`, `lcalc52_PT`, `lem_lcalc52_typeA`,
  `lem_lcalc52_typeB`, `lem_lcalc52` — Lemma `\label{lcalc52}`: both generating five-cycle types
  `C(w, w, z, x, y)` and `C(x, y, z, y, z)` belong to `tracePowerSubmonoid R 2 5`.
* `commutator_mem_tracePowerSubmonoid_two_five`, `cyclicSum_five_mem_tracePowerSubmonoid_two`,
  `s52_cyclicSum_mem_tracePowerSubmonoid_two` — unital-ring commutator and arbitrary 5-cycle
  membership in `tracePowerSubmonoid R 2 5`.
* `pow_five_mem_tracePowerSubmonoid_two`, `thm_t52_i`, `thm_t52_ii`, `thm_t52_iii`, `thm_t52`,
  `thm_t52final`, `thm_t52_all_cycles`, `thm_t52final_all` — Theorems `\label{t52}` and
  `\label{t52final}`, together with unrestricted-cycle corollaries over unital rings.

## Source correspondence
* `waring-noncomm-final.tex` Subsection 2.1 (lines 193–328): Remark `\label{r52}`,
  Lemma `\label{lbi5}`, Lemma `\label{pg5r}`, Lemma `\label{lcalc52}`, Theorem `\label{t52}`,
  and Theorem `\label{t52final}`.
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

section Helpers

private def ncMat2 {n : ℕ} (a b c d : NCPoly n) : Fin 2 → Fin 2 → NCPoly n :=
  ![![a, b], ![c, d]]

private theorem ncEval_ncMat2 {R : Type*} [Ring R] {n : ℕ} (ρ : Fin n → R)
    (a b c d : NCPoly n) :
    (Matrix.of fun i j ↦ ncEval ρ (ncMat2 a b c d i j)) =
      Matrix.of ![![ncEval ρ a, ncEval ρ b], ![ncEval ρ c, ncEval ρ d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ncMat2]

private theorem mem_S52_of_eq {R : Type*} {t : Fin 5 → R} {i j : Fin 5} (hij : i ≠ j)
    (heq : t i = t j) : t ∈ S52 R :=
  mem_S52_iff.mpr fun hinj ↦ hij (hinj heq)

private theorem diag00_pow {S : Type*} [Semiring S] (a : S) :
    ∀ k : ℕ, 1 ≤ k →
      (Matrix.of ![![a, 0], ![0, 0]]) ^ k = Matrix.of ![![a ^ k, 0], ![0, 0]]
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, diag00_pow a (k + 1) (by omega)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private theorem diag00_trace_pow {S : Type*} [Semiring S] (a : S) {k : ℕ} (hk : 1 ≤ k) :
    ((Matrix.of ![![a, 0], ![0, 0]]) ^ k).trace = a ^ k := by
  rw [diag00_pow a k hk, Matrix.trace]
  simp [Matrix.diag_apply]

end Helpers

section RemarkR52

private def r52Rhs : NCPoly 4 :=
  let v0 := ncVar (n := 4) 0; let v1 := ncVar (n := 4) 1
  let v2 := ncVar (n := 4) 2; let v3 := ncVar (n := 4) 3
  ncSum [ncPow v0 5, ncPow v3 5, ncCyclicSum5 v0 v1 v2 v1 v2, ncCyclicSum5 v3 v2 v1 v2 v1,
    ncCyclicSum5 v0 v0 v0 v1 v2, ncCyclicSum5 v0 v0 v1 v3 v2, ncCyclicSum5 v0 v1 v3 v3 v2,
    ncCyclicSum5 v1 v3 v3 v3 v2]

private theorem r52_poly_eq :
    ncSub (ncMatTracePow (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3)) 5) r52Rhs = [] := by
  rfl

/-- Corrected Remark `\label{r52}` trace formula for `(A ^ 5).trace` of a `2 × 2` matrix `A`
(replacing the paper's `C(x, x, x, z, y)` typo with `C(x, x, x, y, z)`). -/
theorem r52_trace_formula {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 5).trace =
      A 0 0 ^ 5 + A 1 1 ^ 5 +
        cyclicSum ![A 0 0, A 0 1, A 1 0, A 0 1, A 1 0] +
        cyclicSum ![A 1 1, A 1 0, A 0 1, A 1 0, A 0 1] +
        cyclicSum ![A 0 0, A 0 0, A 0 0, A 0 1, A 1 0] +
        cyclicSum ![A 0 0, A 0 0, A 0 1, A 1 1, A 1 0] +
        cyclicSum ![A 0 0, A 0 1, A 1 1, A 1 1, A 1 0] +
        cyclicSum ![A 0 1, A 1 1, A 1 1, A 1 1, A 1 0] := by
  let ρ : Fin 4 → R := ![A 0 0, A 0 1, A 1 0, A 1 1]
  have hρ : ρ 0 = A 0 0 ∧ ρ 1 = A 0 1 ∧ ρ 2 = A 1 0 ∧ ρ 3 = A 1 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hM : (Matrix.of fun i j ↦ ncEval ρ (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3) i j)) =
      A := by
    rw [ncEval_ncMat2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ncEval_ncVar, hρ]
  have h0 := ncEval_eq_zero_of_eq ρ r52_poly_eq
  simp only [ncEval_ncSub, ncEval_ncMatTracePow, hM, r52Rhs, ncEval_ncSum, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, ncEval_ncPow, ncEval_ncVar,
    ncEval_ncCyclicSum5, hρ] at h0
  rw [sub_eq_zero.mp h0]
  abel

/-- All six cyclic tuples appearing in `r52_trace_formula` belong to `S_{5, 2}`. -/
theorem r52_cycles_mem_S52 {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    ![A 0 0, A 0 1, A 1 0, A 0 1, A 1 0] ∈ S52 R ∧
      ![A 1 1, A 1 0, A 0 1, A 1 0, A 0 1] ∈ S52 R ∧
      ![A 0 0, A 0 0, A 0 0, A 0 1, A 1 0] ∈ S52 R ∧
      ![A 0 0, A 0 0, A 0 1, A 1 1, A 1 0] ∈ S52 R ∧
      ![A 0 0, A 0 1, A 1 1, A 1 1, A 1 0] ∈ S52 R ∧
      ![A 0 1, A 1 1, A 1 1, A 1 1, A 1 0] ∈ S52 R :=
  ⟨mem_S52_of_eq (i := 1) (j := 3) (by decide) rfl,
   mem_S52_of_eq (i := 1) (j := 3) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 2) (j := 3) (by decide) rfl,
   mem_S52_of_eq (i := 1) (j := 2) (by decide) rfl⟩

/-- Combined statement of Remark `\label{r52}`: trace formula for `A ^ 5`, membership of the six
trace cycles and four matrix-entry cycles (lines 227–228) in `S_{5, 2}`, and Type (A)/(B)
characterization of `S_{5, 2}`. -/
theorem rem_r52 {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    ((A ^ 5).trace =
      A 0 0 ^ 5 + A 1 1 ^ 5 +
        cyclicSum ![A 0 0, A 0 1, A 1 0, A 0 1, A 1 0] +
        cyclicSum ![A 1 1, A 1 0, A 0 1, A 1 0, A 0 1] +
        cyclicSum ![A 0 0, A 0 0, A 0 0, A 0 1, A 1 0] +
        cyclicSum ![A 0 0, A 0 0, A 0 1, A 1 1, A 1 0] +
        cyclicSum ![A 0 0, A 0 1, A 1 1, A 1 1, A 1 0] +
        cyclicSum ![A 0 1, A 1 1, A 1 1, A 1 1, A 1 0]) ∧
      (![A 0 0, A 0 1, A 1 0, A 0 1, A 1 0] ∈ S52 R ∧
        ![A 1 1, A 1 0, A 0 1, A 1 0, A 0 1] ∈ S52 R ∧
        ![A 0 0, A 0 0, A 0 0, A 0 1, A 1 0] ∈ S52 R ∧
        ![A 0 0, A 0 0, A 0 1, A 1 1, A 1 0] ∈ S52 R ∧
        ![A 0 0, A 0 1, A 1 1, A 1 1, A 1 0] ∈ S52 R ∧
        ![A 0 1, A 1 1, A 1 1, A 1 1, A 1 0] ∈ S52 R) ∧
      (![A 0 1, A 1 0, A 0 1, A 1 1, A 1 0] ∈ S52 R ∧
        ![A 1 0, A 0 1, A 1 0, A 0 0, A 0 1] ∈ S52 R ∧
        ![A 0 1, A 1 0, A 0 1, A 1 0, A 0 0] ∈ S52 R ∧
        ![A 1 0, A 0 1, A 1 0, A 0 1, A 1 1] ∈ S52 R) ∧
      (∀ t : Fin 5 → R, t ∈ S52 R ↔ IsFiveCycleTypeA t ∨ IsFiveCycleTypeB t) :=
  ⟨r52_trace_formula A, r52_cycles_mem_S52 A,
   ⟨mem_S52_of_eq (i := 0) (j := 2) (by decide) rfl,
    mem_S52_of_eq (i := 0) (j := 2) (by decide) rfl,
    mem_S52_of_eq (i := 0) (j := 2) (by decide) rfl,
    mem_S52_of_eq (i := 0) (j := 2) (by decide) rfl⟩,
   fun _ ↦ mem_S52_iff_typeA_or_typeB⟩

end RemarkR52

section BinomialFifthPower

private def lbi5Rhs : NCPoly 2 :=
  let a := ncVar (n := 2) 0; let b := ncVar (n := 2) 1
  ncSum [ncPow a 5, ncCyclicSum5 a a a a b, ncCyclicSum5 a a a b b, ncCyclicSum5 a a b a b,
    ncCyclicSum5 a a b b b, ncCyclicSum5 a b a b b, ncCyclicSum5 a b b b b, ncPow b 5]

private theorem lbi5_poly_eq :
    ncSub (ncPow (ncAdd (ncVar 0) (ncVar 1)) 5) lbi5Rhs = [] := by
  rfl

/-- Non-commutative expansion of `(a + b) ^ 5` as `a ^ 5 + b ^ 5` plus six cyclic sums
(line 250 of Lemma `\label{lbi5}`). -/
theorem lbi5_add {R : Type*} [Ring R] (a b : R) :
    (a + b) ^ 5 =
      a ^ 5 + cyclicSum ![a, a, a, a, b] + cyclicSum ![a, a, a, b, b] +
        cyclicSum ![a, a, b, a, b] + cyclicSum ![a, a, b, b, b] +
        cyclicSum ![a, b, a, b, b] + cyclicSum ![a, b, b, b, b] + b ^ 5 := by
  let ρ : Fin 2 → R := ![a, b]
  have h0 := ncEval_eq_zero_of_eq ρ lbi5_poly_eq
  simp only [ncEval_ncSub, ncEval_ncPow, ncEval_ncAdd, ncEval_ncVar, lbi5Rhs, ncEval_ncSum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ncEval_ncCyclicSum5, ρ,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rw [sub_eq_zero.mp h0]
  abel

/-- Rearranged fifth-power binomial identity `a ^ 5 + b ^ 5 = (a + b) ^ 5 + ∑ C(..., -b)`
(line 252 of Lemma `\label{lbi5}`). -/
theorem lbi5_add_eq {R : Type*} [Ring R] (a b : R) :
    a ^ 5 + b ^ 5 =
      (a + b) ^ 5 + cyclicSum ![a, a, a, a, -b] + cyclicSum ![a, a, a, b, -b] +
        cyclicSum ![a, a, b, a, -b] + cyclicSum ![a, a, b, b, -b] +
        cyclicSum ![a, b, a, b, -b] + cyclicSum ![a, b, b, b, -b] := by
  have hneg : ∀ x₁ x₂ x₃ x₄ : R,
      cyclicSum ![x₁, x₂, x₃, x₄, -b] = -cyclicSum ![x₁, x₂, x₃, x₄, b] := by
    intro x₁ x₂ x₃ x₄
    rw [show ![x₁, x₂, x₃, x₄, -b] = Function.update ![x₁, x₂, x₃, x₄, b] 4 (-b) from by
        ext i; fin_cases i <;> rfl, cyclicSum_update_neg,
      show Function.update ![x₁, x₂, x₃, x₄, b] 4 b = ![x₁, x₂, x₃, x₄, b] from by
        ext i; fin_cases i <;> rfl]
  rw [hneg a a a a, hneg a a a b, hneg a a b a, hneg a a b b, hneg a b a b, hneg a b b b,
    lbi5_add a b]
  abel

/-- All six negated-tail five-cycles in `lbi5_add_eq` belong to `S_{5, 2}`. -/
theorem lbi5_cycles_mem_S52 {R : Type*} [Neg R] (a b : R) :
    ![a, a, a, a, -b] ∈ S52 R ∧
      ![a, a, a, b, -b] ∈ S52 R ∧
      ![a, a, b, a, -b] ∈ S52 R ∧
      ![a, a, b, b, -b] ∈ S52 R ∧
      ![a, b, a, b, -b] ∈ S52 R ∧
      ![a, b, b, b, -b] ∈ S52 R :=
  ⟨mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 1) (by decide) rfl,
   mem_S52_of_eq (i := 0) (j := 2) (by decide) rfl,
   mem_S52_of_eq (i := 1) (j := 2) (by decide) rfl⟩

/-- Lemma `\label{lbi5}`: any nonempty finite sum of fifth powers in `R` equals a single fifth
power plus a finite sum of cyclic sums from `S_{5, 2}`. -/
theorem lem_lbi5 {R : Type*} [Ring R] {l : ℕ} (hl : 1 ≤ l) (c : Fin l → R) :
    ∃ S : Finset (Fin 5 → R),
      (∀ t ∈ S, t ∈ S52 R) ∧ (∑ j, c j ^ 5) = (∑ j, c j) ^ 5 + ∑ t ∈ S, cyclicSum t :=
  finset_sum_pow_five_eq_single_pow_mem_S52 hl c

end BinomialFifthPower

section GargeLemma25

private def companion2 {S : Type*} [Ring S] (t d : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of ![![t, -d], ![1, 0]]

private theorem companion2_sq {S : Type*} [CommRing S] (t d : S) :
    companion2 t d * companion2 t d = Matrix.of ![![t ^ 2 - d, -(t * d)], ![t, -d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem companion2_trace_pow_five {S : Type*} [CommRing S] (t d : S) :
    (companion2 t d ^ 5).trace = t ^ 5 - 5 * t ^ 3 * d + 5 * t * d ^ 2 := by
  have h5 : companion2 t d ^ 5 =
      (companion2 t d * companion2 t d) * (companion2 t d * companion2 t d) * companion2 t d := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_add, pow_add, pow_one, pow_two]
  rw [h5, companion2_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, companion2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Lemma `\label{pg5r}` (`[G, Lemma 2.5]`): for any unital ring `R` and `r : R`, `5 • r` is a
sum of traces of fifth powers of `2 × 2` matrices over `R`. -/
theorem lem_pg5r {R : Type*} [Ring R] (r : R) :
    5 • r ∈ tracePowerSubmonoid R 2 5 := by
  let X : Polynomial ℤ := Polynomial.X
  let Q5 : Polynomial ℤ :=
    X ^ 9 - X ^ 7 + 24 * X ^ 5 - 40 * X ^ 4 + 28 * X ^ 3 - 9 * X ^ 2 + X
  let A₁ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := companion2 (X ^ 2 + X) (X ^ 2)
  let A₂ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := companion2 (-X ^ 2 + X + 1) (X + 1)
  let A₃ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := Matrix.of ![![3 * X - 1, 0], ![0, 0]]
  let A₄ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := -(companion2 1 (-Q5))
  let A₅ : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := companion2 1 Q5
  have hid :
      (A₁ ^ 5).trace + (A₂ ^ 5).trace + (A₃ ^ 5).trace + (A₄ ^ 5).trace + (A₅ ^ 5).trace =
        5 * X := by
    have hA₄ : (A₄ ^ 5).trace = -(companion2 1 (-Q5) ^ 5).trace := by
      simp only [A₄, (by decide : Odd 5).neg_pow, Matrix.trace_neg]
    rw [hA₄, companion2_trace_pow_five, companion2_trace_pow_five,
      diag00_trace_pow (3 * X - 1) (by decide : 1 ≤ 5), companion2_trace_pow_five,
      companion2_trace_pow_five]
    dsimp only [Q5]
    ring
  let φ : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) r fun a ↦ (Int.commute_cast r a).symm
  have hφ_lhs : φ (5 * X) = 5 • r := by
    rw [map_mul, map_ofNat, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]
    simp [nsmul_eq_mul]
  have hmap_tr : ∀ M : Matrix (Fin 2) (Fin 2) (Polynomial ℤ),
      φ ((M ^ 5).trace) = ((M.map φ) ^ 5).trace := fun M ↦ by
    rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  have hsum :
      5 • r = ((A₁.map φ) ^ 5).trace + ((A₂.map φ) ^ 5).trace + ((A₃.map φ) ^ 5).trace +
        ((A₄.map φ) ^ 5).trace + ((A₅.map φ) ^ 5).trace := by
    rw [← hφ_lhs, ← hid, map_add, map_add, map_add, map_add,
      hmap_tr A₁, hmap_tr A₂, hmap_tr A₃, hmap_tr A₄, hmap_tr A₅]
  rw [hsum]
  let T := tracePowerSubmonoid R 2 5
  refine T.add_mem (T.add_mem (T.add_mem (T.add_mem ?_ ?_) ?_) ?_) ?_ <;>
    exact trace_pow_mem_tracePowerSubmonoid 2 5 _

end GargeLemma25

section LemmaLcalc52

/-- Every fifth power `a ^ 5` lies in `T_{5, 2}`. -/
theorem pow_five_mem_tracePowerSubmonoid_two {R : Type*} [Ring R] (a : R) :
    a ^ 5 ∈ tracePowerSubmonoid R 2 5 := by
  rw [← diag00_trace_pow a (by decide : 1 ≤ 5)]
  exact trace_pow_mem_tracePowerSubmonoid 2 5 _

private def lcalc52SubCRhs : NCPoly 4 :=
  let v0 := ncVar (n := 4) 0; let v1 := ncVar (n := 4) 1
  let v2 := ncVar (n := 4) 2; let v3 := ncVar (n := 4) 3
  ncSum [ncPow v3 5, ncCyclicSum5 v3 v3 v3 v2 v1, ncCyclicSum5 v3 v2 v0 v0 v1,
    ncCyclicSum5 v3 v3 v2 v0 v1, ncCyclicSum5 v3 v2 v1 v2 v1]

private def lcalc52AddDRhs : NCPoly 4 :=
  let v0 := ncVar (n := 4) 0; let v1 := ncVar (n := 4) 1
  let v2 := ncVar (n := 4) 2; let v3 := ncVar (n := 4) 3
  ncSmul 2 (ncSum [ncPow v3 5, ncCyclicSum5 v3 v3 v3 v2 v1, ncCyclicSum5 v3 v2 v0 v0 v1,
    ncCyclicSum5 v3 v2 v1 v2 v1])

private def lcalc52PTRhs : NCPoly 3 :=
  let v0 := ncVar (n := 3) 0; let v1 := ncVar (n := 3) 1; let v2 := ncVar (n := 3) 2
  ncAdd (ncSmul 2 (ncPow v0 5)) (ncSmul 2 (ncCyclicSum5 v0 v1 v2 v1 v2))

private theorem lcalc52_subC_poly_eq :
    ncSub (ncSub (ncMatTracePow (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3)) 5)
      (ncMatTracePow (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) ncZero) 5)) lcalc52SubCRhs = [] := by
  rfl

private theorem lcalc52_addD_poly_eq :
    ncSub (ncAdd (ncMatTracePow (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) (ncVar 3)) 5)
      (ncMatTracePow (ncMat2 (ncNeg (ncVar 0)) (ncVar 1) (ncVar 2) (ncVar 3)) 5))
      lcalc52AddDRhs = [] := by
  rfl

private theorem lcalc52_PT_poly_eq :
    ncSub (ncAdd (ncMatTracePow (ncMat2 (ncVar 0) (ncVar 1) (ncVar 2) ncZero) 5)
      (ncMatTracePow (ncMat2 (ncVar 0) (ncNeg (ncVar 1)) (ncVar 2) ncZero) 5))
      lcalc52PTRhs = [] := by
  rfl

/-- Line 280 identity of Lemma `\label{lcalc52}`: `tr(A ^ 5) - tr(C ^ 5)`. -/
theorem lcalc52_sub_C {R : Type*} [Ring R] (w x y z : R) :
    ((Matrix.of ![![x, y], ![z, w]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace -
        ((Matrix.of ![![x, y], ![z, 0]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace =
      w ^ 5 + cyclicSum ![w, w, w, z, y] + cyclicSum ![w, z, x, x, y] +
        cyclicSum ![w, w, z, x, y] + cyclicSum ![w, z, y, z, y] := by
  let ρ : Fin 4 → R := ![x, y, z, w]
  have hρ : ρ 0 = x ∧ ρ 1 = y ∧ ρ 2 = z ∧ ρ 3 = w := ⟨rfl, rfl, rfl, rfl⟩
  have h0 := ncEval_eq_zero_of_eq ρ lcalc52_subC_poly_eq
  simp only [ncEval_ncSub, ncEval_ncMatTracePow, ncEval_ncMat2, ncEval_ncVar, ncEval_ncZero,
    lcalc52SubCRhs, ncEval_ncSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ncEval_ncPow, ncEval_ncCyclicSum5, hρ] at h0
  rw [sub_eq_zero.mp h0]
  abel

/-- Line 285 identity of Lemma `\label{lcalc52}`: `tr(A ^ 5) + tr(D ^ 5)`. -/
theorem lcalc52_add_D {R : Type*} [Ring R] (w x y z : R) :
    ((Matrix.of ![![x, y], ![z, w]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace +
        ((Matrix.of ![![-x, y], ![z, w]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace =
      2 • (w ^ 5 + cyclicSum ![w, w, w, z, y] + cyclicSum ![w, z, x, x, y] +
        cyclicSum ![w, z, y, z, y]) := by
  let ρ : Fin 4 → R := ![x, y, z, w]
  have hρ : ρ 0 = x ∧ ρ 1 = y ∧ ρ 2 = z ∧ ρ 3 = w := ⟨rfl, rfl, rfl, rfl⟩
  have h0 := ncEval_eq_zero_of_eq ρ lcalc52_addD_poly_eq
  simp only [ncEval_ncSub, ncEval_ncAdd, ncEval_ncMatTracePow, ncEval_ncMat2, ncEval_ncVar,
    ncEval_ncNeg, lcalc52AddDRhs, ncEval_ncSmul, ncEval_ncSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, ncEval_ncPow, ncEval_ncCyclicSum5, hρ] at h0
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at h0
  rw [sub_eq_zero.mp h0]
  simp only [add_assoc]

/-- Lines 288–289 identity of Lemma `\label{lcalc52}` isolating `2 • C(w, w, z, x, y)` as a
sum of four fifth-power traces in `M_2(R)`. -/
theorem lcalc52_typeA_diff {R : Type*} [Ring R] (w x y z : R) :
    ((Matrix.of ![![x, y], ![z, w]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace +
        ((-(Matrix.of ![![-x, y], ![z, w]] : Matrix (Fin 2) (Fin 2) R)) ^ 5).trace +
        ((-(Matrix.of ![![x, y], ![z, 0]] : Matrix (Fin 2) (Fin 2) R)) ^ 5).trace +
        ((-(Matrix.of ![![x, y], ![z, 0]] : Matrix (Fin 2) (Fin 2) R)) ^ 5).trace =
      2 • cyclicSum ![w, w, z, x, y] := by
  simp only [(by decide : Odd 5).neg_pow, Matrix.trace_neg]
  have hsub := lcalc52_sub_C w x y z
  have hadd := lcalc52_add_D w x y z
  have hcomb : ∀ a c d : R, a + -d + -c + -c = 2 • (a - c) - (a + d) := fun a c d ↦ by
    rw [two_nsmul]; abel
  rw [hcomb, hsub, hadd]
  simp only [two_nsmul]
  abel

/-- Line 291 identity of Lemma `\label{lcalc52}`: `tr(P ^ 5) + tr(T ^ 5)`. -/
theorem lcalc52_PT {R : Type*} [Ring R] (w y z : R) :
    ((Matrix.of ![![w, z], ![y, 0]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace +
        ((Matrix.of ![![w, -z], ![y, 0]] : Matrix (Fin 2) (Fin 2) R) ^ 5).trace =
      2 • (w ^ 5) + 2 • cyclicSum ![w, z, y, z, y] := by
  let ρ : Fin 3 → R := ![w, z, y]
  have h0 := ncEval_eq_zero_of_eq ρ lcalc52_PT_poly_eq
  simp only [ncEval_ncSub, ncEval_ncAdd, ncEval_ncMatTracePow, ncEval_ncMat2, ncEval_ncVar,
    ncEval_ncNeg, ncEval_ncZero, lcalc52PTRhs, ncEval_ncSmul, ncEval_ncPow, ncEval_ncCyclicSum5,
    ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  simp only [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at h0
  exact sub_eq_zero.mp h0

/-- Type (A) five-cycle membership in `T_{5, 2}` (Lemma `\label{lcalc52}`). -/
theorem lem_lcalc52_typeA {R : Type*} [Ring R] (w x y z : R) :
    cyclicSum ![w, w, z, x, y] ∈ tracePowerSubmonoid R 2 5 := by
  have h2 : 2 • cyclicSum ![w, w, z, x, y] ∈ tracePowerSubmonoid R 2 5 := by
    rw [← lcalc52_typeA_diff w x y z]
    let T := tracePowerSubmonoid R 2 5
    refine T.add_mem (T.add_mem (T.add_mem ?_ ?_) ?_) ?_ <;>
      exact trace_pow_mem_tracePowerSubmonoid 2 5 _
  exact cor_coprimecor_nat (by decide : Nat.Prime 5) (Or.inl (by decide : Odd 5))
    (by decide : Nat.Coprime 2 5) h2 (lem_pg5r _)

/-- Three-variable Type (B) five-cycle membership in `T_{5, 2}` (Lemma `\label{lcalc52}`). -/
theorem lem_lcalc52_typeB {R : Type*} [Ring R] (x y z : R) :
    cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 := by
  have hsum : 2 • (x ^ 5) + 2 • cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 := by
    rw [← lcalc52_PT x z y]
    exact (tracePowerSubmonoid R 2 5).add_mem
      (trace_pow_mem_tracePowerSubmonoid 2 5 _) (trace_pow_mem_tracePowerSubmonoid 2 5 _)
  have hneg : -(2 • (x ^ 5)) ∈ tracePowerSubmonoid R 2 5 :=
    neg_mem_tracePowerSubmonoid (Or.inl (by decide : Odd 5))
      ((tracePowerSubmonoid R 2 5).nsmul_mem (pow_five_mem_tracePowerSubmonoid_two x) 2)
  have h2 : 2 • cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 := by
    rw [← add_neg_cancel_right (2 • cyclicSum ![x, y, z, y, z]) (2 • (x ^ 5)),
      add_comm (2 • cyclicSum ![x, y, z, y, z]) (2 • (x ^ 5))]
    exact (tracePowerSubmonoid R 2 5).add_mem hsum hneg
  exact cor_coprimecor_nat (by decide : Nat.Prime 5) (Or.inl (by decide : Odd 5))
    (by decide : Nat.Coprime 2 5) h2 (lem_pg5r _)

/-- Lemma `\label{lcalc52}`: both generating five-cycles `C(x, y, z, y, z)` and
`C(w, w, z, x, y)` belong to `tracePowerSubmonoid R 2 5`. -/
theorem lem_lcalc52 {R : Type*} [Ring R] (w x y z : R) :
    cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 ∧
      cyclicSum ![w, w, z, x, y] ∈ tracePowerSubmonoid R 2 5 :=
  ⟨lem_lcalc52_typeB x y z, lem_lcalc52_typeA w x y z⟩

end LemmaLcalc52

section UnitalFullCycles

/-- In any unital ring `R`, every commutator `x * y - y * x` belongs to `T_{5, 2}` via
`C(1, 1, x, 1, y) - C(1, 1, y, 1, x) = x * y - y * x`. -/
theorem commutator_mem_tracePowerSubmonoid_two_five {R : Type*} [Ring R] (x y : R) :
    x * y - y * x ∈ tracePowerSubmonoid R 2 5 := by
  have hid : cyclicSum ![1, 1, x, 1, y] - cyclicSum ![1, 1, y, 1, x] = x * y - y * x := by
    simp only [cyclicSum_five]
    noncomm_ring
  have hneg : -cyclicSum ![1, 1, y, 1, x] ∈ tracePowerSubmonoid R 2 5 :=
    neg_mem_tracePowerSubmonoid (Or.inl (by decide : Odd 5)) (lem_lcalc52_typeA 1 1 x y)
  rw [← hid, sub_eq_add_neg]
  exact (tracePowerSubmonoid R 2 5).add_mem (lem_lcalc52_typeA 1 1 y x) hneg

/-- In any unital ring `R`, EVERY five-cycle `cyclicSum t` (`t : Fin 5 → R`) belongs to
`T_{5, 2}` (combining `prop_p1`, `commutator_mem_tracePowerSubmonoid_two_five`, and
`lem_pg5r`). -/
theorem cyclicSum_five_mem_tracePowerSubmonoid_two {R : Type*} [Ring R] (t : Fin 5 → R) :
    cyclicSum t ∈ tracePowerSubmonoid R 2 5 := by
  rcases prop_p1 t with ⟨c, hc, r, htr⟩
  rcases mem_commutatorSubgroup_iff_exists_sum.mp hc with ⟨q, a, b, _, rfl⟩
  have hcomm : (∑ j : Fin q, (a j * b j - b j * a j)) ∈ tracePowerSubmonoid R 2 5 :=
    (tracePowerSubmonoid R 2 5).sum_mem fun j _ ↦
      commutator_mem_tracePowerSubmonoid_two_five (a j) (b j)
  rw [htr]
  exact (tracePowerSubmonoid R 2 5).add_mem hcomm (lem_pg5r r)

/-- Every five-cycle in `S_{5, 2}` belongs to `T_{5, 2}` (via `lem_lcalc52_typeA` on Type (A)
cycles and `cyclicSum_five_mem_tracePowerSubmonoid_two` on Type (B) cycles). -/
theorem s52_cyclicSum_mem_tracePowerSubmonoid_two {R : Type*} [Ring R] {t : Fin 5 → R}
    (ht : t ∈ S52 R) : cyclicSum t ∈ tracePowerSubmonoid R 2 5 := by
  rcases mem_S52_iff_typeA_or_typeB.mp ht with hA | _
  · rcases isFiveCycleTypeA_iff_adj.mp hA with ⟨a, b, c, d, hsh⟩
    rw [hsh.symm.cyclicSum_eq]
    exact lem_lcalc52_typeA a c d b
  · exact cyclicSum_five_mem_tracePowerSubmonoid_two t

end UnitalFullCycles

section TheoremsT52

/-- Part (i) of Theorem `\label{t52}`: `C(w, w, w, x, y)`, `C(x, y, z, y, z)`, `C(x, x, y, w, z)`,
`5 • a`, and `a ^ 5` all belong to `tracePowerSubmonoid R 2 5`. -/
theorem thm_t52_i {R : Type*} [Ring R] (w x y z a : R) :
    cyclicSum ![w, w, w, x, y] ∈ tracePowerSubmonoid R 2 5 ∧
      cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 ∧
      cyclicSum ![x, x, y, w, z] ∈ tracePowerSubmonoid R 2 5 ∧
      5 • a ∈ tracePowerSubmonoid R 2 5 ∧
      a ^ 5 ∈ tracePowerSubmonoid R 2 5 :=
  ⟨lem_lcalc52_typeA w x y w, lem_lcalc52_typeB x y z, lem_lcalc52_typeA x w z y,
   lem_pg5r a, pow_five_mem_tracePowerSubmonoid_two a⟩

/-- Part (ii) of Theorem `\label{t52}`: `T_{5, 2}` is the set of sums of a finite family of
`S_{5, 2}` cyclic sums and at least one fifth power. -/
theorem thm_t52_ii {R : Type*} [Ring R] {r : R} :
    r ∈ tracePowerSubmonoid R 2 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (l : ℕ) (c : Fin l → R),
        (∀ t ∈ S, t ∈ S52 R) ∧ 1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 5 := by
  constructor
  · intro hr
    rcases (mem_tracePowerSubmonoid_iff_exists_sum (by decide : 5 ≠ 0)).mp hr with
      ⟨m, M, hm, rfl⟩
    let cycM : Fin m → Fin 6 → Fin 5 → R := fun k ↦
      ![ ![M k 0 0, M k 0 1, M k 1 0, M k 0 1, M k 1 0]
       , ![M k 1 1, M k 1 0, M k 0 1, M k 1 0, M k 0 1]
       , ![M k 0 0, M k 0 0, M k 0 0, M k 0 1, M k 1 0]
       , ![M k 0 0, M k 0 0, M k 0 1, M k 1 1, M k 1 0]
       , ![M k 0 0, M k 0 1, M k 1 1, M k 1 1, M k 1 0]
       , ![M k 0 1, M k 1 1, M k 1 1, M k 1 1, M k 1 0] ]
    let f : Fin (m * 6) → Fin 5 → R := fun p ↦ cycM (finProdFinEquiv.symm p).1
      (finProdFinEquiv.symm p).2
    have hf_s52 : ∀ p, f p ∈ S52 R := fun p ↦ by
      rcases r52_cycles_mem_S52 (M (finProdFinEquiv.symm p).1) with ⟨h0, h1, h2, h3, h4, h5⟩
      dsimp only [f]; generalize (finProdFinEquiv.symm p).2 = j; fin_cases j <;> assumption
    rcases cyclicSum_s52_sum_eq_finset_sum f hf_s52 with ⟨S, hS_mem, hS⟩
    let c : Fin (m * 2) → R := fun p ↦
      let q := finProdFinEquiv.symm p; M q.1 q.2 q.2
    have hc_sum : (∑ k : Fin m, (M k 0 0 ^ 5 + M k 1 1 ^ 5)) = ∑ j : Fin (m * 2), c j ^ 5 := by
      calc
        ∑ k : Fin m, (M k 0 0 ^ 5 + M k 1 1 ^ 5)
          = ∑ k : Fin m, ∑ i : Fin 2, M k i i ^ 5 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Fin.sum_univ_two]
        _ = ∑ q : Fin m × Fin 2, M q.1 q.2 q.2 ^ 5 := (Fintype.sum_prod_type' _).symm
        _ = ∑ j : Fin (m * 2), c j ^ 5 :=
            Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
              dsimp [c]; rw [finProdFinEquiv.symm_apply_apply]
    have hcyc_sum :
        (∑ k : Fin m, ∑ i : Fin 6, cyclicSum (cycM k i)) = ∑ t ∈ S, cyclicSum t := by
      rw [← hS, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
        dsimp [f]; rw [finProdFinEquiv.symm_apply_apply]
    refine ⟨S, m * 2, c, hS_mem, by omega, ?_⟩
    calc
      ∑ k : Fin m, ((M k) ^ 5).trace
        = ∑ k : Fin m, ((M k 0 0 ^ 5 + M k 1 1 ^ 5) + ∑ i : Fin 6, cyclicSum (cycM k i)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [r52_trace_formula (M k), Fin.sum_univ_six]
          dsimp only [cycM]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          abel
      _ = (∑ t ∈ S, cyclicSum t) + ∑ j : Fin (m * 2), c j ^ 5 := by
          rw [Finset.sum_add_distrib, hc_sum, hcyc_sum, add_comm]
  · rintro ⟨S, l, c, hS, _, rfl⟩
    exact (tracePowerSubmonoid R 2 5).add_mem
      ((tracePowerSubmonoid R 2 5).sum_mem fun t ht ↦
        s52_cyclicSum_mem_tracePowerSubmonoid_two (hS t ht))
      ((tracePowerSubmonoid R 2 5).sum_mem fun j _ ↦ pow_five_mem_tracePowerSubmonoid_two (c j))

/-- Part (iii) of Theorem `\label{t52}`: `T_{5, 2}` is the set of sums of a finite family of
`S_{5, 2}` cyclic sums and a single fifth power. -/
theorem thm_t52_iii {R : Type*} [Ring R] {r : R} :
    r ∈ tracePowerSubmonoid R 2 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R),
        (∀ t ∈ S, t ∈ S52 R) ∧ r = (∑ t ∈ S, cyclicSum t) + c ^ 5 := by
  classical
  constructor
  · intro hr
    rcases (thm_t52_ii).mp hr with ⟨S₁, l, c, hS₁_mem, hl, rfl⟩
    rcases lem_lbi5 hl c with ⟨S₂, hS₂_mem, hS₂⟩
    let e₁ := S₁.equivFin; let e₂ := S₂.equivFin
    let f : Fin (S₁.card + S₂.card) → Fin 5 → R :=
      Fin.append (fun i ↦ (e₁.symm i).1) (fun j ↦ (e₂.symm j).1)
    have hf_s52 : ∀ k, f k ∈ S52 R := Fin.addCases
      (fun i ↦ by simpa [f, Fin.append_left] using hS₁_mem _ (e₁.symm i).2)
      (fun j ↦ by simpa [f, Fin.append_right] using hS₂_mem _ (e₂.symm j).2)
    rcases cyclicSum_s52_sum_eq_finset_sum f hf_s52 with ⟨S, hS_mem, hS⟩
    have hsum_combine :
        (∑ t ∈ S₁, cyclicSum t) + (∑ t ∈ S₂, cyclicSum t) = ∑ t ∈ S, cyclicSum t := by
      rw [← hS, Fin.sum_univ_add]
      congr 1
      · rw [← Finset.sum_coe_sort S₁]
        exact Fintype.sum_equiv e₁ _ _ fun x ↦ by simp [f, Fin.append_left]
      · rw [← Finset.sum_coe_sort S₂]
        exact Fintype.sum_equiv e₂ _ _ fun x ↦ by simp [f, Fin.append_right]
    refine ⟨S, ∑ j, c j, hS_mem, ?_⟩
    rw [hS₂, add_comm ((∑ j, c j) ^ 5), ← add_assoc, hsum_combine]
  · rintro ⟨S, c, hS, rfl⟩
    exact (thm_t52_ii).mpr ⟨S, 1, fun _ ↦ c, hS, le_rfl, by simp⟩

/-- Combined statement of Theorem `\label{t52}` parts (i)–(iii) for `n = 2, p = 5`. -/
theorem thm_t52 {R : Type*} [Ring R] :
    (∀ w x y z a : R,
      cyclicSum ![w, w, w, x, y] ∈ tracePowerSubmonoid R 2 5 ∧
        cyclicSum ![x, y, z, y, z] ∈ tracePowerSubmonoid R 2 5 ∧
        cyclicSum ![x, x, y, w, z] ∈ tracePowerSubmonoid R 2 5 ∧
        5 • a ∈ tracePowerSubmonoid R 2 5 ∧
        a ^ 5 ∈ tracePowerSubmonoid R 2 5) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R 2 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (l : ℕ) (c : Fin l → R),
        (∀ t ∈ S, t ∈ S52 R) ∧ 1 ≤ l ∧ r = (∑ t ∈ S, cyclicSum t) + ∑ j, c j ^ 5) ∧
    (∀ r : R, r ∈ tracePowerSubmonoid R 2 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R),
        (∀ t ∈ S, t ∈ S52 R) ∧ r = (∑ t ∈ S, cyclicSum t) + c ^ 5) :=
  ⟨thm_t52_i, fun _ ↦ thm_t52_ii, fun _ ↦ thm_t52_iii⟩

/-- Theorem `\label{t52final}`: a matrix `A : M_2(R)` is a sum of fifth powers iff `A.trace` is a
sum of cyclic sums from `S_{5, 2}` and a fifth power. -/
theorem thm_t52final {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    IsSumOfPowers 5 A ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R),
        (∀ t ∈ S, t ∈ S52 R) ∧ A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 5 :=
  (thm_t2 (le_refl 2) (by decide : 2 ≤ 5) A).trans thm_t52_iii

/-- Unital-ring corollary of `thm_t52`: `T_{5, 2}` equals the set of sums of ANY finite family of
five-cycles plus a single fifth power (no `S_{5, 2}` restriction needed). -/
theorem thm_t52_all_cycles {R : Type*} [Ring R] {r : R} :
    r ∈ tracePowerSubmonoid R 2 5 ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), r = (∑ t ∈ S, cyclicSum t) + c ^ 5 := by
  constructor
  · intro hr
    rcases (thm_t52_iii).mp hr with ⟨S, c, _, hr'⟩
    exact ⟨S, c, hr'⟩
  · rintro ⟨S, c, rfl⟩
    refine (tracePowerSubmonoid R 2 5).add_mem ?_ (pow_five_mem_tracePowerSubmonoid_two c)
    exact (tracePowerSubmonoid R 2 5).sum_mem fun t _ ↦
      cyclicSum_five_mem_tracePowerSubmonoid_two t

/-- Unital-ring corollary of `thm_t52final`: `A : M_2(R)` is a sum of fifth powers iff `A.trace`
is a sum of arbitrary five-cycles and a single fifth power. -/
theorem thm_t52final_all {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    IsSumOfPowers 5 A ↔
      ∃ (S : Finset (Fin 5 → R)) (c : R), A.trace = (∑ t ∈ S, cyclicSum t) + c ^ 5 :=
  (thm_t2 (le_refl 2) (by decide : 2 ≤ 5) A).trans thm_t52_all_cycles

end TheoremsT52

end

end Papers.arxiv_2609_14064
