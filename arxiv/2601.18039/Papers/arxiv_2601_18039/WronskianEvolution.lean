module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.RingTheory.Derivation.Wronskian
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2601_18039.BerensteinZelevinsky
public import Papers.arxiv_2601_18039.LongProducts
public import Papers.arxiv_2601_18039.Quaternity

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Wronskian Evolutions, Sylvester--Jacobi Identities, and Long-Product Coordinates

This module formalizes Sections 3 and 13 of the paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Section 3.1 (`L617–649`)**: Wronskians of standard normalized monomials `x^j / j!` (`= 1`) and
   skipped-degree monomials (`= x`).
2. **Section 3.2--3.3 (`L651–677`)**: Wronskian sequences `wronskianSeq u`, constant-term product
   formula `f_i(0) = ∏_{j ≤ i} c_j`, Sylvester/Desnanot--Jacobi Wronskian identity
   `Wr(f_i, f̂_i) = f_{i-1} f_{i+1}`, and repaired transition action `Wr(A_i(a) u)` (where
   `Wr(A_i(a) u)_{i+1} = f_{i+1}`, correcting `a f_{i+1}` since `det A_i(a) = 1`).
3. **Section 3.4--3.6 (`L679–741`)**: Formal power series existence and uniqueness of the solution
   `f̂_i ∈ K⟦X⟧` to `Wr(f_i, f̂_i) = f_{i-1} f_{i+1}` on `W_{r+1}`, agreement `Wr(A_i(a) u) =
   A_i(a) Wr(u)` on `Wr(U)`, and explicit `A_2(a)` / `A_1(b) A_2(a)` examples.
4. **Section 13 (`L3402–3452`)**: General Wronskian coordinates along long products `A(a)_{≤ k}`
   using the repaired left permutation `w_0(n) w_k⁻¹`, showing `w_k(0) ∈ Kˣ`.

## Main declarations

* `Papers.arxiv_2601_18039.wronskian_stdMonomial_prefix`,
  `wronskian_stdMonomial_skip_prefix`.
* `Papers.arxiv_2601_18039.wronskianSeq`, `wronskianSeq_eval_zero`, `wronskianHatSeq`,
  `wronskian_pair_wronskianSeq_hat`, `bzOpVec_wronskianSeq`.
* `Papers.arxiv_2601_18039.wronskianSpace`, `existsUnique_powerSeries_wronskian_ode`,
  `wronskianSeriesHat`, `bzWronskianSeriesOp`, `wronskianSeq_bzOpVec_eq_bzWronskianSeriesOp`.
* `Papers.arxiv_2601_18039.wronskianCoord`, `wronskianCoord_eval_zero_ne_zero`.

## Source correspondence

* Section 3 (`bz-wronskians6.tex:614-741`): `wronskianSeq`, `wronskianHatSeq`,
  `wronskian_pair_wronskianSeq_hat`, `bzOpVec_wronskianSeq`,
  `existsUnique_powerSeries_wronskian_ode`, `wronskianSeq_bzOpVec_eq_bzWronskianSeriesOp`, and §3.6
  examples.
* Section 13 (`bz-wronskians6.tex:3402-3452`): `longProductReversedVec_mem_normalizedCollectionSet`,
  `wronskianCoord`, `wronskianCoord_eval_zero_ne_zero`.

## Formalization Notes

* Section 3.3, 3.4, and 3.6 (`L676`, `L704`, `L730`, `L739`) write `a f_{i+1}` (and `a`,
  `b(a⁻¹ + x)` in examples); because `det A(a) = a⁻¹ * a = 1`, the `(i+1)`-st Wronskian entry is
  invariant (`f_{i+1}`), not multiplied by `a` (`bzOpVec_wronskianSeq`). `L726` duplicates an `x`
  coordinate in `A_2(a) u`.
* Section 3.4 (`L690–697`) states existence/uniqueness of `f̂_i` after defining `W_{r+1}` in
  `K[X]`, which holds in formal power series `K⟦X⟧` (`existsUnique_powerSeries_wronskian_ode`)
  and in `K[X]` on `Wr(U)`, though not in `K[X]` on general `f ∈ W_{r+1}` (see
  `ErrataCounterexamples.lean`).
* Section 13.2 (`L3429`, `L3450`) inherits the `ι(w_k)` vs `ι(w_0 w_k⁻¹)` slip from `L3396` and
  prints `e_i` for `e_k`.
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open Matrix Polynomial TauCeti
open scoped PowerSeries

/-! ### 1. Elementary Polynomial Wronskians (§3.1) -/

section BasicExamples

private lemma derivative'_eq_derivative {R : Type*} [CommSemiring R] (p : R[X]) :
    (Polynomial.derivative' : Derivation R R[X] R[X]) p = Polynomial.derivative p :=
  rfl

/-- The normalized Taylor monomial $x^j / j!$ in $K[x]$. -/
noncomputable def stdMonomial (K : Type*) [Field K] (j : ℕ) : K[X] :=
  Polynomial.C ((j.factorial : K)⁻¹) * Polynomial.X ^ j

/-- Definitional formula for `stdMonomial`. -/
theorem stdMonomial_def (K : Type*) [Field K] (j : ℕ) :
    stdMonomial K j = Polynomial.C ((j.factorial : K)⁻¹) * Polynomial.X ^ j :=
  rfl

@[simp]
theorem stdMonomial_zero (K : Type*) [Field K] : stdMonomial K 0 = 1 := by
  simp [stdMonomial]

theorem derivative_stdMonomial_succ {K : Type*} [Field K] [CharZero K] (j : ℕ) :
    (Polynomial.derivative' : Derivation K K[X] K[X]) (stdMonomial K (j + 1)) =
      stdMonomial K j := by
  rw [derivative'_eq_derivative, stdMonomial, Polynomial.derivative_C_mul_X_pow,
    Nat.add_sub_cancel, stdMonomial]
  have hj : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (((j + 1).factorial : ℕ) : K) = ((j + 1 : ℕ) : K) * (j.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, mul_inv]
  congr 2
  rw [mul_right_comm, inv_mul_cancel₀ hj, one_mul]

/-- On `PolyDegLE K r`, `stdNormalizedCollection K r i` coerces to `stdMonomial K i.val`. -/
theorem coe_stdNormalizedCollection {K : Type*} [Field K] {r : ℕ}
    (i : Fin (r + 1)) :
    (stdNormalizedCollection K r i : K[X]) = stdMonomial K i.val := by
  rw [stdNormalizedCollection_def, PolyDegLE.taylorMonomial_def]
  ext k
  simp [Polynomial.degreeLT.basis_val, stdMonomial]

/-- **Section 3.1 Example 1 (`L631–638`)**: `Wr(1, x, x^2/2, ..., x^{m-1}/(m-1)!) = 1`. -/
theorem wronskian_stdMonomial_prefix (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun j : Fin m ↦ stdMonomial K j.val) =
      1 := by
  induction m with
  | zero =>
    rw [← Derivation.det_wronskianMatrix]
    exact Matrix.det_fin_zero
  | succ m ih =>
    have hcons : (fun j : Fin (m + 1) ↦ stdMonomial K j.val) =
        Fin.cons 1 (fun j : Fin m ↦ stdMonomial K (j.val + 1)) := by
      ext1 j
      refine Fin.cases (by simp) (fun k ↦ by simp) j
    rw [hcons, Derivation.wronskian_cons_one]
    have hcomp :
        ((Polynomial.derivative' : Derivation K K[X] K[X]) ∘
          fun j : Fin m ↦ stdMonomial K (j.val + 1)) =
          fun j : Fin m ↦ stdMonomial K j.val := by
      ext1 j
      exact derivative_stdMonomial_succ j.val
    rw [hcomp, ih]

/-- **Section 3.1 Example 2 (`L640–649`)**:
`Wr(1, x, ..., x^{i-1}/(i-1)!, x^{i+1}/(i+1)!) = x`. -/
theorem wronskian_stdMonomial_skip_prefix (K : Type*) [Field K] [CharZero K] (i : ℕ) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun j : Fin (i + 1) ↦
          if j.val < i then stdMonomial K j.val else stdMonomial K (i + 1)) =
      Polynomial.X := by
  induction i with
  | zero =>
    rw [← Derivation.det_wronskianMatrix, Matrix.det_fin_one]
    simp [stdMonomial]
  | succ i ih =>
    have hcons :
        (fun j : Fin (i + 2) ↦
            if j.val < i + 1 then stdMonomial K j.val else stdMonomial K (i + 2)) =
          Fin.cons 1 (fun j : Fin (i + 1) ↦
            if j.val < i then stdMonomial K (j.val + 1) else stdMonomial K (i + 2)) := by
      ext1 j
      refine Fin.cases (by simp) (fun k ↦ ?_) j
      by_cases hk : k.val < i <;> simp [hk]
    rw [hcons, Derivation.wronskian_cons_one]
    have hcomp :
        ((Polynomial.derivative' : Derivation K K[X] K[X]) ∘
          fun j : Fin (i + 1) ↦
            if j.val < i then stdMonomial K (j.val + 1) else stdMonomial K (i + 2)) =
          fun j : Fin (i + 1) ↦
            if j.val < i then stdMonomial K j.val else stdMonomial K (i + 1) := by
      ext1 j
      dsimp only [Function.comp_apply]
      split_ifs
      · exact derivative_stdMonomial_succ j.val
      · exact derivative_stdMonomial_succ (i + 1)
    rw [hcomp, ih]

end BasicExamples

/-! ### 2. Normalized Collection Wronskians, Sylvester Identity, and Repaired Action (§3.2–3.3) -/

section NormalizedWronskians

/-- The $i$-th leading Wronskian polynomial $f_i(x) = \mathrm{Wr}(u_0, \dots, u_i)$ of a polynomial
collection `u : Fin (r + 1) → PolyDegLE K r` (`L654`). -/
noncomputable def wronskianSeq {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i : Fin (r + 1)) : K[X] :=
  (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
    (fun j : Fin (i.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X]))

/-- Definitional formula for `wronskianSeq`. -/
theorem wronskianSeq_def {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i : Fin (r + 1)) :
    wronskianSeq u i =
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun j : Fin (i.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X])) :=
  rfl

/-- Constant term of a polynomial as a ring homomorphism `K[X] →+* K`. -/
private noncomputable def evalZeroHom (K : Type*) [CommRing K] : K[X] →+* K :=
  Polynomial.evalRingHom 0

private lemma evalZeroHom_iterate_derivative {K : Type*} [CommRing K] {r : ℕ}
    (p : PolyDegLE K r) (k : ℕ) :
    evalZeroHom K (((Polynomial.derivative' : Derivation K K[X] K[X]) : K[X] → K[X])^[k]
      (p : K[X])) = p.taylorCoeff k := by
  have hder : ∀ m (q : K[X]),
      (((Polynomial.derivative' : Derivation K K[X] K[X]) : K[X] → K[X])^[m] q) =
        Polynomial.derivative^[m] q := fun m q ↦ by
    induction m generalizing q with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  rw [evalZeroHom, Polynomial.coe_evalRingHom, hder, PolyDegLE.taylorCoeff_def]

/-- **Section 3.2 (`L662–667`)**: For a $c$-normalized collection `u`,
`f_i(0) = ∏_{j ≤ i} c_j`. -/
theorem wronskianSeq_eval_zero {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin (r + 1)) :
    (wronskianSeq u i).eval 0 =
      ∏ j : Fin (i.val + 1), (c ⟨j.val, by omega⟩ : K) := by
  have heval : (wronskianSeq u i).eval 0 =
      evalZeroHom K ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
        (fun j : Fin (i.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X]))).det := by
    rw [wronskianSeq_def, ← Derivation.det_wronskianMatrix]
    rfl
  rw [heval, RingHom.map_det, RingHom.mapMatrix_apply]
  set M := ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (i.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X]))).map (evalZeroHom K)
  have hM : ∀ p q : Fin (i.val + 1), M p q = (u ⟨q.val, by omega⟩).taylorCoeff p.val := by
    intro p q
    simp [M, Derivation.wronskianMatrix_apply, evalZeroHom_iterate_derivative]
  have hlow : M.IsLowerTriangular := by
    intro p q hpq
    rw [hM]
    exact (hu.normalized ⟨q.val, by omega⟩).1 p.val hpq
  rw [Matrix.det_of_isLowerTriangular M hlow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hM, (hu.normalized ⟨j.val, by omega⟩).2]

/-- Every Wronskian of a normalized collection does not vanish at `0` over a nontrivial ring. -/
theorem wronskianSeq_eval_zero_ne_zero {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin (r + 1)) :
    (wronskianSeq u i).eval 0 ≠ 0 := by
  rw [wronskianSeq_eval_zero hu i]
  have hunit : (∏ j : Fin (i.val + 1), (c ⟨j.val, by omega⟩ : K)) =
      ((∏ j : Fin (i.val + 1), c ⟨j.val, by omega⟩ : Kˣ) : K) := by
    simp
  rw [hunit]
  exact Units.ne_zero _

/-- The Wronskian of the standard normalized collection is identically `1`. -/
theorem wronskianSeq_stdNormalizedCollection {K : Type*} [Field K] [CharZero K] (r : ℕ)
    (i : Fin (r + 1)) :
    wronskianSeq (stdNormalizedCollection K r) i = 1 := by
  rw [wronskianSeq_def]
  have hfun : (fun j : Fin (i.val + 1) ↦ (stdNormalizedCollection K r ⟨j.val, by omega⟩ : K[X])) =
      fun j : Fin (i.val + 1) ↦ stdMonomial K j.val := by
    ext1 j
    exact coe_stdNormalizedCollection ⟨j.val, by omega⟩
  rw [hfun]
  exact wronskian_stdMonomial_prefix K (i.val + 1)

/-- The shifted polynomial Wronskian $\hat{f}_i(x) = \mathrm{Wr}(u_0, \dots, u_{i-1}, u_{i+1})$
entering the transition $A_i(a) u$ (`L675`). -/
noncomputable def wronskianHatSeq {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i : Fin r) : K[X] :=
  (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
    (Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X])) (u i.succ : K[X]))

/-- Definitional formula for `wronskianHatSeq`. -/
theorem wronskianHatSeq_def {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i : Fin r) :
    wronskianHatSeq u i =
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X])) (u i.succ : K[X])) :=
  rfl

/-- At `0`, `wronskianHatSeq u i` vanishes for every $c$-normalized collection (`L675`). -/
theorem wronskianHatSeq_eval_zero {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin r) :
    (wronskianHatSeq u i).eval 0 = 0 := by
  let w : Fin (i.val + 1) → PolyDegLE K r :=
    Fin.snoc (fun j : Fin i.val ↦ u ⟨j.val, by omega⟩) (u i.succ)
  have hw_coe : Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X])) (u i.succ : K[X]) =
      fun j : Fin (i.val + 1) ↦ (w j : K[X]) := by
    ext1 j
    refine Fin.lastCases (by simp [w]) (fun k ↦ by simp [w]) j
  rw [wronskianHatSeq_def, hw_coe, ← Derivation.det_wronskianMatrix]
  change evalZeroHom K ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (i.val + 1) ↦ (w j : K[X]))).det = 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  set M := ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (i.val + 1) ↦ (w j : K[X]))).map (evalZeroHom K)
  have hcol : ∀ p : Fin (i.val + 1), M p (Fin.last i.val) = 0 := by
    intro p
    simp only [M, Matrix.map_apply, Derivation.wronskianMatrix_apply,
      evalZeroHom_iterate_derivative]
    have hw_last : w (Fin.last i.val) = u i.succ := by simp [w]
    rw [hw_last]
    exact (hu.normalized i.succ).1 p.val (by simpa [Fin.val_succ] using p.isLt)
  exact Matrix.det_eq_zero_of_column_eq_zero (Fin.last i.val) hcol

/-- The linear term `(wronskianHatSeq u i).coeff 1` equals `(∏_{j < i} c_j) * c_{i+1}`
(`L670`, `L675`). -/
theorem wronskianHatSeq_coeff_one {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin r) :
    (wronskianHatSeq u i).coeff 1 =
      (∏ j : Fin i.val, (c ⟨j.val, by omega⟩ : K)) * (c i.succ : K) := by
  have hcoeff1 : (wronskianHatSeq u i).coeff 1 =
      (Polynomial.derivative (wronskianHatSeq u i)).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hcoeff1, ← derivative'_eq_derivative, wronskianHatSeq_def]
  let w : Fin (i.val + 1) → PolyDegLE K r :=
    Fin.snoc (fun j : Fin i.val ↦ u ⟨j.val, by omega⟩) (u i.succ)
  have hw_coe : Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X])) (u i.succ : K[X]) =
      fun j : Fin (i.val + 1) ↦ (w j : K[X]) := by
    ext1 j
    refine Fin.lastCases (by simp [w]) (fun k ↦ by simp [w]) j
  rw [hw_coe, Derivation.apply_wronskian_succ]
  change evalZeroHom K (((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (i.val + 1) ↦ (w j : K[X]))).updateRow (Fin.last i.val)
      (fun j ↦ ((Polynomial.derivative' : Derivation K K[X] K[X]) : K[X] → K[X])^[i.val + 1]
        (w j : K[X]))).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  set M := (((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (i.val + 1) ↦ (w j : K[X]))).updateRow (Fin.last i.val)
      (fun j ↦ ((Polynomial.derivative' : Derivation K K[X] K[X]) : K[X] → K[X])^[i.val + 1]
        (w j : K[X]))).map (evalZeroHom K)
  have hM : ∀ p q : Fin (i.val + 1),
      M p q = (w q).taylorCoeff (if p = Fin.last i.val then i.val + 1 else p.val) := by
    intro p q
    simp only [M, Matrix.map_apply]
    by_cases hp : p = Fin.last i.val
    · subst hp
      rw [Matrix.updateRow_self, evalZeroHom_iterate_derivative, ite_eq_left rfl]
    · rw [Matrix.updateRow_ne hp, Derivation.wronskianMatrix_apply,
        evalZeroHom_iterate_derivative, ite_eq_right hp]
  have hlow : M.IsLowerTriangular := by
    intro p q hpq
    have hpq' : p.val < q.val := hpq
    rw [hM]
    have hp_lt_last : p ≠ Fin.last i.val := by
      intro hlast
      subst hlast
      have hq_le : q.val ≤ i.val := Nat.lt_succ_iff.mp q.isLt
      simp only [Fin.val_last] at hpq'
      omega
    rw [ite_eq_right hp_lt_last]
    by_cases hq_last : q = Fin.last i.val
    · subst hq_last
      have hw_last : w (Fin.last i.val) = u i.succ := by simp [w]
      rw [hw_last]
      exact (hu.normalized i.succ).1 p.val (by simpa [Fin.val_succ] using p.isLt)
    · have hq_lt : q.val < i.val := by
        have := q.isLt
        have : q.val ≠ i.val := fun h ↦ hq_last (Fin.ext h)
        omega
      have hw_cast : w q = u ⟨q.val, by omega⟩ := by
        change w (Fin.castSucc ⟨q.val, hq_lt⟩) = _
        dsimp only [w]
        rw [Fin.snoc_castSucc]
      rw [hw_cast]
      exact (hu.normalized ⟨q.val, by omega⟩).1 p.val hpq'
  rw [Matrix.det_of_isLowerTriangular M hlow, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hM]
    have hj_ne : j.castSucc ≠ Fin.last i.val := Fin.castSucc_ne_last j
    rw [ite_eq_right hj_ne]
    have hw_j : w j.castSucc = u ⟨j.val, by omega⟩ := by simp [w]
    rw [hw_j, Fin.val_castSucc, (hu.normalized ⟨j.val, by omega⟩).2]
  · rw [hM, ite_eq_left rfl]
    have hw_last : w (Fin.last i.val) = u i.succ := by simp [w]
    rw [hw_last]
    exact (hu.normalized i.succ).2

/-- **Sylvester / Desnanot--Jacobi Wronskian identity**: for every commutative ring `K` and any
`u : Fin (r + 1) → PolyDegLE K r` and `i : Fin r`,
`Wr(f_i, f̂_i) = f_{i-1} f_{i+1}` (with `f_{-1} = 1`). -/
theorem wronskian_pair_wronskianSeq_hat {K : Type*} [CommRing K] {r : ℕ}
    (u : Fin (r + 1) → PolyDegLE K r) (i : Fin r) :
    let fPrev : K[X] := if _ : i.val = 0 then 1 else wronskianSeq u ⟨i.val - 1, by omega⟩
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        ![wronskianSeq u i.castSucc, wronskianHatSeq u i] =
      fPrev * wronskianSeq u i.succ := by
  intro fPrev
  set D : Derivation K K[X] K[X] := Polynomial.derivative'
  by_cases hi0 : i.val = 0
  · have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hi_eq : i = ⟨0, hr0⟩ := Fin.ext hi0
    subst hi_eq
    have hfPrev : fPrev = 1 := dite_eq_left rfl
    have hf0 : wronskianSeq u ⟨0, Nat.succ_pos r⟩ = (u ⟨0, Nat.succ_pos r⟩ : K[X]) := by
      rw [wronskianSeq_def, ← Derivation.det_wronskianMatrix, Matrix.det_fin_one,
        Derivation.wronskianMatrix_apply]
      rfl
    have hhat0 : wronskianHatSeq u ⟨0, hr0⟩ = (u ⟨1, by omega⟩ : K[X]) := by
      rw [wronskianHatSeq_def, ← Derivation.det_wronskianMatrix, Matrix.det_fin_one,
        Derivation.wronskianMatrix_apply]
      change (Fin.snoc (α := fun _ : Fin 1 ↦ K[X])
        (fun j : Fin 0 ↦ (u ⟨j.val, by omega⟩ : K[X]))
        (u ((⟨0, hr0⟩ : Fin r).succ) : K[X])) (Fin.last 0) = _
      rw [Fin.snoc_last]
      rfl
    have hf1 : wronskianSeq u ⟨1, by omega⟩ =
        D.wronskian ![(u ⟨0, Nat.succ_pos r⟩ : K[X]), (u ⟨1, by omega⟩ : K[X])] := by
      rw [wronskianSeq_def]
      congr 1; ext1 j
      fin_cases j <;> rfl
    rw [hfPrev, one_mul]
    change D.wronskian ![wronskianSeq u ⟨0, Nat.succ_pos r⟩, wronskianHatSeq u ⟨0, hr0⟩] =
      wronskianSeq u ⟨1, by omega⟩
    rw [hf0, hhat0, hf1]
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, i.val = p + 1 := Nat.exists_eq_succ_of_ne_zero hi0
    have hfPrev : fPrev = wronskianSeq u ⟨p, by omega⟩ := by
      simp only [fPrev, dite_eq_right hi0]
      congr 1; simp only [Fin.ext_iff]; omega
    rw [hfPrev]
    let g : Fin (p + 3) → K[X] := fun j ↦ (u ⟨j.val, by omega⟩ : K[X])
    let M : Matrix (Fin (p + 3)) (Fin (p + 3)) K[X] := D.wronskianMatrix g
    let S : Finset (Fin (p + 3)) := Finset.univ.image (fun j : Fin (p + 1) ↦ j.castSucc.castSucc)
    have hS : S.card = p + 1 := by
      rw [Finset.card_image_of_injective _
        (fun a b hab ↦ Fin.castSucc_inj.mp (Fin.castSucc_inj.mp hab)), Finset.card_fin]
    have hSc : Sᶜ.card = p + 3 - (p + 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    have hsyl := Matrix.det_sylvesterBordered M S hS (by omega)
    have hexp : p + 3 - (p + 1) - 1 = 1 := by omega
    rw [hexp, pow_one] at hsyl
    have hS_emb : ∀ j : Fin (p + 1), S.orderEmbOfFin hS j = j.castSucc.castSucc := by
      have hm : StrictMono (fun k : Fin (p + 1) ↦ k.castSucc.castSucc) :=
        fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hmem : ∀ k : Fin (p + 1), k.castSucc.castSucc ∈ S := fun k ↦
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      exact congrFun (Finset.orderEmbOfFin_unique hS hmem hm).symm
    have hSc_emb : ∀ x : Fin (p + 3 - (p + 1)),
        Sᶜ.orderEmbOfFin hSc x =
          if x.val = 0 then (Fin.last (p + 1)).castSucc else Fin.last (p + 2) := by
      let f : Fin (p + 3 - (p + 1)) → Fin (p + 3) :=
        fun x ↦ if x.val = 0 then (Fin.last (p + 1)).castSucc else Fin.last (p + 2)
      have hf_mono : StrictMono f := by
        intro a b hab
        have hab' : a.val < b.val := hab
        have ha2 : a.val < 2 := by have := a.isLt; omega
        have hb2 : b.val < 2 := by have := b.isLt; omega
        have ha0 : a.val = 0 := by omega
        have hb1 : b.val ≠ 0 := by omega
        simp only [f, ha0, ↓reduceIte, hb1, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
        omega
      have hf_mem : ∀ x, f x ∈ Sᶜ := by
        intro x
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨j, -, hj⟩
        have hjv := congrArg Fin.val hj
        by_cases hx0 : x.val = 0
        · simp only [f, hx0, ↓reduceIte, Fin.val_castSucc, Fin.val_last] at hjv
          omega
        · simp only [f, hx0, ↓reduceIte, Fin.val_castSucc, Fin.val_last] at hjv
          omega
      exact congrFun (Finset.orderEmbOfFin_unique hSc hf_mem hf_mono).symm
    have hcore_det : (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det =
        wronskianSeq u ⟨p, by omega⟩ := by
      have hmat : M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS) =
          D.wronskianMatrix (fun j : Fin (p + 1) ↦ (u ⟨j.val, by omega⟩ : K[X])) := by
        refine Matrix.ext fun r s ↦ ?_
        simp [M, hS_emb, g]
      rw [hmat, Derivation.det_wronskianMatrix, wronskianSeq_def]
    have hM_det : M.det = wronskianSeq u i.succ := by
      rw [Derivation.det_wronskianMatrix, wronskianSeq_def, ← Derivation.det_wronskianMatrix]
      have heqv : D.wronskianMatrix g =
          (D.wronskianMatrix
            (fun j : Fin (i.succ.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X]))).submatrix
              (finCongr (by simp [Fin.val_succ, hp]))
              (finCongr (by simp [Fin.val_succ, hp])) := by
        refine Matrix.ext fun r s ↦ ?_
        simp [g]
      rw [← Derivation.det_wronskianMatrix, heqv, Matrix.det_submatrix_equiv_self]
    let e2 : Fin 2 ≃ Fin (p + 3 - (p + 1)) := finCongr (by omega)
    have he0 : Sᶜ.orderEmbOfFin hSc (e2 0) = (Fin.last (p + 1)).castSucc := by
      simpa [e2] using hSc_emb (e2 0)
    have he1 : Sᶜ.orderEmbOfFin hSc (e2 1) = Fin.last (p + 2) := by
      have hv1 : (e2 1).val = 1 := rfl
      simpa [hv1] using hSc_emb (e2 1)
    let syl2 : Matrix (Fin 2) (Fin 2) K[X] := (Matrix.sylvesterBordered M S hS).submatrix e2 e2
    let eB : Fin (p + 1) ⊕ Fin 1 ≃ Fin (p + 2) := finSumFinEquiv
    have h_last_cs : finCongr (by simp [hp] : p + 2 = i.castSucc.val + 1) (eB (Sum.inr 0)) =
        Fin.last i.castSucc.val := Fin.ext (by simp [eB, hp])
    have hs_cs : ∀ s : Fin (p + 1),
        finCongr (by simp [hp] : p + 2 = i.val + 1) (eB (Sum.inl s)) =
          Fin.castSucc ⟨s.val, by omega⟩ := fun s ↦ Fin.ext (by simp [eB])
    have h_last : finCongr (by simp [hp] : p + 2 = i.val + 1) (eB (Sum.inr 0)) =
        Fin.last i.val := Fin.ext (by simp [eB, hp])
    have h_succ_eq : (⟨p + 2, by omega⟩ : Fin (r + 1)) = i.succ := Fin.ext (by simp [hp])
    have h00 : syl2 0 0 = wronskianSeq u i.castSucc := by
      dsimp only [syl2]
      rw [Matrix.submatrix_apply, Matrix.sylvesterBordered_apply]
      have hblk :
          Matrix.fromBlocks
            (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
            (Matrix.of fun r (_ : Fin 1) ↦ M (S.orderEmbOfFin hS r) (Sᶜ.orderEmbOfFin hSc (e2 0)))
            (Matrix.of fun (_ : Fin 1) s ↦ M (Sᶜ.orderEmbOfFin hSc (e2 0)) (S.orderEmbOfFin hS s))
            (Matrix.of fun (_ _ : Fin 1) ↦
              M (Sᶜ.orderEmbOfFin hSc (e2 0)) (Sᶜ.orderEmbOfFin hSc (e2 0))) =
            (D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
              (u ⟨j.val, by omega⟩ : K[X]))).submatrix
                (eB.trans (finCongr (by simp [hp])))
                (eB.trans (finCongr (by simp [hp]))) := by
        refine Matrix.ext fun r s ↦ ?_
        rcases r with r | r <;> rcases s with s | s
        · simp [M, hS_emb, g, eB]
        · rw [Subsingleton.elim s 0]; simp [M, hS_emb, he0, g, eB]
        · rw [Subsingleton.elim r 0]; simp [M, hS_emb, he0, g, eB]
        · rw [Subsingleton.elim r 0, Subsingleton.elim s 0]; simp [M, he0, g, eB]
      rw [hblk, Matrix.det_submatrix_equiv_self, Derivation.det_wronskianMatrix, wronskianSeq_def]
    have h01 : syl2 0 1 = wronskianHatSeq u i := by
      dsimp only [syl2]
      rw [Matrix.submatrix_apply, Matrix.sylvesterBordered_apply]
      have hblk :
          Matrix.fromBlocks
            (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
            (Matrix.of fun r (_ : Fin 1) ↦ M (S.orderEmbOfFin hS r) (Sᶜ.orderEmbOfFin hSc (e2 1)))
            (Matrix.of fun (_ : Fin 1) s ↦ M (Sᶜ.orderEmbOfFin hSc (e2 0)) (S.orderEmbOfFin hS s))
            (Matrix.of fun (_ _ : Fin 1) ↦
              M (Sᶜ.orderEmbOfFin hSc (e2 0)) (Sᶜ.orderEmbOfFin hSc (e2 1))) =
            (D.wronskianMatrix (Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X]))
              (u i.succ : K[X]))).submatrix
                (eB.trans (finCongr (by simp [hp])))
                (eB.trans (finCongr (by simp [hp]))) := by
        refine Matrix.ext fun r s ↦ ?_
        rcases r with r | r <;> rcases s with s | s
        · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, Equiv.trans_apply]
          rw [hs_cs, hs_cs, Derivation.wronskianMatrix_apply, Fin.snoc_castSucc]
          simp [M, hS_emb, g]
        · rw [Subsingleton.elim s 0]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.submatrix_apply,
            Equiv.trans_apply]
          rw [hs_cs, h_last, Derivation.wronskianMatrix_apply, Fin.snoc_last]
          simp [M, hS_emb, he1, g, h_succ_eq]
        · rw [Subsingleton.elim r 0]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.submatrix_apply,
            Equiv.trans_apply]
          rw [h_last, hs_cs, Derivation.wronskianMatrix_apply, Fin.snoc_castSucc]
          simp [M, he0, hS_emb, g, hp]
        · rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.submatrix_apply,
            Equiv.trans_apply]
          rw [h_last, Derivation.wronskianMatrix_apply, Fin.snoc_last]
          simp [M, he0, he1, g, hp, h_succ_eq]
      rw [hblk, Matrix.det_submatrix_equiv_self, Derivation.det_wronskianMatrix,
        wronskianHatSeq_def]
    have h10 : syl2 1 0 = D (wronskianSeq u i.castSucc) := by
      dsimp only [syl2]
      rw [Matrix.submatrix_apply, Matrix.sylvesterBordered_apply, wronskianSeq_def,
        Derivation.apply_wronskian_succ]
      let W := (D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
          (u ⟨j.val, by omega⟩ : K[X]))).updateRow (Fin.last i.castSucc.val)
        (fun j ↦ (D : K[X] → K[X])^[i.castSucc.val + 1] (u ⟨j.val, by omega⟩ : K[X]))
      have hblk :
          Matrix.fromBlocks
            (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
            (Matrix.of fun r (_ : Fin 1) ↦ M (S.orderEmbOfFin hS r) (Sᶜ.orderEmbOfFin hSc (e2 0)))
            (Matrix.of fun (_ : Fin 1) s ↦ M (Sᶜ.orderEmbOfFin hSc (e2 1)) (S.orderEmbOfFin hS s))
            (Matrix.of fun (_ _ : Fin 1) ↦
              M (Sᶜ.orderEmbOfFin hSc (e2 1)) (Sᶜ.orderEmbOfFin hSc (e2 0))) =
            W.submatrix
              (eB.trans (finCongr (by simp [hp])))
              (eB.trans (finCongr (by simp [hp]))) := by
        refine Matrix.ext fun r s ↦ ?_
        rcases r with r | r
        · have hr : (finCongr (by simp [hp] : p + 2 = i.castSucc.val + 1)
              (eB (Sum.inl r))) ≠ Fin.last i.castSucc.val := by
            intro h
            have hv := congrArg Fin.val h
            have hrlt := r.isLt
            simp only [finCongr_apply, Fin.val_cast, Fin.val_last, Fin.val_castSucc, eB,
              finSumFinEquiv_apply_left, Fin.val_castAdd] at hv
            omega
          rcases s with s | s
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, Equiv.trans_apply]
            dsimp only [W]
            rw [Matrix.updateRow_ne hr]
            simp [M, hS_emb, g, eB]
          · rw [Subsingleton.elim s 0]
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply]
            dsimp only [W]
            rw [Matrix.updateRow_ne hr]
            simp [M, hS_emb, he0, g, eB]
        · rw [Subsingleton.elim r 0]
          rcases s with s | s
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply, h_last_cs]
            dsimp only [W]
            rw [Matrix.updateRow_self]
            simp [M, he1, hS_emb, g, eB, hp]
          · rw [Subsingleton.elim s 0]
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply, h_last_cs]
            dsimp only [W]
            rw [Matrix.updateRow_self]
            simp [M, he1, he0, g, hp]
      rw [hblk, Matrix.det_submatrix_equiv_self]
    have h11 : syl2 1 1 = D (wronskianHatSeq u i) := by
      dsimp only [syl2]
      rw [Matrix.submatrix_apply, Matrix.sylvesterBordered_apply, wronskianHatSeq_def]
      let fvec : Fin (i.val + 1) → K[X] :=
        Fin.snoc (fun j : Fin i.val ↦ (u ⟨j.val, by omega⟩ : K[X])) (u i.succ : K[X])
      rw [D.apply_wronskian_succ fvec]
      let W := (D.wronskianMatrix fvec).updateRow (Fin.last i.val)
        (fun j ↦ (D : K[X] → K[X])^[i.val + 1] (fvec j))
      have hblk :
          Matrix.fromBlocks
            (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS))
            (Matrix.of fun r (_ : Fin 1) ↦ M (S.orderEmbOfFin hS r) (Sᶜ.orderEmbOfFin hSc (e2 1)))
            (Matrix.of fun (_ : Fin 1) s ↦ M (Sᶜ.orderEmbOfFin hSc (e2 1)) (S.orderEmbOfFin hS s))
            (Matrix.of fun (_ _ : Fin 1) ↦
              M (Sᶜ.orderEmbOfFin hSc (e2 1)) (Sᶜ.orderEmbOfFin hSc (e2 1))) =
            W.submatrix
              (eB.trans (finCongr (by simp [hp])))
              (eB.trans (finCongr (by simp [hp]))) := by
        refine Matrix.ext fun r s ↦ ?_
        rcases r with r | r
        · have hr : (finCongr (by simp [hp] : p + 2 = i.val + 1) (eB (Sum.inl r))) ≠
              Fin.last i.val := by
            intro h
            have hv := congrArg Fin.val h
            have hrlt := r.isLt
            simp only [finCongr_apply, Fin.val_cast, Fin.val_last, eB,
              finSumFinEquiv_apply_left, Fin.val_castAdd] at hv
            omega
          rcases s with s | s
          · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, Equiv.trans_apply]
            dsimp only [W]
            rw [Matrix.updateRow_ne hr, hs_cs, hs_cs, Derivation.wronskianMatrix_apply]
            dsimp only [fvec]
            rw [Fin.snoc_castSucc]
            simp [M, hS_emb, g]
          · rw [Subsingleton.elim s 0]
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply]
            dsimp only [W]
            rw [Matrix.updateRow_ne hr, hs_cs, h_last, Derivation.wronskianMatrix_apply]
            dsimp only [fvec]
            rw [Fin.snoc_last]
            simp [M, hS_emb, he1, g, h_succ_eq]
        · rw [Subsingleton.elim r 0]
          rcases s with s | s
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply, h_last]
            dsimp only [W]
            rw [Matrix.updateRow_self, hs_cs]
            dsimp only [fvec]
            rw [Fin.snoc_castSucc]
            simp [M, he1, hS_emb, g, hp]
          · rw [Subsingleton.elim s 0]
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.submatrix_apply,
              Equiv.trans_apply, h_last]
            dsimp only [W]
            rw [Matrix.updateRow_self]
            dsimp only [fvec]
            rw [Fin.snoc_last]
            simp [M, he1, g, hp, h_succ_eq]
      rw [hblk, Matrix.det_submatrix_equiv_self]
    have hsyl_det : syl2.det = (Matrix.sylvesterBordered M S hS).det := by
      dsimp [syl2]; rw [Matrix.det_submatrix_equiv_self]
    rw [D.wronskian_pair, ← h10, ← h11, ← h00, ← h01, ← Matrix.det_fin_two, hsyl_det,
      hsyl, hcore_det, hM_det]

private lemma phiEmbed_bzMat_det {K : Type*} [CommRing K] {n : ℕ} (i : Fin (n - 1)) (a : Kˣ) :
    (phiEmbed n i (bzMat a)).det = 1 := by
  let D : Matrix (Fin 2) (Fin 2) K := !![((a⁻¹ : Kˣ) : K), 0; 0, (a : K)]
  let U : Matrix (Fin 2) (Fin 2) K := !![1, (a : K); 0, 1]
  have hfac : phiEmbed n i (bzMat a) = phiEmbed n i D * phiEmbed n i U := by
    rw [← phiEmbed_mul]
    congr 1
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp [D, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_tri : (phiEmbed n i D).IsUpperTriangular := by
    intro r c hcr
    have hcr' : c.val < r.val := hcr
    rw [phiEmbed_def, Matrix.of_apply]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> try omega
    · rfl
  have hU_tri : (phiEmbed n i U).IsUpperTriangular := by
    intro r c hcr
    have hcr' : c.val < r.val := hcr
    rw [phiEmbed_def, Matrix.of_apply]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> try omega
    · rfl
  rw [hfac, Matrix.det_mul, Matrix.det_of_isUpperTriangular hD_tri,
    Matrix.det_of_isUpperTriangular hU_tri]
  have hp1 : (∏ j : Fin n, phiEmbed n i D j j) = 1 := by
    let s0 : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    let s1 : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have hs01 : s0 ≠ s1 := Fin.ne_of_val_ne (by simp [s0, s1])
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
      ← Finset.mul_prod_erase (Finset.univ.erase s0) _
        (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ s1⟩)]
    have hrest : (∏ j ∈ (Finset.univ.erase s0).erase s1, phiEmbed n i D j j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj0 : j ≠ s0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
      have hj1 : j ≠ s1 := fun h ↦ (Finset.mem_erase.mp hj).1 h
      dsimp only [s0, s1] at hj0 hj1
      simp [phiEmbed_def, hj0, hj1]
    rw [hrest, mul_one, phiEmbed_apply_fst_fst, phiEmbed_apply_snd_snd]
    simp [D]
  have hp2 : (∏ j : Fin n, phiEmbed n i U j j) = 1 := by
    let s0 : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    let s1 : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have hs01 : s0 ≠ s1 := Fin.ne_of_val_ne (by simp [s0, s1])
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
      ← Finset.mul_prod_erase (Finset.univ.erase s0) _
        (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ s1⟩)]
    have hrest : (∏ j ∈ (Finset.univ.erase s0).erase s1, phiEmbed n i U j j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj0 : j ≠ s0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
      have hj1 : j ≠ s1 := fun h ↦ (Finset.mem_erase.mp hj).1 h
      dsimp only [s0, s1] at hj0 hj1
      simp [phiEmbed_def, hj0, hj1]
    rw [hrest, mul_one, phiEmbed_apply_fst_fst, phiEmbed_apply_snd_snd]
    simp [U]
  rw [hp1, hp2, mul_one]

/-- **Repaired Proposition (§3.3, `L673–677`)**: for every `u : Fin (r + 1) → PolyDegLE K r`,
`i : Fin r`, `a : Kˣ`, and `k : Fin (r + 1)`:
- for `k < i`: `(Wr(A_i(a) u))_k = f_k`;
- for `k = i`: `(Wr(A_i(a) u))_i = a⁻¹ f_i + f̂_i`;
- for `k ≥ i + 1`: `(Wr(A_i(a) u))_k = f_k` (fixing the `a f_{i+1}` typo since `det A_i(a) = 1`).
-/
theorem bzOpVec_wronskianSeq {K : Type*} [CommRing K] {r : ℕ}
    (i : Fin r) (a : Kˣ) (u : Fin (r + 1) → PolyDegLE K r) (k : Fin (r + 1)) :
    wronskianSeq (bzOpVec i a u) k =
      if k < i.castSucc then wronskianSeq u k
      else if k = i.castSucc then
        Polynomial.C ((a⁻¹ : Kˣ) : K) * wronskianSeq u i.castSucc + wronskianHatSeq u i
      else wronskianSeq u k := by
  set D : Derivation K K[X] K[X] := Polynomial.derivative'
  by_cases hlt : k < i.castSucc
  · rw [ite_eq_left hlt, wronskianSeq_def, wronskianSeq_def]
    congr 1; ext1 j
    have hj0 : (⟨j.val, by omega⟩ : Fin (r + 1)) ≠ i.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hv
      have : k.val < i.val := hlt
      omega
    have hj1 : (⟨j.val, by omega⟩ : Fin (r + 1)) ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      have : k.val < i.val := hlt
      omega
    rw [bzOpVec_apply_of_ne i a u hj0 hj1]
  · rw [ite_eq_right hlt]
    by_cases heq : k = i.castSucc
    · subst heq
      rw [ite_eq_left rfl, wronskianSeq_def, wronskianSeq_def, wronskianHatSeq_def]
      rw [← Derivation.det_wronskianMatrix, ← Derivation.det_wronskianMatrix,
        ← Derivation.det_wronskianMatrix]
      have hmat :
          D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
              (bzOpVec i a u ⟨j.val, by omega⟩ : K[X])) =
            (D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
              (u ⟨j.val, by omega⟩ : K[X]))).updateCol (Fin.last i.val)
              (fun p ↦ (D : K[X] → K[X])^[p.val]
                (Polynomial.C ((a⁻¹ : Kˣ) : K) * (u i.castSucc : K[X]) + (u i.succ : K[X]))) := by
        refine Matrix.ext fun p q ↦ ?_
        rw [Derivation.wronskianMatrix_apply]
        by_cases hq : q = Fin.last i.val
        · subst hq
          rw [Matrix.updateCol_self]
          have hidx : (⟨(Fin.last i.val : Fin (i.castSucc.val + 1)).val, by omega⟩ : Fin (r + 1)) =
              i.castSucc := Fin.ext rfl
          rw [hidx, bzOpVec_apply_castSucc]
          congr 2; simp [Algebra.smul_def]
        · rw [Matrix.updateCol_ne hq, Derivation.wronskianMatrix_apply]
          have hq0 : (⟨q.val, by omega⟩ : Fin (r + 1)) ≠ i.castSucc := by
            intro h; apply hq; ext; simpa using congrArg Fin.val h
          have hq1 : (⟨q.val, by omega⟩ : Fin (r + 1)) ≠ i.succ := by
            intro h
            have hv := congrArg Fin.val h
            have hql := q.isLt
            simp only [Fin.val_castSucc] at hql
            simp only [Fin.val_succ] at hv
            omega
          rw [bzOpVec_apply_of_ne i a u hq0 hq1]
      have hC : ∀ m (q : K[X]), (D : K[X] → K[X])^[m] (Polynomial.C ((a⁻¹ : Kˣ) : K) * q) =
          Polynomial.C ((a⁻¹ : Kˣ) : K) * (D : K[X] → K[X])^[m] q := fun m q ↦ by
        induction m generalizing q with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          have hdq : D (Polynomial.C ((a⁻¹ : Kˣ) : K) * q) =
              Polynomial.C ((a⁻¹ : Kˣ) : K) * D q := by
            rw [derivative'_eq_derivative, derivative'_eq_derivative, Polynomial.derivative_C_mul]
          rw [hdq, ih]
      have hadd : ∀ m (x y : K[X]), (D : K[X] → K[X])^[m] (x + y) =
          (D : K[X] → K[X])^[m] x + (D : K[X] → K[X])^[m] y := fun m x y ↦ by
        induction m generalizing x y with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            Function.iterate_succ_apply, D.map_add, ih]
      have hcol_eq :
          (fun p : Fin (i.castSucc.val + 1) ↦ (D : K[X] → K[X])^[p.val]
              (Polynomial.C ((a⁻¹ : Kˣ) : K) * (u i.castSucc : K[X]) + (u i.succ : K[X]))) =
            Polynomial.C ((a⁻¹ : Kˣ) : K) •
              (fun p : Fin (i.castSucc.val + 1) ↦ (D : K[X] → K[X])^[p.val]
                (u i.castSucc : K[X])) +
            (fun p : Fin (i.castSucc.val + 1) ↦ (D : K[X] → K[X])^[p.val]
              (u i.succ : K[X])) := by
        ext1 p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hadd, hC]
      have hcol_self :
          ((D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
            (u ⟨j.val, by omega⟩ : K[X]))).updateCol (Fin.last i.val)
            (fun p ↦ (D : K[X] → K[X])^[p.val] (u i.castSucc : K[X]))) =
            D.wronskianMatrix (fun j : Fin (i.castSucc.val + 1) ↦
              (u ⟨j.val, by omega⟩ : K[X])) := by
        refine Matrix.ext fun p q ↦ ?_
        by_cases hq : q = Fin.last i.val
        · subst hq; rw [Matrix.updateCol_self, Derivation.wronskianMatrix_apply]; rfl
        · rw [Matrix.updateCol_ne hq]
      rw [hmat, hcol_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hcol_self]
      congr 2
      refine Matrix.ext fun p q ↦ ?_
      by_cases hq : q = Fin.last i.val
      · subst hq
        rw [Matrix.updateCol_self, Derivation.wronskianMatrix_apply, Fin.snoc_last]
      · rw [Matrix.updateCol_ne hq, Derivation.wronskianMatrix_apply,
          Derivation.wronskianMatrix_apply]
        have hq_lt : q.val < i.val := by
          have hqi := q.isLt
          simp only [Fin.val_castSucc] at hqi
          have hqne : q.val ≠ i.val := fun h ↦ hq (Fin.ext h)
          omega
        have hq_eq : q = Fin.castSucc ⟨q.val, hq_lt⟩ := Fin.ext rfl
        rw [hq_eq, Fin.snoc_castSucc]
        rfl
    · rw [ite_eq_right heq]
      have hge : i.succ ≤ k := by
        have h1 : ¬ (k.val < i.val) := hlt
        have h2 : k.val ≠ i.val := fun h ↦ heq (Fin.ext h)
        change i.val + 1 ≤ k.val
        omega
      rw [wronskianSeq_def, wronskianSeq_def, ← Derivation.det_wronskianMatrix,
        ← Derivation.det_wronskianMatrix]
      let i' : Fin (k.val + 1 - 1) := ⟨i.val, by change i.val + 1 ≤ k.val at hge; omega⟩
      let E : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) K[X] :=
        Polynomial.C.mapMatrix (phiEmbed (k.val + 1) i' (bzMat a))
      have hE_det : E.det = 1 := by
        dsimp only [E]
        rw [← RingHom.map_det, phiEmbed_bzMat_det i' a, map_one]
      have hC_sum :
          ∀ (f : Fin (k.val + 1) → K) (g : Fin (k.val + 1) → K[X]) (m : ℕ),
            (D : K[X] → K[X])^[m] (∑ j : Fin (k.val + 1), Polynomial.C (f j) * g j) =
              ∑ j : Fin (k.val + 1), (D : K[X] → K[X])^[m] (g j) * Polynomial.C (f j) := by
        intro f g m
        induction m with
        | zero => simp [mul_comm]
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih]
          have hDsum : ∀ s : Finset (Fin (k.val + 1)), ∀ w : Fin (k.val + 1) → K[X],
              D (∑ j ∈ s, w j) = ∑ j ∈ s, D (w j) := fun s w ↦ map_sum D w s
          rw [hDsum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Function.iterate_succ_apply', derivative'_eq_derivative, derivative'_eq_derivative,
            Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]
      have hmat :
          D.wronskianMatrix (fun j : Fin (k.val + 1) ↦ (bzOpVec i a u ⟨j.val, by omega⟩ : K[X])) =
            D.wronskianMatrix (fun j : Fin (k.val + 1) ↦ (u ⟨j.val, by omega⟩ : K[X])) * Eᵀ := by
        refine Matrix.ext fun p q ↦ ?_
        rw [Matrix.mul_apply, Derivation.wronskianMatrix_apply]
        have hq_phi : ∀ (q j : Fin (k.val + 1)),
            phiEmbed (k.val + 1) i' (bzMat a) q j =
              if q.val = i.val then
                if j.val = i.val then ((a⁻¹ : Kˣ) : K)
                else if j.val = i.val + 1 then 1 else 0
              else if q.val = i.val + 1 then
                if j.val = i.val + 1 then (a : K) else 0
              else if q = j then 1 else 0 := by
          intro q j
          rw [phiEmbed_def, Matrix.of_apply]
          have hs0q : (q = ⟨i'.val, by omega⟩) ↔ q.val = i.val := by simp [Fin.ext_iff, i']
          have hs1q : (q = ⟨i'.val + 1, by omega⟩) ↔ q.val = i.val + 1 := by simp [Fin.ext_iff, i']
          have hs0j : (j = ⟨i'.val, by omega⟩) ↔ j.val = i.val := by simp [Fin.ext_iff, i']
          have hs1j : (j = ⟨i'.val + 1, by omega⟩) ↔ j.val = i.val + 1 := by simp [Fin.ext_iff, i']
          split_ifs <;> simp_all
        have hq_sum :
            (bzOpVec i a u ⟨q.val, by omega⟩ : K[X]) =
              ∑ j : Fin (k.val + 1),
                Polynomial.C (phiEmbed (k.val + 1) i' (bzMat a) q j) *
                  (u ⟨j.val, by omega⟩ : K[X]) := by
          rw [bzOpVec_apply]
          by_cases hq0 : (⟨q.val, by omega⟩ : Fin (r + 1)) = i.castSucc
          · have hqv : q.val = i.val := congrArg Fin.val hq0
            rw [ite_eq_left hq0]
            have hqi0 : (⟨i.val, by omega⟩ : Fin (k.val + 1)) ≠
                ⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩ :=
              Fin.ne_of_val_ne (by simp)
            rw [← Finset.add_sum_erase Finset.univ _
                (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (k.val + 1))),
              ← Finset.add_sum_erase (Finset.univ.erase _) _
                (Finset.mem_erase.mpr ⟨hqi0.symm, Finset.mem_univ _⟩)]
            have hrest : ∑ j ∈ (Finset.univ.erase (⟨i.val, by omega⟩ : Fin (k.val + 1))).erase
                ⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩,
                Polynomial.C (phiEmbed (k.val + 1) i' (bzMat a) q j) *
                  (u ⟨j.val, by omega⟩ : K[X]) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hj0 : j.val ≠ i.val :=
                fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
              have hj1 : j.val ≠ i.val + 1 :=
                fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              rw [hq_phi, ite_eq_left hqv, ite_eq_right hj0, ite_eq_right hj1, map_zero, zero_mul]
            have hne_val : (⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩ :
                Fin (k.val + 1)).val ≠ i.val := by dsimp; omega
            rw [hrest, add_zero, hq_phi, ite_eq_left hqv, ite_eq_left rfl,
              hq_phi, ite_eq_left hqv, ite_eq_right hne_val, ite_eq_left rfl]
            have hu0 : (⟨i.val, by omega⟩ : Fin (r + 1)) = i.castSucc := rfl
            have hu1 : (⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩ : Fin (r + 1)) =
                i.succ := rfl
            simp [Algebra.smul_def, add_comm, hu0, hu1]
          · have hq0v : q.val ≠ i.val := fun h ↦ hq0 (Fin.ext h)
            rw [ite_eq_right hq0]
            by_cases hq1 : (⟨q.val, by omega⟩ : Fin (r + 1)) = i.succ
            · have hq1v : q.val = i.val + 1 := congrArg Fin.val hq1
              rw [ite_eq_left hq1,
                Finset.sum_eq_single (⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩ :
                  Fin (k.val + 1))]
              · rw [hq_phi, ite_eq_right hq0v, ite_eq_left hq1v, ite_eq_left rfl]
                have hu1 : (⟨i.val + 1, by change i.val + 1 ≤ k.val at hge; omega⟩ : Fin (r + 1)) =
                    i.succ := rfl
                simp [Algebra.smul_def, hu1]
              · intro j _ hji
                have hjv : j.val ≠ i.val + 1 := fun h ↦ hji (Fin.ext h)
                rw [hq_phi, ite_eq_right hq0v, ite_eq_left hq1v, ite_eq_right hjv,
                  map_zero, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · have hq1v : q.val ≠ i.val + 1 := fun h ↦ hq1 (Fin.ext h)
              rw [ite_eq_right hq1, Finset.sum_eq_single q]
              · rw [hq_phi, ite_eq_right hq0v, ite_eq_right hq1v, ite_eq_left rfl, map_one, one_mul]
              · intro j _ hjq
                rw [hq_phi, ite_eq_right hq0v, ite_eq_right hq1v, ite_eq_right hjq.symm,
                  map_zero, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hq_sum, hC_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [E, Derivation.wronskianMatrix_apply]
      rw [hmat, Matrix.det_mul, Matrix.det_transpose, hE_det, mul_one]

end NormalizedWronskians

/-! ### 3. Formal Power Series ODE, Wronskian Evolution Theorem, and Examples (§3.4–3.6) -/

section PowerSeriesEvolution

/-- The space $W_{r+1}$ of `(r + 1)`-tuples of polynomials not vanishing at `0` (`L682–684`). -/
def wronskianSpace (K : Type*) [CommRing K] (r : ℕ) : Set (Fin (r + 1) → K[X]) :=
  {f | ∀ j : Fin (r + 1), (f j).eval 0 ≠ 0}

@[simp]
theorem mem_wronskianSpace_iff {K : Type*} [CommRing K] {r : ℕ} {f : Fin (r + 1) → K[X]} :
    f ∈ wronskianSpace K r ↔ ∀ j : Fin (r + 1), (f j).eval 0 ≠ 0 :=
  Iff.rfl

/-- Every normalized collection maps into `wronskianSpace K r` (`L687`). -/
theorem wronskianSeq_mem_wronskianSpace {K : Type*} [CommRing K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} (hu : ∃ c : Fin (r + 1) → Kˣ, IsNormalizedCollection u c) :
    wronskianSeq u ∈ wronskianSpace K r := by
  rcases hu with ⟨c, huc⟩
  exact fun j ↦ wronskianSeq_eval_zero_ne_zero huc j

/-- Explicit formal integration starting with `0` constant term in characteristic zero. -/
noncomputable def psIntegralZero {K : Type*} [Field K] [CharZero K] (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if hn : n = 0 then 0
    else
      let _ : Invertible (n : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hn)
      PowerSeries.coeff (n - 1) f * ⅟ (n : K)

@[simp]
theorem constantCoeff_psIntegralZero {K : Type*} [Field K] [CharZero K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (psIntegralZero f) = 0 := by
  simp [psIntegralZero]

theorem coeff_psIntegralZero_succ {K : Type*} [Field K] [CharZero K] (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (psIntegralZero f) =
      PowerSeries.coeff n f / ((n + 1 : ℕ) : K) := by
  simp [psIntegralZero, invOf_eq_inv, div_eq_mul_inv]

@[simp]
theorem derivative_psIntegralZero {K : Type*} [Field K] [CharZero K] (f : K⟦X⟧) :
    (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧) (psIntegralZero f) = f := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_psIntegralZero_succ]
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  exact div_mul_cancel₀ _ hn

private lemma powerSeries_hasUniqueDiv_of_charZero {K : Type*} [Field K] [CharZero K] :
    HasUniqueDiv K :=
  ⟨fun {n} hn {a b} h ↦ by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact mul_left_cancel₀ hnK (by simpa [nsmul_eq_mul] using h)⟩

/-- **Section 3.4 Existence & Uniqueness in $K\llbracket x\rrbracket$ (`L690–697`)**:
Over any characteristic-zero field `K`, for any `p q : K⟦X⟧` with `constantCoeff p ≠ 0`, there
exists a unique formal power series `h : K⟦X⟧` with `constantCoeff h = 0` solving
`Wr(p, h) = q`, and its linear coefficient equals `constantCoeff q / constantCoeff p`. -/
theorem existsUnique_powerSeries_wronskian_ode {K : Type*} [Field K] [CharZero K]
    (p q : K⟦X⟧) (hp : PowerSeries.constantCoeff p ≠ 0) :
    ∃! h : K⟦X⟧,
      (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).wronskian ![p, h] = q ∧
        PowerSeries.constantCoeff h = 0 := by
  have hunit : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit hp)
  set pu : (K⟦X⟧)ˣ := hunit.unit
  have hpu : (pu : K⟦X⟧) = p := hunit.unit_spec
  set invp : K⟦X⟧ := ((pu⁻¹ : (K⟦X⟧)ˣ) : K⟦X⟧)
  have hmul : p * invp = 1 := by rw [← hpu]; exact Units.mul_inv pu
  have hmulp : invp * p = 1 := by rw [← hpu]; exact Units.inv_mul pu
  have hd_inv : (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧) invp =
      -invp ^ 2 * PowerSeries.derivative p := by
    simp [invp, hpu]
  let h₀ : K⟦X⟧ := p * psIntegralZero (q * invp ^ 2)
  refine ⟨h₀, ⟨?_, ?_⟩, fun h ⟨hh_ode, hh0⟩ ↦ ?_⟩
  · rw [Derivation.wronskian_pair]
    set I := psIntegralZero (q * invp ^ 2)
    have dh₀ : PowerSeries.derivative h₀ =
        p * (q * invp ^ 2) + I * PowerSeries.derivative p := by
      change PowerSeries.derivative (p * I) = _
      rw [PowerSeries.derivative.leibniz p I, smul_eq_mul, smul_eq_mul,
        derivative_psIntegralZero, mul_comm I]
    calc
      p * PowerSeries.derivative h₀ - h₀ * PowerSeries.derivative p
        = p * (p * (q * invp ^ 2) + I * PowerSeries.derivative p) -
            (p * I) * PowerSeries.derivative p := by rw [dh₀]
      _ = q * (p * invp) ^ 2 := by ring
      _ = q := by rw [hmul, one_pow, mul_one]
  · simp [h₀, map_mul]
  · have hdiv_diff :
        (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧) (h * invp) = q * invp ^ 2 := by
      rw [Derivation.wronskian_pair] at hh_ode
      rw [PowerSeries.derivative.leibniz h invp, smul_eq_mul, smul_eq_mul, hd_inv]
      calc
        h * (-invp ^ 2 * PowerSeries.derivative p) + invp * PowerSeries.derivative h
          = (p * PowerSeries.derivative h - h * PowerSeries.derivative p) * invp ^ 2 +
              (1 - p * invp) * invp * PowerSeries.derivative h := by ring
        _ = q * invp ^ 2 := by rw [hh_ode, hmul, sub_self, zero_mul, zero_mul, add_zero]
    have hg_eq : h * invp = psIntegralZero (q * invp ^ 2) := by
      have : HasUniqueDiv K := powerSeries_hasUniqueDiv_of_charZero (K := K)
      refine PowerSeries.derivative.ext ?_ ?_
      · rw [hdiv_diff, derivative_psIntegralZero]
      · simp [hh0]
    calc
      h = h * (invp * p) := by rw [hmulp, mul_one]
      _ = (h * invp) * p := by rw [mul_assoc]
      _ = p * psIntegralZero (q * invp ^ 2) := by rw [hg_eq, mul_comm]

/-- Linear coefficient of the unique power-series solution (`L696`). -/
theorem coeff_one_of_powerSeries_wronskian_ode {K : Type*} [Field K] [CharZero K]
    (p q h : K⟦X⟧)
    (hode : (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).wronskian ![p, h] = q)
    (hh0 : PowerSeries.constantCoeff h = 0) :
    PowerSeries.coeff 1 h * PowerSeries.constantCoeff p = PowerSeries.constantCoeff q := by
  have hc := congrArg PowerSeries.constantCoeff hode
  rw [Derivation.wronskian_pair, map_sub, map_mul, map_mul, hh0, zero_mul, sub_zero] at hc
  have hd : PowerSeries.constantCoeff (PowerSeries.derivative h) = PowerSeries.coeff 1 h := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative]; simp
  rw [hd, mul_comm] at hc
  exact hc

/-- Canonical formal power-series solution $\hat{f}_i \in K\llbracket x\rrbracket$ (`L690–697`). -/
noncomputable def wronskianSeriesHat {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (f : Fin (r + 1) → K[X]) (i : Fin r) : K⟦X⟧ :=
  let p : K⟦X⟧ := (f i.castSucc : K[X])
  let fPrev : K[X] := if _ : i.val = 0 then 1 else f ⟨i.val - 1, by omega⟩
  let q : K⟦X⟧ := ((fPrev * f i.succ : K[X]) : K⟦X⟧)
  p * psIntegralZero (q * p⁻¹ ^ 2)

private lemma wronskianHatSeq_coe_solves_ode {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin r) :
    (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).wronskian
        ![((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧),
          ((wronskianHatSeq u i : K[X]) : K⟦X⟧)] =
      (((if _ : i.val = 0 then 1 else wronskianSeq u ⟨i.val - 1, by omega⟩) *
          wronskianSeq u i.succ : K[X]) : K⟦X⟧) ∧
      PowerSeries.constantCoeff ((wronskianHatSeq u i : K[X]) : K⟦X⟧) = 0 := by
  constructor
  · have hid := wronskian_pair_wronskianSeq_hat u i
    have hmap := Derivation.map_wronskian (Polynomial.derivative' : Derivation K K[X] K[X])
      (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧)
      (Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧)
      (fun a ↦ (PowerSeries.derivative_coe a).symm)
      ![wronskianSeq u i.castSucc, wronskianHatSeq u i]
    have hfun : ((Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧) ∘
          ![wronskianSeq u i.castSucc, wronskianHatSeq u i]) =
        ![((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧),
          ((wronskianHatSeq u i : K[X]) : K⟦X⟧)] := by
      ext1 j; fin_cases j <;> rfl
    rw [hfun] at hmap
    rw [← hmap, congrArg (Polynomial.coeToPowerSeries.ringHom : K[X] →+* K⟦X⟧) hid]
    rfl
  · rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      wronskianHatSeq_eval_zero hu i]

/-- On `wronskianSeq u` (`u ∈ NormalizedCollectionSet K r`), the unique formal power-series
solution to `Wr(f_i, h) = f_{i-1} f_{i+1}` (`h(0) = 0`) equals the polynomial
`wronskianHatSeq u i`. -/
theorem wronskianHatSeq_eq_unique_powerSeries_ode {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {u : Fin (r + 1) → PolyDegLE K r} {c : Fin (r + 1) → Kˣ}
    (hu : IsNormalizedCollection u c) (i : Fin r) :
    ∀ h : K⟦X⟧,
      (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).wronskian
          ![((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧), h] =
        (((if _ : i.val = 0 then 1 else wronskianSeq u ⟨i.val - 1, by omega⟩) *
            wronskianSeq u i.succ : K[X]) : K⟦X⟧) →
      PowerSeries.constantCoeff h = 0 →
      h = (wronskianHatSeq u i : K⟦X⟧) := by
  intro h hh_ode hh0
  have hp : PowerSeries.constantCoeff ((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact wronskianSeq_eval_zero_ne_zero hu i.castSucc
  obtain ⟨_, _, huniq⟩ := existsUnique_powerSeries_wronskian_ode
    ((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧)
    (((if _ : i.val = 0 then 1 else wronskianSeq u ⟨i.val - 1, by omega⟩) *
        wronskianSeq u i.succ : K[X]) : K⟦X⟧) hp
  exact (huniq h ⟨hh_ode, hh0⟩).trans
    (huniq (wronskianHatSeq u i : K⟦X⟧) (wronskianHatSeq_coe_solves_ode hu i)).symm

/-- Repaired action $A_i(a)$ on `W_{r+1}` in $K\llbracket x\rrbracket$ (`L698–705`, with
unmodified `f_{i+1}` instead of `a f_{i+1}`). -/
noncomputable def bzWronskianSeriesOp {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (i : Fin r) (a : Kˣ) (f : Fin (r + 1) → K[X]) (k : Fin (r + 1)) : K⟦X⟧ :=
  if k = i.castSucc then
    PowerSeries.C ((a⁻¹ : Kˣ) : K) * (f i.castSucc : K[X]) + wronskianSeriesHat f i
  else (f k : K⟦X⟧)

/-- **Repaired Theorem (§3.5, `L707–710`)**: for every normalized collection `u`,
`Wr(A_i(a) u) = A_i(a) Wr(u)` in `K⟦X⟧` (and in `K[X]` via `wronskianHatSeq`). -/
theorem wronskianSeq_bzOpVec_eq_bzWronskianSeriesOp {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (i : Fin r) (a : Kˣ) {u : Fin (r + 1) → PolyDegLE K r}
    (hu : u ∈ NormalizedCollectionSet K r) (k : Fin (r + 1)) :
    ((wronskianSeq (bzOpVec i a u) k : K[X]) : K⟦X⟧) =
      bzWronskianSeriesOp i a (wronskianSeq u) k := by
  rcases hu with ⟨c, huc⟩
  rw [bzOpVec_wronskianSeq i a u k, bzWronskianSeriesOp]
  by_cases hlt : k < i.castSucc
  · have hne : k ≠ i.castSucc := ne_of_lt hlt
    simp [hlt, hne]
  · rw [ite_eq_right hlt]
    by_cases heq : k = i.castSucc
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_C]
      congr 1
      dsimp only [wronskianSeriesHat]
      have hp : PowerSeries.constantCoeff ((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧) ≠ 0 := by
        rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        exact wronskianSeq_eval_zero_ne_zero huc i.castSucc
      let p : K⟦X⟧ := ((wronskianSeq u i.castSucc : K[X]) : K⟦X⟧)
      let fPrev : K[X] := if _ : i.val = 0 then 1 else wronskianSeq u ⟨i.val - 1, by omega⟩
      let q : K⟦X⟧ := ((fPrev * wronskianSeq u i.succ : K[X]) : K⟦X⟧)
      let I := psIntegralZero (q * p⁻¹ ^ 2)
      have hmul : p * p⁻¹ = 1 := by
        rw [← PowerSeries.invOfUnit_eq p hp]
        exact PowerSeries.mul_invOfUnit p (Units.mk0 _ hp) rfl
      have hd_mul : PowerSeries.derivative (p * I) =
          p * (q * p⁻¹ ^ 2) + I * PowerSeries.derivative p := by
        rw [PowerSeries.derivative.leibniz p I, smul_eq_mul, smul_eq_mul,
          derivative_psIntegralZero, mul_comm I]
      have hps_sol :
          (PowerSeries.derivative : Derivation K K⟦X⟧ K⟦X⟧).wronskian ![p, p * I] = q ∧
            PowerSeries.constantCoeff (p * I) = 0 := by
        refine ⟨?_, by rw [map_mul, constantCoeff_psIntegralZero, mul_zero]⟩
        rw [Derivation.wronskian_pair, hd_mul]
        calc
          p * (p * (q * p⁻¹ ^ 2) + I * PowerSeries.derivative p) -
              (p * I) * PowerSeries.derivative p
            = q * (p * p⁻¹) ^ 2 := by ring
          _ = q := by rw [hmul, one_pow, mul_one]
      exact (wronskianHatSeq_eq_unique_powerSeries_ode huc i _ hps_sol.1 hps_sol.2).symm
    · simp [heq]

/-- **Section 3.6 Examples (`L716–740`, repaired)**: explicit vectors and Wronskians for
`A₂(a) u` and `A₁(b) A₂(a) u` on `u = stdNormalizedCollection K r` (`r ≥ 2`). -/
theorem bzOpVec_std_examples {K : Type*} [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r)
    (a b : Kˣ) :
    let u := stdNormalizedCollection K r
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let v1 := bzOpVec i1 a u
    let v2 := bzOpVec i0 b v1
    ((v1 ⟨0, by omega⟩ : K[X]) = 1 ∧
      (v1 ⟨1, by omega⟩ : K[X]) = Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
        Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 ∧
      (v1 ⟨2, by omega⟩ : K[X]) = Polynomial.C ((a : K) * 2⁻¹) * Polynomial.X ^ 2) ∧
    (wronskianSeq v1 ⟨0, by omega⟩ = 1 ∧
      wronskianSeq v1 ⟨1, by omega⟩ = Polynomial.C ((a⁻¹ : Kˣ) : K) + Polynomial.X ∧
      wronskianSeq v1 ⟨2, by omega⟩ = 1) ∧
    ((v2 ⟨0, by omega⟩ : K[X]) = Polynomial.C ((b⁻¹ : Kˣ) : K) +
        Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
        Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 ∧
      (v2 ⟨1, by omega⟩ : K[X]) = Polynomial.C (b : K) *
        (Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
          Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2) ∧
      (v2 ⟨2, by omega⟩ : K[X]) = Polynomial.C ((a : K) * 2⁻¹) * Polynomial.X ^ 2) ∧
    (wronskianSeq v2 ⟨0, by omega⟩ = Polynomial.C ((b⁻¹ : Kˣ) : K) +
        Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
        Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 ∧
      wronskianSeq v2 ⟨1, by omega⟩ = Polynomial.C ((a⁻¹ : Kˣ) : K) + Polynomial.X ∧
      wronskianSeq v2 ⟨2, by omega⟩ = 1) := by
  intro u i0 i1 v1 v2
  have hu0 : (u ⟨0, by omega⟩ : K[X]) = 1 := by
    rw [coe_stdNormalizedCollection]; simp
  have hu1 : (u ⟨1, by omega⟩ : K[X]) = Polynomial.X := by
    rw [coe_stdNormalizedCollection, stdMonomial]; simp
  have hu2 : (u ⟨2, by omega⟩ : K[X]) = Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 := by
    rw [coe_stdNormalizedCollection, stdMonomial]; norm_num
  have hc0 : i0.castSucc = ⟨0, by omega⟩ := rfl
  have hs0 : i0.succ = ⟨1, by omega⟩ := rfl
  have hc1 : i1.castSucc = ⟨1, by omega⟩ := rfl
  have hs1 : i1.succ = ⟨2, by omega⟩ := rfl
  have hv1_0 : (v1 ⟨0, by omega⟩ : K[X]) = 1 := by
    change (bzOpVec i1 a u i0.castSucc : K[X]) = 1
    rw [bzOpVec_apply_of_ne i1 a u (Fin.ne_of_val_ne (by simp [i0, i1]))
      (Fin.ne_of_val_ne (by simp [i0, i1]))]
    exact hu0
  have hv1_1 : (v1 ⟨1, by omega⟩ : K[X]) = Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
      Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 := by
    rw [← hc1]
    change (bzOpVec i1 a u i1.castSucc : K[X]) = _
    rw [bzOpVec_apply_castSucc]
    simp [Algebra.smul_def, hc1, hs1, hu1, hu2]
  have hv1_2 : (v1 ⟨2, by omega⟩ : K[X]) = Polynomial.C ((a : K) * 2⁻¹) * Polynomial.X ^ 2 := by
    rw [← hs1]
    change (bzOpVec i1 a u i1.succ : K[X]) = _
    rw [bzOpVec_apply_succ, SetLike.val_smul, Polynomial.smul_eq_C_mul, hs1, hu2,
      ← mul_assoc, ← Polynomial.C_mul]
  have hw1_0 : wronskianSeq v1 ⟨0, by omega⟩ = 1 := by
    rw [wronskianSeq_def, ← Derivation.det_wronskianMatrix, Matrix.det_fin_one]
    exact hv1_0
  have hw1_1 : wronskianSeq v1 ⟨1, by omega⟩ = Polynomial.C ((a⁻¹ : Kˣ) : K) + Polynomial.X := by
    rw [wronskianSeq_def]
    have hpair : (fun j : Fin 2 ↦ (v1 ⟨j.val, by omega⟩ : K[X])) =
        ![1, Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
          Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2] := by
      ext1 j
      fin_cases j
      · exact hv1_0
      · exact hv1_1
    rw [hpair, Derivation.wronskian_pair, derivative'_eq_derivative, derivative'_eq_derivative,
      Polynomial.derivative_one, mul_zero, sub_zero, one_mul, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_C_mul_X_pow]
    push_cast
    norm_num
  have hw1_2 : wronskianSeq v1 ⟨2, by omega⟩ = 1 := by
    have heq := bzOpVec_wronskianSeq i1 a u ⟨2, by omega⟩
    have hnot1 : ¬ ((⟨2, by omega⟩ : Fin (r + 1)) < i1.castSucc) :=
      not_lt.mpr (Fin.le_def.mpr (by dsimp [i1]; omega))
    have hnot2 : (⟨2, by omega⟩ : Fin (r + 1)) ≠ i1.castSucc := Fin.ne_of_val_ne (by simp [i1])
    simp only [hnot1, hnot2, ↓reduceIte] at heq
    rw [heq, wronskianSeq_stdNormalizedCollection]
  have hv2_0 : (v2 ⟨0, by omega⟩ : K[X]) = Polynomial.C ((b⁻¹ : Kˣ) : K) +
      Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
      Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 := by
    rw [← hc0]
    change (bzOpVec i0 b v1 i0.castSucc : K[X]) = _
    rw [bzOpVec_apply_castSucc, Submodule.coe_add, SetLike.val_smul, Polynomial.smul_eq_C_mul,
      hc0, hs0, hv1_0, hv1_1, mul_one]
    ring
  have hv2_1 : (v2 ⟨1, by omega⟩ : K[X]) = Polynomial.C (b : K) *
      (Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
        Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2) := by
    rw [← hs0]
    change (bzOpVec i0 b v1 i0.succ : K[X]) = _
    rw [bzOpVec_apply_succ, SetLike.val_smul, Polynomial.smul_eq_C_mul, hs0, hv1_1]
  have hv2_2 : (v2 ⟨2, by omega⟩ : K[X]) = Polynomial.C ((a : K) * 2⁻¹) * Polynomial.X ^ 2 := by
    change (bzOpVec i0 b v1 ⟨2, by omega⟩ : K[X]) = _
    rw [bzOpVec_apply_of_ne i0 b v1 (Fin.ne_of_val_ne (by simp [i0]))
      (Fin.ne_of_val_ne (by simp [i0]))]
    exact hv1_2
  have hw2_0 : wronskianSeq v2 ⟨0, by omega⟩ =
      Polynomial.C ((b⁻¹ : Kˣ) : K) +
        Polynomial.C ((a⁻¹ : Kˣ) : K) * Polynomial.X +
        Polynomial.C ((2⁻¹ : K)) * Polynomial.X ^ 2 := by
    rw [wronskianSeq_def, ← Derivation.det_wronskianMatrix, Matrix.det_fin_one]
    exact hv2_0
  have hw2_1 : wronskianSeq v2 ⟨1, by omega⟩ = Polynomial.C ((a⁻¹ : Kˣ) : K) + Polynomial.X := by
    have heq := bzOpVec_wronskianSeq i0 b v1 ⟨1, by omega⟩
    have hnot1 : ¬ ((⟨1, by omega⟩ : Fin (r + 1)) < i0.castSucc) :=
      not_lt.mpr (Fin.le_def.mpr (by dsimp [i0]; omega))
    have hnot2 : (⟨1, by omega⟩ : Fin (r + 1)) ≠ i0.castSucc := Fin.ne_of_val_ne (by simp [i0])
    simp only [hnot1, hnot2, ↓reduceIte] at heq
    rw [heq]
    exact hw1_1
  have hw2_2 : wronskianSeq v2 ⟨2, by omega⟩ = 1 := by
    have heq := bzOpVec_wronskianSeq i0 b v1 ⟨2, by omega⟩
    have hnot1 : ¬ ((⟨2, by omega⟩ : Fin (r + 1)) < i0.castSucc) :=
      not_lt.mpr (Fin.le_def.mpr (by dsimp [i0]; omega))
    have hnot2 : (⟨2, by omega⟩ : Fin (r + 1)) ≠ i0.castSucc := Fin.ne_of_val_ne (by simp [i0])
    simp only [hnot1, hnot2, ↓reduceIte] at heq
    rw [heq]
    exact hw1_2
  exact ⟨⟨hv1_0, hv1_1, hv1_2⟩, ⟨hw1_0, hw1_1, hw1_2⟩,
    ⟨hv2_0, hv2_1, hv2_2⟩, ⟨hw2_0, hw2_1, hw2_2⟩⟩

end PowerSeriesEvolution

/-! ### 4. Wronskian Coordinates Along Long Products (§13, L3402–3452) -/

section LongProductWronskians

/-- A tuple `v : Fin n → PolyDegLE K (n - 1)` over a characteristic-zero field `K` is a
**normalized tuple** if each `v i` vanishes to Taylor order `< i` with `(v i).taylorCoeff i ≠ 0`
(§13, `L3404–3416`). -/
structure IsNormalizedTuple {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (v : Fin n → PolyDegLE K (n - 1)) : Prop where
  /-- Vanishing order and nonvanishing diagonal Taylor coefficient condition on `v`. -/
  normalized : ∀ i : Fin n,
    (∀ k : ℕ, k < i.val → (v i).taylorCoeff k = 0) ∧ (v i).taylorCoeff i.val ≠ 0

/-- **Section 13.1 (`L3417–3426`)**: for `n ≥ 1`, any reduced decomposition `u : RedDecomp n`,
parameters `a : ℕ → K` and `b c : ℕ → Kˣ`, and any normalized tuple `v`, applying `A(a)` to
the reversed vector `(v_n, ..., v_1)` yields a normalized collection with nonzero leading Taylor
coefficients `d_i ∈ Kˣ`. -/
theorem longProductReversedVec_mem_normalizedCollectionSet {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (u : RedDecomp n) (a : ℕ → K) (b c : ℕ → Kˣ)
    {v : Fin n → PolyDegLE K (n - 1)} (hv : IsNormalizedTuple v) :
    let w : Fin n → PolyDegLE K (n - 1) :=
      matMulVec
        ((longProductGL n u.1 a b c u.1.length * antiDiagPermGL n K : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) v
    ∀ i : Fin n,
      (∀ k : ℕ, k < i.val → (w i).taylorCoeff k = 0) ∧ (w i).taylorCoeff i.val ≠ 0 := by
  intro w i
  have hmem : longProductGL n u.1 a b c u.1.length ∈ cUpperBorel n K :=
    longProduct_mem_cUpperBorel n u a b c
  have hU := (mul_antiDiagPermGL_mem_upperTriangular_iff n).mpr hmem
  set g := longProductGL n u.1 a b c u.1.length * antiDiagPermGL n K
  have hM : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp hU
  have hdet : IsUnit (g : Matrix (Fin n) (Fin n) K).det :=
    isUnit_iff_exists_inv.mpr ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  have hdet_prod : (∏ j : Fin n, (g : Matrix (Fin n) (Fin n) K) j j) ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular hM]
    exact hdet.ne_zero
  have hdiag : ∀ j : Fin n, (g : Matrix (Fin n) (Fin n) K) j j ≠ 0 := fun j hj ↦
    hdet_prod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · dsimp only [w]
    rw [matMulVec_apply, PolyDegLE.taylorCoeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [PolyDegLE.taylorCoeff_smul]
    rcases lt_or_ge j i with hji | hij
    · rw [hM hji, zero_mul]
    · rw [(hv.normalized j).1 k (lt_of_lt_of_le hk hij), mul_zero]
  · dsimp only [w]
    rw [matMulVec_apply, PolyDegLE.taylorCoeff_sum, Finset.sum_eq_single i]
    · rw [PolyDegLE.taylorCoeff_smul]
      exact mul_ne_zero (hdiag i) (hv.normalized i).2
    · intro j _ hji
      rw [PolyDegLE.taylorCoeff_smul]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · rw [hM hlt, zero_mul]
      · exact absurd rfl hji
      · rw [(hv.normalized j).1 i.val hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Truncated permutation-corrected polynomial vector at step `k` in Section 13.2 (`L3428–3438`,
using the repaired left permutation $\sigma_k = w_0(n) w_k^{-1}$). -/
noncomputable def wronskianStepVec {K : Type*} [CommRing K] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → K) (b c : ℕ → Kˣ) (v : Fin n → PolyDegLE K (n - 1)) (k : ℕ) :
    Fin n → PolyDegLE K (n - 1) :=
  let σ := Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹
  matMulVec
    ((TauCeti.permutationGL (k := K) σ * longProductGL n u.1 a b c k * antiDiagPermGL n K :
      GL (Fin n) K) : Matrix (Fin n) (Fin n) K) v

/-- The $m$-th Wronskian coordinate $w_m(x) = \mathrm{Wr}(v_{0,k}, \dots, v_{m,k})$ at step `k`
in Section 13.2 (`L3444–3447`, repairing `ι(w_k)` to `ι(w_0(n) w_k⁻¹)`). -/
noncomputable def wronskianCoord {K : Type*} [CommRing K] (n : ℕ) (u : RedDecomp n)
    (a : ℕ → K) (b c : ℕ → Kˣ) (v : Fin n → PolyDegLE K (n - 1)) (k : ℕ) (m : Fin n) : K[X] :=
  (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
    (fun j : Fin (m.val + 1) ↦
      (wronskianStepVec n u a b c v k ⟨j.val, by omega⟩ : K[X]))

/-- **Repaired Section 13.2 Theorem (`L3428–3451`)**: for every `n ≥ 1`, every reduced
decomposition `u : RedDecomp n`, every truncation step `k ≥ 0`, every normalized initial tuple
`v`, and every `m : Fin n`, the permutation-corrected vector `wronskianStepVec` is normalized and
each Wronskian coordinate `wronskianCoord n u a b c v k m` satisfies `w_m(0) ≠ 0`. -/
theorem wronskianCoord_eval_zero_ne_zero {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (u : RedDecomp n) (a : ℕ → K) (b c : ℕ → Kˣ) (v : Fin n → PolyDegLE K (n - 1))
    (hv : IsNormalizedTuple v) (k : ℕ) (m : Fin n) :
    (wronskianCoord n u a b c v k m).eval 0 ≠ 0 := by
  let σ := Fin.revPerm * ((TauCeti.permCoxeterSystem n).wordProd (u.1.take k))⁻¹
  have hmem : TauCeti.permutationGL (k := K) σ * longProductGL n u.1 a b c k ∈
      cUpperBorel n K :=
    perm_mul_longProductGL_mem_cUpperBorel n u a b c k
  have hU := (mul_antiDiagPermGL_mem_upperTriangular_iff n).mpr hmem
  set g := TauCeti.permutationGL (k := K) σ * longProductGL n u.1 a b c k * antiDiagPermGL n K
  have hM : (g : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp hU
  have hdet : IsUnit (g : Matrix (Fin n) (Fin n) K).det :=
    isUnit_iff_exists_inv.mpr ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  have hdet_prod : (∏ j : Fin n, (g : Matrix (Fin n) (Fin n) K) j j) ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular hM]
    exact hdet.ne_zero
  have hdiag : ∀ j : Fin n, (g : Matrix (Fin n) (Fin n) K) j j ≠ 0 := fun j hj ↦
    hdet_prod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hw_norm : ∀ i : Fin n,
      (∀ t : ℕ, t < i.val → (wronskianStepVec n u a b c v k i).taylorCoeff t = 0) ∧
      (wronskianStepVec n u a b c v k i).taylorCoeff i.val ≠ 0 := by
    intro i
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [wronskianStepVec, matMulVec_apply, PolyDegLE.taylorCoeff_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PolyDegLE.taylorCoeff_smul]
      rcases lt_or_ge j i with hji | hij
      · rw [hM hji, zero_mul]
      · rw [(hv.normalized j).1 t (lt_of_lt_of_le ht hij), mul_zero]
    · rw [wronskianStepVec, matMulVec_apply, PolyDegLE.taylorCoeff_sum, Finset.sum_eq_single i]
      · rw [PolyDegLE.taylorCoeff_smul]
        exact mul_ne_zero (hdiag i) (hv.normalized i).2
      · intro j _ hji
        rw [PolyDegLE.taylorCoeff_smul]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · rw [hM hlt, zero_mul]
        · exact absurd rfl hji
        · rw [(hv.normalized j).1 i.val hgt, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  rw [wronskianCoord, ← Derivation.det_wronskianMatrix]
  change evalZeroHom K ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (m.val + 1) ↦
      (wronskianStepVec n u a b c v k ⟨j.val, by omega⟩ : K[X]))).det ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  set M := ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskianMatrix
    (fun j : Fin (m.val + 1) ↦
      (wronskianStepVec n u a b c v k ⟨j.val, by omega⟩ : K[X]))).map (evalZeroHom K)
  have hM_entry : ∀ p q : Fin (m.val + 1),
      M p q = (wronskianStepVec n u a b c v k ⟨q.val, by omega⟩).taylorCoeff p.val := by
    intro p q
    simp [M, Derivation.wronskianMatrix_apply, evalZeroHom_iterate_derivative]
  have hlow : M.IsLowerTriangular := by
    intro p q hpq
    rw [hM_entry]
    exact (hw_norm ⟨q.val, by omega⟩).1 p.val hpq
  rw [Matrix.det_of_isLowerTriangular M hlow, Finset.prod_ne_zero_iff]
  intro j _
  rw [hM_entry]
  exact (hw_norm ⟨j.val, by omega⟩).2

end LongProductWronskians

end Papers.arxiv_2601_18039
