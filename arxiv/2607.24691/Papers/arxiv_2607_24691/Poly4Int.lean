module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24691.HarmonicRepr
public import Papers.arxiv_2607_24691.PolynomialReduction
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Pure-Integer Sparse Four-Variable Polynomial Reflection (`Poly4Int`)

Computable integer sparse-polynomial arithmetic in four variables (`Poly4Int`) and three variables
over `Poly4Int` (`Poly34Int`) using bottom-up merge sort (`merge` / `mergeAll`) for `O(log n)`
kernel reduction depth under `decide`, together with exact homomorphism bridges to
`MvPolynomial (Fin 4) ℚ`, `MvPolynomial (Fin 4) ℝ`, `uhPoly`, `qhPoly`, and scaled harmonic
representation matrices `THarmInt4`.

## Main declarations

* `Papers.arxiv_2607_24691.Poly4Int`, `toMvPoly4IntQ`, `toMvPoly4IntR`:
  integer sparse four-variable polynomials and their interpretations into `ℚ[q₀..q₃]` and
  `ℝ[q₀..q₃]`.
* `Papers.arxiv_2607_24691.Poly4Int.merge`, `Poly4Int.mergeAll`, `Poly4Int.normalize`,
  `Poly4Int.add`, `Poly4Int.scale`, `Poly4Int.sub`, `Poly4Int.mul`, `Poly4Int.pow`:
  balanced merge-based integer polynomial operations with exact `toMvPoly4IntQ` bridge theorems.
* `Papers.arxiv_2607_24691.normSqInt4`, `quatRotInt4`, `uhInt4`, `qhInt4`:
  computable integer polynomials matching `normSq`, `quatRotPoly`, `uhPoly`, and `qhPoly`.
* `Papers.arxiv_2607_24691.THarmInt4`, `toMvPoly4IntQ_THarmInt4`:
  integer-scaled harmonic representation polynomials satisfying
  `toMvPoly4IntQ (THarmInt4 ℓ i j) = C (apolarInner3 (hBasisList ℓ i) _) * THarmRat ℓ i j`.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 6.1 & Section 6.4: clearing denominators
    to exact integer polynomial identities for coefficient-by-coefficient verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix

/-! ### 1. Pure-Integer Four-Variable Sparse Polynomials (`Poly4Int`) -/

/-- Computable sparse integer polynomial in four variables `q₀, q₁, q₂, q₃`. -/
abbrev Poly4Int := List (Exp4 × ℤ)

/-- Lexicographical comparison on `Exp4` exponent quadruples. -/
@[expose] def exp4IntLt (a b : Exp4) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2 < b.2.2.2)

/-- Structurally recursive fuel-bounded linear merge of two `Poly4Int` lists, combining equal
exponents and dropping zeros. -/
@[expose] def Poly4Int.mergeAux : ℕ → Poly4Int → Poly4Int → Poly4Int
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, (e₁, c₁) :: p, (e₂, c₂) :: q =>
    if e₁ = e₂ then
      let s := c₁ + c₂
      if s = 0 then Poly4Int.mergeAux n p q else (e₁, s) :: Poly4Int.mergeAux n p q
    else if exp4IntLt e₁ e₂ then
      (e₁, c₁) :: Poly4Int.mergeAux n p ((e₂, c₂) :: q)
    else
      (e₂, c₂) :: Poly4Int.mergeAux n ((e₁, c₁) :: p) q

/-- Linear sorted merge of two `Poly4Int` lists, combining equal exponents and dropping zeros. -/
@[expose] def Poly4Int.merge (p q : Poly4Int) : Poly4Int :=
  Poly4Int.mergeAux (p.length + q.length) p q

/-- One round of pairwise merging on a list of `Poly4Int` polynomials. -/
@[expose] def Poly4Int.mergePairs : List Poly4Int → List Poly4Int
  | [] => []
  | [p] => [p]
  | p :: q :: rest => Poly4Int.merge p q :: Poly4Int.mergePairs rest

/-- Bounded-fuel balanced tree merge of a list of `Poly4Int` polynomials (`O(log n)` depth). -/
@[expose] def Poly4Int.mergeAllAux : ℕ → List Poly4Int → Poly4Int
  | 0, L => L.foldr Poly4Int.merge []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, L => Poly4Int.mergeAllAux n (Poly4Int.mergePairs L)

/-- Balanced tree sum of a list of sorted `Poly4Int` polynomials. -/
@[expose] def Poly4Int.mergeAll (L : List Poly4Int) : Poly4Int :=
  Poly4Int.mergeAllAux L.length L

/-- Normalize a `Poly4Int` by bottom-up merge sort, combining like terms and removing zeros. -/
@[expose] def Poly4Int.normalize (p : Poly4Int) : Poly4Int :=
  Poly4Int.mergeAll (p.map fun t ↦ if t.2 = 0 then [] else [t])

/-- Normalized sum of two `Poly4Int` polynomials. -/
@[expose] def Poly4Int.add (p q : Poly4Int) : Poly4Int :=
  Poly4Int.merge (Poly4Int.normalize p) (Poly4Int.normalize q)

/-- Integer scalar multiplication on `Poly4Int` (preserves sorted order). -/
@[expose] def Poly4Int.scale (c : ℤ) (p : Poly4Int) : Poly4Int :=
  if c = 0 then [] else p.map fun t ↦ (t.1, c * t.2)

/-- Normalized difference `p - q` on `Poly4Int`. -/
@[expose] def Poly4Int.sub (p q : Poly4Int) : Poly4Int :=
  Poly4Int.add p (Poly4Int.scale (-1) q)

/-- Normalized product of two `Poly4Int` polynomials using translation-invariance of `exp4IntLt`
and balanced tree merging (`O(log |p|)` depth). -/
@[expose] def Poly4Int.mul (p q : Poly4Int) : Poly4Int :=
  let q' := Poly4Int.normalize q
  Poly4Int.mergeAll <| p.map fun t₁ ↦
    if t₁.2 = 0 then []
    else q'.map fun t₂ ↦
      ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2.1 + t₂.1.2.2.1,
        t₁.1.2.2.2 + t₂.1.2.2.2), t₁.2 * t₂.2)

/-- Natural power on `Poly4Int`. -/
@[expose] def Poly4Int.pow (p : Poly4Int) : ℕ → Poly4Int
  | 0 => [((0, 0, 0, 0), 1)]
  | n + 1 => Poly4Int.mul p (Poly4Int.pow p n)

/-- Interpret `Poly4Int` as a polynomial in `MvPolynomial (Fin 4) ℚ`. -/
noncomputable def toMvPoly4IntQ (p : Poly4Int) : MvPolynomial (Fin 4) ℚ :=
  (p.map fun t ↦ MvPolynomial.monomial (mon4 t.1) (t.2 : ℚ)).sum

/-- Interpret `Poly4Int` as a polynomial in `MvPolynomial (Fin 4) ℝ`. -/
noncomputable def toMvPoly4IntR (p : Poly4Int) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ p)

theorem toMvPoly4IntQ_def (p : Poly4Int) :
    toMvPoly4IntQ p = (p.map fun t ↦ MvPolynomial.monomial (mon4 t.1) (t.2 : ℚ)).sum := by
  rw [toMvPoly4IntQ]

theorem toMvPoly4IntR_def (p : Poly4Int) :
    toMvPoly4IntR p = MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ p) := by
  rw [toMvPoly4IntR]

@[simp] theorem toMvPoly4IntQ_nil : toMvPoly4IntQ [] = 0 := by
  rw [toMvPoly4IntQ_def]; rfl

@[simp] theorem toMvPoly4IntQ_cons (t : Exp4 × ℤ) (p : Poly4Int) :
    toMvPoly4IntQ (t :: p) = MvPolynomial.monomial (mon4 t.1) (t.2 : ℚ) + toMvPoly4IntQ p := by
  rw [toMvPoly4IntQ_def, toMvPoly4IntQ_def]; rfl

private lemma toMvPoly4IntQ_append (p q : Poly4Int) :
    toMvPoly4IntQ (p ++ q) = toMvPoly4IntQ p + toMvPoly4IntQ q := by
  rw [toMvPoly4IntQ_def, toMvPoly4IntQ_def, toMvPoly4IntQ_def, List.map_append, List.sum_append]

private lemma toMvPoly4IntQ_mergeAux (n : ℕ) (p q : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.mergeAux n p q) = toMvPoly4IntQ p + toMvPoly4IntQ q := by
  induction n generalizing p q with
  | zero => exact toMvPoly4IntQ_append p q
  | succ n ih =>
    cases p with
    | nil => simp [Poly4Int.mergeAux]
    | cons t₁ p =>
      cases q with
      | nil => simp [Poly4Int.mergeAux]
      | cons t₂ q =>
        rcases t₁ with ⟨e₁, c₁⟩
        rcases t₂ with ⟨e₂, c₂⟩
        simp only [Poly4Int.mergeAux]
        by_cases he : e₁ = e₂
        · subst he
          simp only [↓reduceIte]
          by_cases hs : c₁ + c₂ = 0
          · simp only [hs, ↓reduceIte, ih, toMvPoly4IntQ_cons]
            have hsum : MvPolynomial.monomial (mon4 e₁) (c₁ : ℚ) +
                MvPolynomial.monomial (mon4 e₁) (c₂ : ℚ) = 0 := by
              rw [← map_add, show (c₁ : ℚ) + (c₂ : ℚ) = ((c₁ + c₂ : ℤ) : ℚ) by push_cast; ring, hs,
                Int.cast_zero, map_zero]
            linear_combination -hsum
          · simp only [hs, ↓reduceIte, toMvPoly4IntQ_cons, ih]
            rw [show ((c₁ + c₂ : ℤ) : ℚ) = (c₁ : ℚ) + (c₂ : ℚ) by push_cast; ring, map_add]
            ring
        · simp only [he, ↓reduceIte]
          split_ifs
          · rw [toMvPoly4IntQ_cons, ih, toMvPoly4IntQ_cons, toMvPoly4IntQ_cons]; ring
          · rw [toMvPoly4IntQ_cons, ih, toMvPoly4IntQ_cons, toMvPoly4IntQ_cons]; ring

theorem toMvPoly4IntQ_merge (p q : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.merge p q) = toMvPoly4IntQ p + toMvPoly4IntQ q :=
  toMvPoly4IntQ_mergeAux (p.length + q.length) p q

private lemma toMvPoly4IntQ_mergePairs (L : List Poly4Int) :
    ((Poly4Int.mergePairs L).map toMvPoly4IntQ).sum = (L.map toMvPoly4IntQ).sum := by
  induction L using Poly4Int.mergePairs.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q rest ih =>
    simp only [Poly4Int.mergePairs, List.map_cons, List.sum_cons, toMvPoly4IntQ_merge, ih,
      add_assoc]

private lemma toMvPoly4IntQ_mergeAllAux (n : ℕ) (L : List Poly4Int) :
    toMvPoly4IntQ (Poly4Int.mergeAllAux n L) = (L.map toMvPoly4IntQ).sum := by
  induction n generalizing L with
  | zero =>
    simp only [Poly4Int.mergeAllAux]
    induction L with
    | nil => simp
    | cons p L ih => rw [List.foldr_cons, toMvPoly4IntQ_merge, ih, List.map_cons, List.sum_cons]
  | succ n ih =>
    cases L with
    | nil => simp [Poly4Int.mergeAllAux]
    | cons p rest =>
      cases rest with
      | nil => simp [Poly4Int.mergeAllAux]
      | cons q rest' =>
        change toMvPoly4IntQ (Poly4Int.mergeAllAux n (Poly4Int.mergePairs (p :: q :: rest'))) = _
        rw [ih, toMvPoly4IntQ_mergePairs]

theorem toMvPoly4IntQ_mergeAll (L : List Poly4Int) :
    toMvPoly4IntQ (Poly4Int.mergeAll L) = (L.map toMvPoly4IntQ).sum :=
  toMvPoly4IntQ_mergeAllAux L.length L

theorem toMvPoly4IntQ_normalize (p : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.normalize p) = toMvPoly4IntQ p := by
  rw [Poly4Int.normalize, toMvPoly4IntQ_mergeAll, List.map_map]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, toMvPoly4IntQ_cons, ih]
    dsimp only [Function.comp_apply]
    split_ifs with hc
    · simp [hc]
    · simp

theorem toMvPoly4IntQ_eq_of_normalize_eq {p q : Poly4Int}
    (h : Poly4Int.normalize p = Poly4Int.normalize q) :
    toMvPoly4IntQ p = toMvPoly4IntQ q := by
  rw [← toMvPoly4IntQ_normalize p, ← toMvPoly4IntQ_normalize q, h]

theorem toMvPoly4IntQ_add (p q : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.add p q) = toMvPoly4IntQ p + toMvPoly4IntQ q := by
  rw [Poly4Int.add, toMvPoly4IntQ_merge, toMvPoly4IntQ_normalize, toMvPoly4IntQ_normalize]

theorem toMvPoly4IntQ_scale (c : ℤ) (p : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.scale c p) = MvPolynomial.C (c : ℚ) * toMvPoly4IntQ p := by
  simp only [Poly4Int.scale]
  split_ifs with hc
  · simp [hc]
  · induction p with
    | nil => simp
    | cons t p ih =>
      rw [List.map_cons, toMvPoly4IntQ_cons, toMvPoly4IntQ_cons, ih, mul_add]
      congr 1
      rw [MvPolynomial.C_mul_monomial, Int.cast_mul]

theorem toMvPoly4IntQ_sub (p q : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.sub p q) = toMvPoly4IntQ p - toMvPoly4IntQ q := by
  rw [Poly4Int.sub, toMvPoly4IntQ_add, toMvPoly4IntQ_scale]
  simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]
  ring

theorem toMvPoly4IntQ_mul (p q : Poly4Int) :
    toMvPoly4IntQ (Poly4Int.mul p q) = toMvPoly4IntQ p * toMvPoly4IntQ q := by
  rw [Poly4Int.mul, toMvPoly4IntQ_mergeAll, List.map_map]
  have hrow (t₁ : Exp4 × ℤ) (L : Poly4Int) :
      toMvPoly4IntQ (L.map fun t₂ ↦
        ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2.1 + t₂.1.2.2.1,
          t₁.1.2.2.2 + t₂.1.2.2.2), t₁.2 * t₂.2)) =
        MvPolynomial.monomial (mon4 t₁.1) (t₁.2 : ℚ) * toMvPoly4IntQ L := by
    induction L with
    | nil => simp
    | cons t₂ L ih =>
      rw [List.map_cons, toMvPoly4IntQ_cons, toMvPoly4IntQ_cons, ih, mul_add,
        MvPolynomial.monomial_mul_monomial, mon4_add, Int.cast_mul]
  induction p with
  | nil => simp
  | cons t₁ p ih =>
    rw [List.map_cons, List.sum_cons, ih, toMvPoly4IntQ_cons, add_mul]
    congr 1
    dsimp only [Function.comp_apply]
    split_ifs with hc
    · simp [hc]
    · rw [hrow, toMvPoly4IntQ_normalize]

theorem toMvPoly4IntQ_unit :
    toMvPoly4IntQ [((0, 0, 0, 0), (1 : ℤ))] = 1 := by
  rw [toMvPoly4IntQ_cons, toMvPoly4IntQ_nil, add_zero]
  have h0 : mon4 (0, 0, 0, 0) = 0 := by ext k; fin_cases k <;> simp
  rw [h0, MvPolynomial.monomial_zero', Int.cast_one, map_one]

theorem toMvPoly4IntQ_pow (p : Poly4Int) (n : ℕ) :
    toMvPoly4IntQ (Poly4Int.pow p n) = toMvPoly4IntQ p ^ n := by
  induction n with
  | zero => exact toMvPoly4IntQ_unit
  | succ n ih => rw [Poly4Int.pow, toMvPoly4IntQ_mul, ih, pow_succ']

/-! ### 2. Computable Integer Polynomials `|q|²`, `R(q)`, `U_h`, and `Q_h` -/

/-- Pure-integer sparse `Poly4Int` representation of `|q|² = q₀² + q₁² + q₂² + q₃²`. -/
@[expose] def normSqInt4 : Poly4Int :=
  [((0, 0, 0, 2), 1), ((0, 0, 2, 0), 1), ((0, 2, 0, 0), 1), ((2, 0, 0, 0), 1)]

/-- Pure-integer sparse `Poly4Int` representation of the Hamilton rotation matrix `R(q)`. -/
@[expose] def quatRotInt4 (i j : Fin 3) : Poly4Int :=
  Matrix.of
    ![![[((0, 0, 0, 2), -1), ((0, 0, 2, 0), -1), ((0, 2, 0, 0), 1), ((2, 0, 0, 0), 1)],
        [((0, 1, 1, 0), 2), ((1, 0, 0, 1), -2)],
        [((0, 1, 0, 1), 2), ((1, 0, 1, 0), 2)]],
      ![[((0, 1, 1, 0), 2), ((1, 0, 0, 1), 2)],
        [((0, 0, 0, 2), -1), ((0, 0, 2, 0), 1), ((0, 2, 0, 0), -1), ((2, 0, 0, 0), 1)],
        [((0, 0, 1, 1), 2), ((1, 1, 0, 0), -2)]],
      ![[((0, 1, 0, 1), 2), ((1, 0, 1, 0), -2)],
        [((0, 0, 1, 1), 2), ((1, 1, 0, 0), 2)],
        [((0, 0, 0, 2), 1), ((0, 0, 2, 0), -1), ((0, 2, 0, 0), -1), ((2, 0, 0, 0), 1)]]] i j

/-- Pure-integer sparse `Poly4Int` representation of `U_h(q)`. -/
@[expose] def uhInt4 : Poly4Int :=
  let w0 := Poly4Int.scale 2 (quatRotInt4 0 2)
  let w1 := Poly4Int.scale 2 (quatRotInt4 1 2)
  let w2 := Poly4Int.sub (Poly4Int.scale 2 (quatRotInt4 2 2)) (Poly4Int.scale 2 normSqInt4)
  let wSq := Poly4Int.add (Poly4Int.add (Poly4Int.mul w0 w0) (Poly4Int.mul w1 w1))
    (Poly4Int.mul w2 w2)
  let r02Sq := Poly4Int.mul (quatRotInt4 0 2) (quatRotInt4 0 2)
  let n4 := Poly4Int.mul normSqInt4 normSqInt4
  Poly4Int.sub (Poly4Int.sub wSq (Poly4Int.scale 4 r02Sq)) (Poly4Int.scale 4 n4)

/-- Pure-integer sparse `Poly4Int` representation of `Q_h(q)`. -/
@[expose] def qhInt4 : Poly4Int :=
  let w0 := Poly4Int.scale 2 (quatRotInt4 0 2)
  let w1 := Poly4Int.scale 2 (quatRotInt4 1 2)
  let w2 := Poly4Int.sub (Poly4Int.scale 2 (quatRotInt4 2 2)) (Poly4Int.scale 2 normSqInt4)
  let wSq := Poly4Int.add (Poly4Int.add (Poly4Int.mul w0 w0) (Poly4Int.mul w1 w1))
    (Poly4Int.mul w2 w2)
  let n4 := Poly4Int.mul normSqInt4 normSqInt4
  let n2 := Poly4Int.add (Poly4Int.mul (quatRotInt4 1 0) (quatRotInt4 1 0))
    (Poly4Int.mul (quatRotInt4 2 0) (quatRotInt4 2 0))
  let wd2 := Poly4Int.add (Poly4Int.add (Poly4Int.mul w0 (quatRotInt4 0 0))
      (Poly4Int.mul w1 (quatRotInt4 1 0))) (Poly4Int.mul w2 (quatRotInt4 2 0))
  let t1 := Poly4Int.mul (Poly4Int.sub wSq (Poly4Int.scale 4 n4)) n2
  let t2 := Poly4Int.add (Poly4Int.sub (Poly4Int.mul n4 (Poly4Int.mul w0 w0))
      (Poly4Int.scale 2 (Poly4Int.mul (Poly4Int.mul (quatRotInt4 0 0) w0) wd2)))
    (Poly4Int.mul wd2 wd2)
  Poly4Int.sub t1 t2

private lemma mon4_int_eq_prod (a b c d : ℕ) (r : ℚ) :
    MvPolynomial.monomial (mon4 (a, b, c, d)) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four,
    mon4_apply_zero, mon4_apply_one, mon4_apply_two, mon4_apply_three]
  ring

theorem toMvPoly4IntQ_normSqInt4 :
    toMvPoly4IntQ normSqInt4 = MvPolynomial.normSq (Fin 4) ℚ := by
  rw [normSqInt4, MvPolynomial.normSq_def, Fin.sum_univ_four]
  simp only [toMvPoly4IntQ_cons, toMvPoly4IntQ_nil, add_zero, Int.cast_one, mon4_int_eq_prod,
    map_one]
  ring

theorem toMvPoly4IntQ_quatRotInt4 (i j : Fin 3) :
    toMvPoly4IntQ (quatRotInt4 i j) = quatRotPoly i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, quatRotInt4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, toMvPoly4IntQ_cons, toMvPoly4IntQ_nil, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, mon4_int_eq_prod,
      quatRotPoly_zero_zero, quatRotPoly_zero_one, quatRotPoly_zero_two,
      quatRotPoly_one_zero, quatRotPoly_one_one, quatRotPoly_one_two,
      quatRotPoly_two_zero, quatRotPoly_two_one, quatRotPoly_two_two,
      map_ofNat, map_neg, map_one] <;>
    ring

private lemma quatRotPoly_eq_map_int_aux (i j : Fin 3) :
    quatRotPoly i j = MvPolynomial.map (Int.castRingHom ℚ) (quatRotPolyInt i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem toMvPoly4IntR_uhInt4 : toMvPoly4IntR uhInt4 = uhPoly := by
  have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
  have hrot (i j : Fin 3) :
      MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ (quatRotInt4 i j)) =
        MvPolynomial.map (Int.castRingHom ℝ) (quatRotPolyInt i j) := by
    rw [toMvPoly4IntQ_quatRotInt4, quatRotPoly_eq_map_int_aux, MvPolynomial.map_map, hcomp]
  have hnsq :
      MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ normSqInt4) =
        MvPolynomial.map (Int.castRingHom ℝ) normSqPolyInt := by
    rw [toMvPoly4IntQ_normSqInt4, normSqPolyInt_def, MvPolynomial.normSq_def]
    simp [map_sum, map_pow]
  rw [toMvPoly4IntR_def, uhPoly_def, uhPolyInt_def]
  simp only [uhInt4, toMvPoly4IntQ_sub, toMvPoly4IntQ_add, toMvPoly4IntQ_mul, toMvPoly4IntQ_scale,
    map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, hrot, hnsq]
  simp only [Int.cast_ofNat, map_ofNat]
  ring

theorem toMvPoly4IntR_qhInt4 : toMvPoly4IntR qhInt4 = qhPoly := by
  have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
  have hrot (i j : Fin 3) :
      MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ (quatRotInt4 i j)) =
        MvPolynomial.map (Int.castRingHom ℝ) (quatRotPolyInt i j) := by
    rw [toMvPoly4IntQ_quatRotInt4, quatRotPoly_eq_map_int_aux, MvPolynomial.map_map, hcomp]
  have hnsq :
      MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly4IntQ normSqInt4) =
        MvPolynomial.map (Int.castRingHom ℝ) normSqPolyInt := by
    rw [toMvPoly4IntQ_normSqInt4, normSqPolyInt_def, MvPolynomial.normSq_def]
    simp [map_sum, map_pow]
  rw [toMvPoly4IntR_def, qhPoly_def, qhPolyInt_def]
  simp only [qhInt4, toMvPoly4IntQ_sub, toMvPoly4IntQ_add, toMvPoly4IntQ_mul, toMvPoly4IntQ_scale,
    map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, hrot, hnsq]
  simp only [Int.cast_ofNat, map_ofNat]
  ring

/-! ### 3. Pure-Integer Three-Variable Bridge `Poly34Int` and `THarmInt4` -/

/-- Sparse three-variable polynomial with `Poly4Int` coefficients. -/
abbrev Poly34Int := List (Exp3 × Poly4Int)

/-- Lexicographical order on `Exp3` exponent triples. -/
@[expose] def exp3IntLt (a b : Exp3) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else decide (a.2.2 < b.2.2)

/-- Structurally recursive fuel-bounded linear merge of two `Poly34Int` lists, combining equal
`Exp3` exponents. -/
@[expose] def merge34IntAux : ℕ → Poly34Int → Poly34Int → Poly34Int
  | 0, P, Q => P ++ Q
  | _ + 1, [], Q => Q
  | _ + 1, P, [] => P
  | n + 1, (e₁, p₁) :: P, (e₂, p₂) :: Q =>
    if e₁ = e₂ then
      let s := Poly4Int.merge p₁ p₂
      if s.isEmpty then merge34IntAux n P Q else (e₁, s) :: merge34IntAux n P Q
    else if exp3IntLt e₁ e₂ then
      (e₁, p₁) :: merge34IntAux n P ((e₂, p₂) :: Q)
    else
      (e₂, p₂) :: merge34IntAux n ((e₁, p₁) :: P) Q

/-- Linear sorted merge of two `Poly34Int` lists, combining equal `Exp3` exponents. -/
@[expose] def merge34Int (P Q : Poly34Int) : Poly34Int :=
  merge34IntAux (P.length + Q.length) P Q

/-- One round of pairwise merging on `List Poly34Int`. -/
@[expose] def mergePairs34Int : List Poly34Int → List Poly34Int
  | [] => []
  | [P] => [P]
  | P :: Q :: rest => merge34Int P Q :: mergePairs34Int rest

/-- Bounded-fuel balanced tree merge of `List Poly34Int`. -/
@[expose] def mergeAll34IntAux : ℕ → List Poly34Int → Poly34Int
  | 0, L => L.foldr merge34Int []
  | _ + 1, [] => []
  | _ + 1, [P] => P
  | n + 1, L => mergeAll34IntAux n (mergePairs34Int L)

/-- Balanced tree merge of `List Poly34Int`. -/
@[expose] def mergeAll34Int (L : List Poly34Int) : Poly34Int :=
  mergeAll34IntAux L.length L

/-- Normalize a `Poly34Int` by bottom-up merge sort. -/
@[expose] def normPoly34Int (P : Poly34Int) : Poly34Int :=
  mergeAll34Int <| P.map fun t ↦
    let pn := Poly4Int.normalize t.2
    if pn.isEmpty then [] else [(t.1, pn)]

/-- Normalized product of two `Poly34Int` polynomials via balanced tree merge. -/
@[expose] def mulPoly34Int (P Q : Poly34Int) : Poly34Int :=
  let Q' := normPoly34Int Q
  mergeAll34Int <| P.map fun t₁ ↦
    Q'.map fun t₂ ↦
      ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2 + t₂.1.2.2), Poly4Int.mul t₁.2 t₂.2)

/-- Natural power of a `Poly34Int`. -/
@[expose] def powPoly34Int (P : Poly34Int) : ℕ → Poly34Int
  | 0 => [((0, 0, 0), [((0, 0, 0, 0), 1)])]
  | n + 1 => mulPoly34Int P (powPoly34Int P n)

/-- Integer scalar multiplication on `Poly34Int`. -/
@[expose] def scalePoly34Int (c : ℤ) (P : Poly34Int) : Poly34Int :=
  P.map fun t ↦ (t.1, Poly4Int.scale c t.2)

/-- Linear form `∑_j A_{k,j} x_j` in `Poly34Int` (already sorted by `exp3IntLt`). -/
@[expose] def linVar34Int (A : Matrix (Fin 3) (Fin 3) Poly4Int) (k : Fin 3) : Poly34Int :=
  [((0, 0, 1), A k 2), ((0, 1, 0), A k 1), ((1, 0, 0), A k 0)]

/-- Linear substitution `L(A x)` in `Poly34Int`. -/
@[expose] def linSubst34Int (A : Matrix (Fin 3) (Fin 3) Poly4Int) (L : Poly3) : Poly34Int :=
  mergeAll34Int <| L.map fun t ↦
    scalePoly34Int t.2 <|
      mulPoly34Int (powPoly34Int (linVar34Int A 0) t.1.1)
        (mulPoly34Int (powPoly34Int (linVar34Int A 1) t.1.2.1)
          (powPoly34Int (linVar34Int A 2) t.1.2.2))

/-- Integer apolar inner product pairing `L : Poly3` with `P : Poly34Int`. -/
@[expose] def apolarInner34Int (L : Poly3) (P : Poly34Int) : Poly4Int :=
  Poly4Int.mergeAll <| L.map fun t₁ ↦
    Poly4Int.mergeAll <| P.map fun t₂ ↦
      if t₁.1 = t₂.1 then
        Poly4Int.scale
          (((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℤ) * t₁.2)
          t₂.2
      else []

/-- Pure-integer scaled harmonic representation entry
`apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) * THarmRat ℓ i j` in `Poly4Int`. -/
@[expose] def THarmInt4 (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) : Poly4Int :=
  apolarInner34Int (hBasisList ℓ i) <|
    linSubst34Int (Matrix.of fun r c ↦ quatRotInt4 c r) (hBasisList ℓ j)

private noncomputable def toMvPoly34IntQ (P : Poly34Int) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin 4) ℚ) :=
  (P.map fun t ↦ MvPolynomial.monomial (mon3 t.1) (toMvPoly4IntQ t.2)).sum

private lemma toMvPoly34IntQ_nil : toMvPoly34IntQ [] = 0 := rfl

private lemma toMvPoly34IntQ_cons (t : Exp3 × Poly4Int) (P : Poly34Int) :
    toMvPoly34IntQ (t :: P) =
      MvPolynomial.monomial (mon3 t.1) (toMvPoly4IntQ t.2) + toMvPoly34IntQ P := rfl

private lemma toMvPoly34IntQ_append (P Q : Poly34Int) :
    toMvPoly34IntQ (P ++ Q) = toMvPoly34IntQ P + toMvPoly34IntQ Q := by
  simp only [toMvPoly34IntQ, List.map_append, List.sum_append]

private lemma toMvPoly34IntQ_mergeAux (n : ℕ) (P Q : Poly34Int) :
    toMvPoly34IntQ (merge34IntAux n P Q) = toMvPoly34IntQ P + toMvPoly34IntQ Q := by
  induction n generalizing P Q with
  | zero => exact toMvPoly34IntQ_append P Q
  | succ n ih =>
    cases P with
    | nil => simp [merge34IntAux, toMvPoly34IntQ_nil]
    | cons t₁ P =>
      cases Q with
      | nil => simp [merge34IntAux, toMvPoly34IntQ_nil]
      | cons t₂ Q =>
        rcases t₁ with ⟨e₁, p₁⟩
        rcases t₂ with ⟨e₂, p₂⟩
        simp only [merge34IntAux]
        by_cases he : e₁ = e₂
        · subst he
          simp only [↓reduceIte]
          by_cases hs : (Poly4Int.merge p₁ p₂).isEmpty = true
          · simp only [hs, ↓reduceIte, ih, toMvPoly34IntQ_cons]
            have hadd0 : toMvPoly4IntQ p₁ + toMvPoly4IntQ p₂ = 0 := by
              rw [← toMvPoly4IntQ_merge p₁ p₂, List.isEmpty_iff.mp hs, toMvPoly4IntQ_nil]
            have hsum : MvPolynomial.monomial (mon3 e₁) (toMvPoly4IntQ p₁) +
                MvPolynomial.monomial (mon3 e₁) (toMvPoly4IntQ p₂) = 0 := by
              rw [← map_add, hadd0, map_zero]
            linear_combination -hsum
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, toMvPoly34IntQ_cons, ih,
              toMvPoly4IntQ_merge, map_add]
            ring
        · simp only [he, ↓reduceIte]
          split_ifs
          · rw [toMvPoly34IntQ_cons, ih, toMvPoly34IntQ_cons, toMvPoly34IntQ_cons]; ring
          · rw [toMvPoly34IntQ_cons, ih, toMvPoly34IntQ_cons, toMvPoly34IntQ_cons]; ring

private lemma toMvPoly34IntQ_merge (P Q : Poly34Int) :
    toMvPoly34IntQ (merge34Int P Q) = toMvPoly34IntQ P + toMvPoly34IntQ Q :=
  toMvPoly34IntQ_mergeAux (P.length + Q.length) P Q

private lemma toMvPoly34IntQ_mergePairs (L : List Poly34Int) :
    ((mergePairs34Int L).map toMvPoly34IntQ).sum = (L.map toMvPoly34IntQ).sum := by
  induction L using mergePairs34Int.induct with
  | case1 => rfl
  | case2 P => rfl
  | case3 P Q rest ih =>
    simp only [mergePairs34Int, List.map_cons, List.sum_cons, toMvPoly34IntQ_merge, ih, add_assoc]

private lemma toMvPoly34IntQ_mergeAllAux (n : ℕ) (L : List Poly34Int) :
    toMvPoly34IntQ (mergeAll34IntAux n L) = (L.map toMvPoly34IntQ).sum := by
  induction n generalizing L with
  | zero =>
    simp only [mergeAll34IntAux]
    induction L with
    | nil => simp [toMvPoly34IntQ_nil]
    | cons P L ih => rw [List.foldr_cons, toMvPoly34IntQ_merge, ih, List.map_cons, List.sum_cons]
  | succ n ih =>
    cases L with
    | nil => simp [mergeAll34IntAux, toMvPoly34IntQ_nil]
    | cons P rest =>
      cases rest with
      | nil => simp [mergeAll34IntAux]
      | cons Q rest' =>
        change toMvPoly34IntQ (mergeAll34IntAux n (mergePairs34Int (P :: Q :: rest'))) = _
        rw [ih, toMvPoly34IntQ_mergePairs]

private lemma toMvPoly34IntQ_mergeAll (L : List Poly34Int) :
    toMvPoly34IntQ (mergeAll34Int L) = (L.map toMvPoly34IntQ).sum :=
  toMvPoly34IntQ_mergeAllAux L.length L

private lemma toMvPoly34IntQ_norm (P : Poly34Int) :
    toMvPoly34IntQ (normPoly34Int P) = toMvPoly34IntQ P := by
  rw [normPoly34Int, toMvPoly34IntQ_mergeAll, List.map_map]
  induction P with
  | nil => simp [toMvPoly34IntQ_nil]
  | cons t P ih =>
    rw [List.map_cons, List.sum_cons, toMvPoly34IntQ_cons, ih]
    dsimp only [Function.comp_apply]
    split_ifs with h
    · have hp0 : toMvPoly4IntQ t.2 = 0 := by
        rw [← toMvPoly4IntQ_normalize t.2, List.isEmpty_iff.mp h, toMvPoly4IntQ_nil]
      simp [hp0, toMvPoly34IntQ_nil]
    · simp [toMvPoly34IntQ_cons, toMvPoly34IntQ_nil, toMvPoly4IntQ_normalize]

private lemma toMvPoly34IntQ_mul (P Q : Poly34Int) :
    toMvPoly34IntQ (mulPoly34Int P Q) = toMvPoly34IntQ P * toMvPoly34IntQ Q := by
  rw [mulPoly34Int, toMvPoly34IntQ_mergeAll, List.map_map]
  have hrow (t₁ : Exp3 × Poly4Int) (L : Poly34Int) :
      toMvPoly34IntQ (L.map fun t₂ ↦
        ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2 + t₂.1.2.2), Poly4Int.mul t₁.2 t₂.2)) =
        MvPolynomial.monomial (mon3 t₁.1) (toMvPoly4IntQ t₁.2) * toMvPoly34IntQ L := by
    induction L with
    | nil => simp [toMvPoly34IntQ_nil]
    | cons t₂ L ih =>
      rw [List.map_cons, toMvPoly34IntQ_cons, toMvPoly34IntQ_cons, ih, mul_add,
        toMvPoly4IntQ_mul, MvPolynomial.monomial_mul_monomial, mon3_add]
  induction P with
  | nil => simp [toMvPoly34IntQ_nil]
  | cons t₁ P ih =>
    rw [List.map_cons, List.sum_cons, ih, toMvPoly34IntQ_cons, add_mul]
    congr 1
    dsimp only [Function.comp_apply]
    rw [hrow, toMvPoly34IntQ_norm]

private lemma toMvPoly34IntQ_pow (P : Poly34Int) (n : ℕ) :
    toMvPoly34IntQ (powPoly34Int P n) = toMvPoly34IntQ P ^ n := by
  induction n with
  | zero =>
    simp only [powPoly34Int, toMvPoly34IntQ_cons, toMvPoly34IntQ_nil, add_zero,
      toMvPoly4IntQ_unit, pow_zero]
    have h3 : mon3 (0, 0, 0) = 0 := by ext j; fin_cases j <;> simp
    rw [h3, MvPolynomial.monomial_zero', map_one]
  | succ n ih => rw [powPoly34Int, toMvPoly34IntQ_mul, ih, pow_succ']

private lemma toMvPoly34IntQ_scale (c : ℤ) (P : Poly34Int) :
    toMvPoly34IntQ (scalePoly34Int c P) =
      MvPolynomial.C (MvPolynomial.C (c : ℚ)) * toMvPoly34IntQ P := by
  induction P with
  | nil => simp [scalePoly34Int, toMvPoly34IntQ_nil]
  | cons t P ih =>
    rw [scalePoly34Int, List.map_cons, toMvPoly34IntQ_cons, toMvPoly34IntQ_cons,
      ← scalePoly34Int, ih, mul_add]
    congr 1
    rw [toMvPoly4IntQ_scale, MvPolynomial.C_mul_monomial]

private lemma toMvPoly34IntQ_linVar (A : Matrix (Fin 3) (Fin 3) Poly4Int) (k : Fin 3) :
    toMvPoly34IntQ (linVar34Int A k) = linSubst (A.map toMvPoly4IntQ) (MvPolynomial.X k) := by
  rw [linSubst_X, Fin.sum_univ_three, linVar34Int, toMvPoly34IntQ_cons, toMvPoly34IntQ_cons,
    toMvPoly34IntQ_cons, toMvPoly34IntQ_nil, add_zero]
  have hx0 : mon3 (1, 0, 0) = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp
  have hx1 : mon3 (0, 1, 0) = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp
  have hx2 : mon3 (0, 0, 1) = Finsupp.single 2 1 := by ext j; fin_cases j <;> simp
  rw [hx0, hx1, hx2]
  simp [MvPolynomial.monomial_eq, Matrix.map_apply]
  ring

private lemma toMvPoly34IntQ_linSubst (A : Matrix (Fin 3) (Fin 3) Poly4Int) (L : Poly3) :
    toMvPoly34IntQ (linSubst34Int A L) =
      linSubst (A.map toMvPoly4IntQ) (MvPolynomial.map MvPolynomial.C (toMvPoly3 L)) := by
  rw [linSubst34Int, toMvPoly34IntQ_mergeAll, List.map_map]
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih, toMvPoly3_cons, map_add, map_add]
    congr 1
    dsimp only [Function.comp_apply]
    rw [toMvPoly34IntQ_scale, toMvPoly34IntQ_mul, toMvPoly34IntQ_mul,
      toMvPoly34IntQ_pow, toMvPoly34IntQ_pow, toMvPoly34IntQ_pow,
      toMvPoly34IntQ_linVar, toMvPoly34IntQ_linVar, toMvPoly34IntQ_linVar]
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_mul, linSubst_C,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, map_mul, map_mul,
      map_pow, map_pow, map_pow, mon3_apply_zero, mon3_apply_one, mon3_apply_two]
    ring

private lemma toMvPoly4IntQ_apolarInner34 (L : Poly3) (P : Poly34Int) :
    toMvPoly4IntQ (apolarInner34Int L P) =
      apolarInner (MvPolynomial.map MvPolynomial.C (toMvPoly3 L)) (toMvPoly34IntQ P) := by
  rw [apolarInner34Int, toMvPoly4IntQ_mergeAll, List.map_map]
  have hsingle (t₁ : Exp3 × ℤ) : ∀ Q : Poly34Int,
      toMvPoly4IntQ (Poly4Int.mergeAll (Q.map fun t₂ ↦
        if t₁.1 = t₂.1 then
          Poly4Int.scale
            (((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℤ) * t₁.2)
            t₂.2
        else [])) =
      apolarInner (MvPolynomial.monomial (mon3 t₁.1) (MvPolynomial.C (t₁.2 : ℚ)))
        (toMvPoly34IntQ Q) := by
    intro Q
    rw [toMvPoly4IntQ_mergeAll, List.map_map]
    induction Q with
    | nil => simp [toMvPoly34IntQ_nil]
    | cons t₂ Q ih =>
      rw [List.map_cons, List.sum_cons, ih, toMvPoly34IntQ_cons, apolarInner_add_right]
      congr 1
      dsimp only [Function.comp_apply]
      rw [apolarInner_monomial_left, MvPolynomial.coeff_monomial, Fin.prod_univ_three,
        mon3_apply_zero, mon3_apply_one, mon3_apply_two]
      by_cases h : t₁.1 = t₂.1
      · have hm : mon3 t₂.1 = mon3 t₁.1 := by rw [h]
        simp only [h, hm, ↓reduceIte, toMvPoly4IntQ_scale]
        simp only [Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
        push_cast
        ring
      · have hm : mon3 t₂.1 ≠ mon3 t₁.1 := fun heq ↦ h (mon3_inj.mp heq).symm
        simp [h, hm]
  induction L with
  | nil => simp
  | cons t₁ L ih =>
    rw [List.map_cons, List.sum_cons, Function.comp_apply, hsingle t₁ P, ih, toMvPoly3_cons,
      map_add, apolarInner_add_left, MvPolynomial.map_monomial]

/-- Bridge theorem: `toMvPoly4IntQ (THarmInt4 ℓ i j)` equals the apolar norm squared times
`THarmRat ℓ i j`. -/
theorem toMvPoly4IntQ_THarmInt4 (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    toMvPoly4IntQ (THarmInt4 ℓ i j) =
      MvPolynomial.C (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℚ) * THarmRat ℓ i j := by
  have hA : (Matrix.of fun r c : Fin 3 ↦ quatRotInt4 c r).map toMvPoly4IntQ = quatRotPolyᵀ := by
    refine Matrix.ext fun r c ↦ ?_
    simp [toMvPoly4IntQ_quatRotInt4]
  have hne : (apolarInner (hBasis ℓ i) (hBasis ℓ i) : ℚ) ≠ 0 :=
    apolarInner_hBasis_self_ne_zero ℓ i
  have hap : (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℚ) =
      apolarInner (hBasis ℓ i) (hBasis ℓ i) := by
    rw [hBasis_def, apolarInner_toMvPoly3]
  rw [THarmInt4, toMvPoly4IntQ_apolarInner34, toMvPoly34IntQ_linSubst, hA, THarmRat_def,
    ← mul_assoc, ← map_mul, hap, mul_one_div_cancel hne, map_one, one_mul, hBasis_def, hBasis_def]

end Papers.arxiv_2607_24691
