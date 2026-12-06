module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2607_01340.SplitUniqueness

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_01340.Defs

/-!
# Concrete Worked Example over $\mathbb{F}_{31}$ (Section 4.5)

Complete formal verification of the worked example in Appendix A.3 / Section 4.5
(`main.tex:1559-1700`) of Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

Over $\mathbb{F}_{31}$, we verify:
* the degree-7 polynomials `exampleF` and `exampleG` and their irreducible factorizations
  `exampleF = exampleF₁ * exampleF₂` (degrees $3 + 4$) and
  `exampleG = exampleG₁ * exampleG₂` (degrees $3 + 4$, with $3$-ideal factor $g_1(x) = x^3 - 5$
  and $\mathrm{ord}_{\mathbb{F}_{31}^*}(5) = 3$),
* `SameFactorizationStructure exampleF exampleG`,
* the explicit ring isomorphism `examplePsi` between $\mathbb{F}_{31}[x]/(f)$ and
  $\mathbb{F}_{31}[x]/(g)$, its matrix `examplePsiMat`, its inverse matrix `examplePsiInvMat`,
  and column-by-column agreement on the power basis $\{1, x, \dots, x^6\}$,
* $\psi(fs) = gs$, the reduced evaluations $fs(\alpha) = \alpha^2 + 18\alpha + 3$ and
  $gs(\beta) = 20\beta^2 + 11\beta + 28$,
* the multiplication endomorphism matrices $\mathrm{End}(fs(\alpha))$ and $\mathrm{End}(gs(\beta))$,
  and the trace equality $\mathrm{Tr}(fs(\alpha)) = \mathrm{Tr}(gs(\beta)) = 22$.
-/

open scoped Polynomial

public section

namespace Papers.arxiv_2607_01340

/-! ### Proof-Free `List ℕ` Polynomial Arithmetic and Division Certificates Modulo 31 -/

private noncomputable def polyOfNatList : List ℕ → (ZMod 31)[X]
  | [] => 0
  | a :: t => Polynomial.C (a : ZMod 31) + Polynomial.X * polyOfNatList t

private def nAdd : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % 31)
  | a, [] => a.map (· % 31)
  | a :: ta, b :: tb => ((a + b) % 31) :: nAdd ta tb

private def nNeg : List ℕ → List ℕ
  | [] => []
  | a :: t => ((31 - a % 31) % 31) :: nNeg t

private def nSub (a b : List ℕ) : List ℕ := nAdd a (nNeg b)

private def nScale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => ((c * a) % 31) :: nScale c t

private def nMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: ta, b => nAdd (nScale a b) (0 :: nMul ta b)

private def nTrim : List ℕ → List ℕ
  | [] => []
  | a :: t =>
    let t' := nTrim t
    if t'.isEmpty && a % 31 == 0 then [] else (a % 31) :: t'

private def nEq (a b : List ℕ) : Bool := nTrim a == nTrim b

private def nEval : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: t, x => (a + x * nEval t x) % 31

private def checkComp (m xPoly : List ℕ) :
    List ℕ → List (List ℕ × List ℕ) → List ℕ → Bool
  | [], [], acc => nEq acc []
  | a :: t, (q, r) :: cs, acc =>
    let rPrev := match cs with | [] => [] | (_, rp) :: _ => rp
    nEq (nAdd [a] (nMul xPoly rPrev)) (nAdd (nMul q m) r) &&
      nEq acc r && checkComp m xPoly t cs rPrev
  | _, _, _ => false

private theorem natCast_mod_31 (n : ℕ) : ((n % 31 : ℕ) : ZMod 31) = (n : ZMod 31) :=
  ZMod.natCast_mod n 31

private theorem polyOfNatList_map_mod (a : List ℕ) :
    polyOfNatList (a.map (· % 31)) = polyOfNatList a := by
  induction a with
  | nil => rfl
  | cons x tx ih => simp [polyOfNatList, ih]

private theorem polyOfNatList_add (a b : List ℕ) :
    polyOfNatList (nAdd a b) = polyOfNatList a + polyOfNatList b := by
  induction a generalizing b with
  | nil => simp [nAdd, polyOfNatList, polyOfNatList_map_mod]
  | cons x tx ih =>
    cases b with
    | nil => simp [nAdd, polyOfNatList, polyOfNatList_map_mod]
    | cons y ty =>
      simp only [nAdd, polyOfNatList, natCast_mod_31, Nat.cast_add, map_add, ih]
      ring

private theorem polyOfNatList_neg (a : List ℕ) :
    polyOfNatList (nNeg a) = -polyOfNatList a := by
  induction a with
  | nil => simp [nNeg, polyOfNatList]
  | cons x tx ih =>
    have hx : (((31 - x % 31) % 31 : ℕ) : ZMod 31) = -(x : ZMod 31) := by
      rw [natCast_mod_31]
      have hle : x % 31 ≤ 31 := le_of_lt (Nat.mod_lt x (by decide))
      rw [Nat.cast_sub hle, natCast_mod_31, ZMod.natCast_self, zero_sub]
    simp only [nNeg, polyOfNatList, hx, map_neg, ih]
    ring

private theorem polyOfNatList_sub (a b : List ℕ) :
    polyOfNatList (nSub a b) = polyOfNatList a - polyOfNatList b := by
  rw [nSub, polyOfNatList_add, polyOfNatList_neg, sub_eq_add_neg]

private theorem polyOfNatList_scale (c : ℕ) (a : List ℕ) :
    polyOfNatList (nScale c a) = Polynomial.C (c : ZMod 31) * polyOfNatList a := by
  induction a with
  | nil => simp [nScale, polyOfNatList]
  | cons x tx ih =>
    simp only [nScale, polyOfNatList, natCast_mod_31, Nat.cast_mul, map_mul, ih]
    ring

private theorem polyOfNatList_mul (a b : List ℕ) :
    polyOfNatList (nMul a b) = polyOfNatList a * polyOfNatList b := by
  induction a with
  | nil => simp [nMul, polyOfNatList]
  | cons x tx ih =>
    simp only [nMul, polyOfNatList_add, polyOfNatList_scale, polyOfNatList, Nat.cast_zero,
      map_zero, zero_add, ih]
    ring

private theorem polyOfNatList_trim (a : List ℕ) :
    polyOfNatList (nTrim a) = polyOfNatList a := by
  induction a with
  | nil => rfl
  | cons x tx ih =>
    simp only [nTrim]
    split_ifs with h
    · have ht : nTrim tx = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp h).1
      have hx : x % 31 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      rw [ht] at ih
      have hx0 : (x : ZMod 31) = 0 := by rw [← natCast_mod_31, hx]; rfl
      simp [polyOfNatList, hx0, ← ih]
    · simp [polyOfNatList, ih]

private theorem polyOfNatList_eq_of_nEq {a b : List ℕ} (h : nEq a b = true) :
    polyOfNatList a = polyOfNatList b := by
  rw [← polyOfNatList_trim a, ← polyOfNatList_trim b]
  exact congrArg polyOfNatList (beq_iff_eq.mp h)

private theorem mk_eq_of_divCert (m a q r : List ℕ)
    (h : nEq a (nAdd (nMul q m) r) = true) :
    Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X])) (polyOfNatList a) =
      Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X])) (polyOfNatList r) := by
  have heq := polyOfNatList_eq_of_nEq h
  rw [heq, polyOfNatList_add, polyOfNatList_mul, map_add, map_mul]
  have hm0 : Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
      (polyOfNatList m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hm0, mul_zero, zero_add]

private theorem mk_aeval_eq_of_checkComp (m xPoly : List ℕ) (p : List ℕ)
    (cs : List (List ℕ × List ℕ)) (acc : List ℕ) (h : checkComp m xPoly p cs acc = true) :
    Polynomial.aeval
        (Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
          (polyOfNatList xPoly))
        (polyOfNatList p) =
      Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
        (polyOfNatList acc) := by
  induction p generalizing cs acc with
  | nil =>
    cases cs with
    | nil =>
      simp only [checkComp] at h
      have h0 := polyOfNatList_eq_of_nEq h
      rw [h0]
      simp [polyOfNatList]
    | cons _ _ => simp [checkComp] at h
  | cons a t ih =>
    cases cs with
    | nil => simp [checkComp] at h
    | cons qr rest =>
      rcases qr with ⟨q, r⟩
      simp only [checkComp, Bool.and_eq_true] at h
      rcases h with ⟨⟨hstep, hacc⟩, hrest⟩
      set rPrev := match rest with | [] => [] | (_, rp) :: _ => rp
      have hih := ih rest rPrev hrest
      have hdiv := mk_eq_of_divCert m (nAdd [a] (nMul xPoly rPrev)) q r hstep
      have haeq := polyOfNatList_eq_of_nEq hacc
      rw [haeq, ← hdiv, polyOfNatList_add, polyOfNatList_mul, map_add, map_mul, ← hih]
      simp only [polyOfNatList, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        mul_zero, add_zero]
      rfl

private theorem polyOfNatList_eval (p : List ℕ) (x : ℕ) :
    (polyOfNatList p).eval (x : ZMod 31) = (nEval p x : ZMod 31) := by
  induction p with
  | nil => simp [nEval, polyOfNatList]
  | cons a t ih =>
    simp only [nEval, polyOfNatList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, natCast_mod_31, Nat.cast_add, Nat.cast_mul]

/-- Certificate verifying $X^{961} \equiv r \pmod{m}$ in $\mathbb{F}_{31}[X]$ via 9 squarings
($X^{2^k}$, $k=1,\dots,9$) and 4 multiplications ($X^{1 + 64 + 128 + 256 + 512}$). -/
private structure Pow961Cert where
  sq : Fin 9 → List ℕ × List ℕ
  ml : Fin 4 → List ℕ × List ℕ

private def Pow961Cert.valid (m : List ℕ) (c : Pow961Cert) : Bool :=
  let p0 : List ℕ := [0, 1]
  let p1 := (c.sq 0).2; let p2 := (c.sq 1).2; let p3 := (c.sq 2).2
  let p4 := (c.sq 3).2; let p5 := (c.sq 4).2; let p6 := (c.sq 5).2
  let p7 := (c.sq 6).2; let p8 := (c.sq 7).2; let p9 := (c.sq 8).2
  let a1 := (c.ml 0).2; let a2 := (c.ml 1).2; let a3 := (c.ml 2).2; let a4 := (c.ml 3).2
  nEq (nMul p0 p0) (nAdd (nMul (c.sq 0).1 m) p1) &&
  nEq (nMul p1 p1) (nAdd (nMul (c.sq 1).1 m) p2) &&
  nEq (nMul p2 p2) (nAdd (nMul (c.sq 2).1 m) p3) &&
  nEq (nMul p3 p3) (nAdd (nMul (c.sq 3).1 m) p4) &&
  nEq (nMul p4 p4) (nAdd (nMul (c.sq 4).1 m) p5) &&
  nEq (nMul p5 p5) (nAdd (nMul (c.sq 5).1 m) p6) &&
  nEq (nMul p6 p6) (nAdd (nMul (c.sq 6).1 m) p7) &&
  nEq (nMul p7 p7) (nAdd (nMul (c.sq 7).1 m) p8) &&
  nEq (nMul p8 p8) (nAdd (nMul (c.sq 8).1 m) p9) &&
  nEq (nMul p0 p6) (nAdd (nMul (c.ml 0).1 m) a1) &&
  nEq (nMul a1 p7) (nAdd (nMul (c.ml 1).1 m) a2) &&
  nEq (nMul a2 p8) (nAdd (nMul (c.ml 2).1 m) a3) &&
  nEq (nMul a3 p9) (nAdd (nMul (c.ml 3).1 m) a4)

private theorem mk_X_pow961_eq_of_cert (m : List ℕ) (c : Pow961Cert)
    (hv : c.valid m = true) :
    (Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X])) Polynomial.X) ^ 961 =
      Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
        (polyOfNatList (c.ml 3).2) := by
  simp only [Pow961Cert.valid, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩, hs8⟩,
    hm0⟩, hm1⟩, hm2⟩, hm3⟩
  let φ := Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
  have hsq : ∀ a q r, nEq (nMul a a) (nAdd (nMul q m) r) = true →
      φ (polyOfNatList r) = (φ (polyOfNatList a)) ^ 2 := fun a q r h ↦ by
    have h1 := mk_eq_of_divCert m (nMul a a) q r h
    rw [polyOfNatList_mul, map_mul, ← sq] at h1
    exact h1.symm
  have hml : ∀ a b q r, nEq (nMul a b) (nAdd (nMul q m) r) = true →
      φ (polyOfNatList r) = φ (polyOfNatList a) * φ (polyOfNatList b) := fun a b q r h ↦ by
    have h1 := mk_eq_of_divCert m (nMul a b) q r h
    rw [polyOfNatList_mul, map_mul] at h1
    exact h1.symm
  have hX : polyOfNatList [0, 1] = Polynomial.X := by simp [polyOfNatList]
  have hp1 := hsq _ _ _ hs0
  have hp2 := hsq _ _ _ hs1
  have hp3 := hsq _ _ _ hs2
  have hp4 := hsq _ _ _ hs3
  have hp5 := hsq _ _ _ hs4
  have hp6 := hsq _ _ _ hs5
  have hp7 := hsq _ _ _ hs6
  have hp8 := hsq _ _ _ hs7
  have hp9 := hsq _ _ _ hs8
  have ha1 := hml _ _ _ _ hm0
  have ha2 := hml _ _ _ _ hm1
  have ha3 := hml _ _ _ _ hm2
  have ha4 := hml _ _ _ _ hm3
  change (φ Polynomial.X) ^ 961 = φ (polyOfNatList (c.ml 3).2)
  rw [ha4, ha3, ha2, ha1, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, hX]
  ring

/-! ### Section 4.5 Polynomials and Matrices over $\mathbb{F}_{31}$ -/

private def fList : List ℕ := [29, 21, 8, 19, 11, 9, 25, 1]
private def f1List : List ℕ := [19, 17, 11, 1]
private def f2List : List ℕ := [26, 17, 24, 14, 1]
private def gList : List ℕ := [14, 23, 22, 1, 9, 8, 29, 1]
private def g1List : List ℕ := [26, 0, 0, 1]
private def g2List : List ℕ := [22, 14, 8, 29, 1]
private def imgXList : List ℕ := [7, 0, 3, 26, 6, 17, 20]
private def invXList : List ℕ := [2, 1, 19, 19, 5, 0, 20]
private def fsList : List ℕ := [18, 14, 15, 2, 10, 19, 28]
private def gsList : List ℕ := [23, 20, 0, 26, 23, 4, 26]

/-- The degree-7 polynomial $f(x) = x^7 + 25x^6 + 9x^5 + 11x^4 + 19x^3 + 8x^2 + 21x + 29$ over
$\mathbb{F}_{31}$ (`main.tex:1565-1566`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleF : (ZMod 31)[X] := polyOfNatList fList

/-- The cubic factor $f_1(x) = x^3 + 11x^2 + 17x + 19 \in \mathbb{F}_{31}[x]$
(`main.tex:1570`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleF₁ : (ZMod 31)[X] := polyOfNatList f1List

/-- The quartic factor $f_2(x) = x^4 + 14x^3 + 24x^2 + 17x + 26 \in \mathbb{F}_{31}[x]$
(`main.tex:1571`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleF₂ : (ZMod 31)[X] := polyOfNatList f2List

/-- The degree-7 polynomial $g(x) = x^7 + 29x^6 + 8x^5 + 9x^4 + x^3 + 22x^2 + 23x + 14$ over
$\mathbb{F}_{31}$ (`main.tex:1581-1582`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleG : (ZMod 31)[X] := polyOfNatList gList

/-- The $3$-ideal factor $g_1(x) = x^3 - 5 \in \mathbb{F}_{31}[x]$ (`main.tex:1586`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleG₁ : (ZMod 31)[X] := polyOfNatList g1List

/-- The quartic factor $g_2(x) = x^4 + 29x^3 + 8x^2 + 14x + 22 \in \mathbb{F}_{31}[x]$
(`main.tex:1587`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleG₂ : (ZMod 31)[X] := polyOfNatList g2List

/-- The sample element $fs(x) = 28x^6 + 19x^5 + 10x^4 + 2x^3 + 15x^2 + 14x + 18 \in R_{31}$
(`main.tex:1634-1635`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleFs : (ZMod 31)[X] := polyOfNatList fsList

/-- The transformed sample $gs(x) = 26x^6 + 4x^5 + 23x^4 + 26x^3 + 20x + 23 \in R'_{31}$
(`main.tex:1639-1640`). -/
@[nolint defsWithUnderscore]
public noncomputable def exampleGs : (ZMod 31)[X] := polyOfNatList gsList

/-- Explicit $7 \times 7$ matrix of the ring isomorphism $\psi \colon R_{31} \to R'_{31}$
in the polynomial basis (`main.tex:1603-1614`). -/
@[nolint defsWithUnderscore]
public def examplePsiMat : Matrix (Fin 7) (Fin 7) (ZMod 31) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 7 | 0, 2 => 23 | 0, 3 => 14 | 0, 4 => 0 | 0, 5 => 25 | 0, 6 => 14
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 28 | 1, 3 => 18 | 1, 4 => 12 | 1, 5 => 0 | 1, 6 => 20
    | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 26 | 2, 3 => 30 | 2, 4 => 24 | 2, 5 => 15 | 2, 6 => 29
    | 3, 0 => 0 | 3, 1 => 26 | 3, 2 => 12 | 3, 3 => 17 | 3, 4 => 15 | 3, 5 => 0 | 3, 6 => 17
    | 4, 0 => 0 | 4, 1 => 6 | 4, 2 => 25 | 4, 3 => 29 | 4, 4 => 3 | 4, 5 => 14 | 4, 6 => 5
    | 5, 0 => 0 | 5, 1 => 17 | 5, 2 => 23 | 5, 3 => 17 | 5, 4 => 1 | 5, 5 => 17 | 5, 6 => 26
    | 6, 0 => 0 | 6, 1 => 20 | 6, 2 => 9 | 6, 3 => 28 | 6, 4 => 22 | 6, 5 => 13 | 6, 6 => 25
    | _, _ => 0

/-- Explicit $7 \times 7$ inverse matrix $\psi^{-1}$ (`main.tex:1619-1630`). -/
@[nolint defsWithUnderscore]
public def examplePsiInvMat : Matrix (Fin 7) (Fin 7) (ZMod 31) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 13 | 0, 3 => 15 | 0, 4 => 1 | 0, 5 => 10 | 0, 6 => 19
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 20 | 1, 3 => 5 | 1, 4 => 5 | 1, 5 => 24 | 1, 6 => 26
    | 2, 0 => 0 | 2, 1 => 19 | 2, 2 => 10 | 2, 3 => 25 | 2, 4 => 17 | 2, 5 => 21 | 2, 6 => 19
    | 3, 0 => 0 | 3, 1 => 19 | 3, 2 => 7 | 3, 3 => 21 | 3, 4 => 28 | 3, 5 => 15 | 3, 6 => 28
    | 4, 0 => 0 | 4, 1 => 5 | 4, 2 => 10 | 4, 3 => 11 | 4, 4 => 19 | 4, 5 => 19 | 4, 6 => 29
    | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 25 | 5, 3 => 12 | 5, 4 => 9 | 5, 5 => 4 | 5, 6 => 4
    | 6, 0 => 0 | 6, 1 => 20 | 6, 2 => 14 | 6, 3 => 17 | 6, 4 => 14 | 6, 5 => 17 | 6, 6 => 30
    | _, _ => 0

/-- Endomorphism matrix $\mathrm{End}(fs(\alpha))$ in the power basis $\{1, \alpha, \alpha^2\}$
(`main.tex:1670-1677`). -/
@[nolint defsWithUnderscore]
public def exampleEndFsMat : Matrix (Fin 3) (Fin 3) (ZMod 31) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 12 | 0, 2 => 22
    | 1, 0 => 18 | 1, 1 => 17 | 1, 2 => 17
    | 2, 0 => 1 | 2, 1 => 7 | 2, 2 => 2
    | _, _ => 0

/-- Endomorphism matrix $\mathrm{End}(gs(\beta))$ in the power basis $\{1, \beta, \beta^2\}$
(`main.tex:1681-1688`). -/
@[nolint defsWithUnderscore]
public def exampleEndGsMat : Matrix (Fin 3) (Fin 3) (ZMod 31) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 28 | 0, 1 => 7 | 0, 2 => 24
    | 1, 0 => 11 | 1, 1 => 28 | 1, 2 => 7
    | 2, 0 => 20 | 2, 1 => 11 | 2, 2 => 28
    | _, _ => 0

/-! ### Factorizations, Irreducibility, and Same Factorization Structure -/

/-- Factorization $f(x) = f_1(x) f_2(x)$ over $\mathbb{F}_{31}$ (`main.tex:1568-1572`). -/
public theorem exampleF_eq_mul : exampleF = exampleF₁ * exampleF₂ := by
  rw [exampleF, exampleF₁, exampleF₂, ← polyOfNatList_mul]
  exact polyOfNatList_eq_of_nEq rfl

/-- Factorization $g(x) = g_1(x) g_2(x)$ over $\mathbb{F}_{31}$ (`main.tex:1584-1588`). -/
public theorem exampleG_eq_mul : exampleG = exampleG₁ * exampleG₂ := by
  rw [exampleG, exampleG₁, exampleG₂, ← polyOfNatList_mul]
  exact polyOfNatList_eq_of_nEq rfl

/-- The factor $g_1(x) = x^3 - 5$ over $\mathbb{F}_{31}$ (`main.tex:1586`). -/
public theorem exampleG₁_eq : exampleG₁ = Polynomial.X ^ 3 - Polynomial.C (5 : ZMod 31) := by
  simp only [exampleG₁, g1List, polyOfNatList, Nat.cast_zero, map_zero, zero_add, Nat.cast_one,
    Polynomial.C_1, Nat.cast_ofNat]
  have h26 : Polynomial.C (26 : ZMod 31) = -Polynomial.C (5 : ZMod 31) := by
    rw [← Polynomial.C_neg]
    exact congrArg Polynomial.C (ZMod.val_injective 31 rfl)
  rw [h26]
  ring

/-- The element $5 \in \mathbb{F}_{31}^*$ has multiplicative order $3$ (`main.tex:1594-1596`). -/
public theorem example_orderOf_five : orderOf (5 : ZMod 31) = 3 := by
  refine orderOf_eq_prime ?_ ?_
  · exact ZMod.val_injective 31 rfl
  · intro h
    have hv := congrArg ZMod.val h
    change (5 : ℕ) = 1 at hv
    omega

private theorem irreducible_cubic_of_no_root (l : List ℕ)
    (hdeg : (polyOfNatList l).natDegree = 3) (hno : ∀ x : Fin 31, nEval l x.1 ≠ 0) :
    Irreducible (polyOfNatList l) := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
  intro x hx
  have hx' : x = (x.val : ZMod 31) := (ZMod.natCast_zmod_val x).symm
  rw [Polynomial.IsRoot, hx', polyOfNatList_eval] at hx
  have h0 : nEval l x.val % 31 = 0 := by
    have hv := congrArg ZMod.val hx
    simpa [ZMod.val_natCast] using hv
  have hlt : nEval l x.val < 31 := by
    cases l with
    | nil => simp [nEval]
    | cons _ _ => exact Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hlt] at h0
  exact hno ⟨x.val, x.val_lt⟩ h0

private theorem irreducible_quartic_of_frob_coprime (m : List ℕ) (c : Pow961Cert)
    (u v : List ℕ)
    (hdeg : (polyOfNatList m).natDegree = 4)
    (hcert : c.valid m = true)
    (hbez : nEq (nAdd (nMul u (nSub (c.ml 3).2 [0, 1])) (nMul v m)) [1] = true) :
    Irreducible (polyOfNatList m) := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  set r := (c.ml 3).2
  have hcop : IsCoprime (polyOfNatList r - Polynomial.X) (polyOfNatList m) := by
    refine ⟨polyOfNatList u, polyOfNatList v, ?_⟩
    have hX : polyOfNatList [0, 1] = Polynomial.X := by simp [polyOfNatList]
    have h1 : polyOfNatList [1] = 1 := by simp [polyOfNatList]
    rw [← hX, ← polyOfNatList_sub, ← polyOfNatList_mul, ← polyOfNatList_mul, ← polyOfNatList_add,
      ← h1]
    exact polyOfNatList_eq_of_nEq hbez
  have hXpow : Ideal.Quotient.mk (Ideal.span ({polyOfNatList m} : Set (ZMod 31)[X]))
      (Polynomial.X ^ 961 - polyOfNatList r) = 0 := by
    have h1 := mk_X_pow961_eq_of_cert m c hcert
    rw [map_sub, map_pow, h1, sub_self]
  have hdvd_frob : polyOfNatList m ∣ Polynomial.X ^ 961 - polyOfNatList r :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hXpow)
  have hno_small_irred : ∀ q : (ZMod 31)[X], Irreducible q → q ∣ polyOfNatList m →
      2 < q.natDegree := by
    intro q hq_irr hqm
    by_contra hle
    have hpos : 0 < q.natDegree := by
      by_contra h0
      have hq0 : q.natDegree = 0 := by omega
      have hqne : q ≠ 0 := hq_irr.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hq_irr hqne
      have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hqne (by simp [h])
      exact hq_irr.not_isUnit ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hd12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
    have _ : Fact (Irreducible q) := ⟨hq_irr⟩
    let K := AdjoinRoot q
    let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
    have _ : FiniteDimensional (ZMod 31) K := pb.finite
    have _ : Finite K := Module.finite_of_finite (ZMod 31)
    let _ : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 31 ^ q.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod 31), ZMod.card, pb.finrank,
        AdjoinRoot.powerBasis_dim]
    have hroot_frob : (AdjoinRoot.root q) ^ 961 = AdjoinRoot.root q := by
      have hfrob : (AdjoinRoot.root q : K) ^ Fintype.card K = (AdjoinRoot.root q : K) :=
        FiniteField.pow_card (AdjoinRoot.root q : K)
      rcases hd12 with h1 | h2
      · have hc : Fintype.card K = 31 := by rw [hcard, h1, pow_one]
        rw [hc] at hfrob
        calc
          (AdjoinRoot.root q) ^ 961 = ((AdjoinRoot.root q) ^ 31) ^ 31 := by rw [← pow_mul]
          _ = (AdjoinRoot.root q) ^ 31 := congrArg (· ^ 31) hfrob
          _ = AdjoinRoot.root q := hfrob
      · have hc : Fintype.card K = 961 := by rw [hcard, h2]; rfl
        rw [hc] at hfrob
        exact hfrob
    have hq_frob : q ∣ Polynomial.X ^ 961 - Polynomial.X := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hroot_frob, sub_self]
    have hq_r : q ∣ polyOfNatList r - Polynomial.X := by
      have h1 : q ∣ Polynomial.X ^ 961 - polyOfNatList r := hqm.trans hdvd_frob
      have hdiff : polyOfNatList r - Polynomial.X =
          (Polynomial.X ^ 961 - Polynomial.X) - (Polynomial.X ^ 961 - polyOfNatList r) := by ring
      rw [hdiff]
      exact dvd_sub hq_frob h1
    rcases hcop with ⟨u', v', huv⟩
    have hq1 : q ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hq_r u') (dvd_mul_of_dvd_right hqm v')
    exact hq_irr.not_isUnit (isUnit_of_dvd_one hq1)
  have hm_ne0 : polyOfNatList m ≠ 0 := by intro h; simp [h] at hdeg
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha_nu, hb_nu⟩
  have ha0 : a ≠ 0 := fun h ↦ hm_ne0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hm_ne0 (by rw [hab, h, mul_zero])
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have ha0' : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0'] at ha_nu ha0
    have hc0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by simp [h])
    exact ha_nu ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have hb0' : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb0'] at hb_nu hb0
    have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by simp [h])
    exact hb_nu ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hmin : a.natDegree ≤ 2 ∨ b.natDegree ≤ 2 := by omega
  rcases hmin with ha2 | hb2
  · rcases Polynomial.exists_irreducible_of_degree_pos
        (Polynomial.natDegree_pos_iff_degree_pos.mp ha_pos) with ⟨q, hq_irr, hqa⟩
    have hq_le : q.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hqa ha0
    have hq_gt : 2 < q.natDegree := hno_small_irred q hq_irr (hqa.trans (hab ▸ dvd_mul_right a b))
    omega
  · rcases Polynomial.exists_irreducible_of_degree_pos
        (Polynomial.natDegree_pos_iff_degree_pos.mp hb_pos) with ⟨q, hq_irr, hqb⟩
    have hq_le : q.natDegree ≤ b.natDegree := Polynomial.natDegree_le_of_dvd hqb hb0
    have hq_gt : 2 < q.natDegree := hno_small_irred q hq_irr (hqb.trans (hab ▸ dvd_mul_left b a))
    omega

private def f2PowCert : Pow961Cert where
  sq i := match i.1 with
    | 0 => ([], [0, 0, 1])
    | 1 => ([1], [5, 14, 7, 17])
    | 2 => ([29, 5, 10], [15, 13, 0, 11])
    | 3 => ([18, 11, 28], [5, 15, 0, 20])
    | 4 => ([22, 11, 28], [11, 17, 22, 20])
    | 5 => ([15, 23, 28], [10, 17, 7, 12])
    | 6 => ([26, 12, 20], [13, 20, 11, 13])
    | 7 => ([6, 28, 14], [13, 0, 12, 1])
    | _ => ([11, 10, 1], [7, 18, 7, 18])
  ml i := match i.1 with
    | 0 => ([12], [29, 23, 8, 25])
    | 1 => ([21, 14, 15], [17, 3, 30, 13])
    | 2 => ([26, 4, 13], [10, 20, 29, 6])
    | _ => ([5, 13, 15], [2, 21, 26, 30])

private def g2PowCert : Pow961Cert where
  sq i := match i.1 with
    | 0 => ([], [0, 0, 1])
    | 1 => ([1], [9, 17, 23, 2])
    | 2 => ([21, 7, 4], [22, 13, 8, 4])
    | 3 => ([15, 3, 16], [30, 17, 7, 11])
    | 4 => ([30, 24, 28], [23, 10, 13, 2])
    | 5 => ([18, 29, 4], [9, 4, 29, 7])
    | 6 => ([25, 8, 18], [27, 11, 16, 30])
    | 7 => ([11, 1, 1], [22, 15, 24, 19])
    | _ => ([7, 22, 20], [20, 16, 12, 29])
  ml i := match i.1 with
    | 0 => ([7], [1, 4, 10, 12])
    | 1 => ([18, 3, 19], [3, 18, 5, 26])
    | 2 => ([4, 2, 29], [9, 0, 2, 9])
    | _ => ([14, 6, 13], [27, 2, 7, 23])

/-- Irreducibility of $f_1(x)$ over $\mathbb{F}_{31}$. -/
public theorem exampleF₁_irreducible : Irreducible exampleF₁ := by
  refine irreducible_cubic_of_no_root f1List ?_ (by decide)
  have h : polyOfNatList f1List =
      Polynomial.X ^ 3 + 11 * Polynomial.X ^ 2 + 17 * Polynomial.X + 19 := by
    simp only [f1List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  rw [h]
  compute_degree!

/-- Irreducibility of $g_1(x) = x^3 - 5$ over $\mathbb{F}_{31}$. -/
public theorem exampleG₁_irreducible : Irreducible exampleG₁ := by
  refine irreducible_cubic_of_no_root g1List ?_ (by decide)
  have h := exampleG₁_eq
  rw [exampleG₁] at h
  rw [h]
  compute_degree!

/-- Irreducibility of $f_2(x)$ over $\mathbb{F}_{31}$. -/
public theorem exampleF₂_irreducible : Irreducible exampleF₂ := by
  refine irreducible_quartic_of_frob_coprime f2List f2PowCert [9, 5, 22, 3] [22, 26, 3]
    ?_ rfl rfl
  have h : polyOfNatList f2List =
      Polynomial.X ^ 4 + 14 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 +
        17 * Polynomial.X + 26 := by
    simp only [f2List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  rw [h]
  compute_degree!

/-- Irreducibility of $g_2(x)$ over $\mathbb{F}_{31}$. -/
public theorem exampleG₂_irreducible : Irreducible exampleG₂ := by
  refine irreducible_quartic_of_frob_coprime g2List g2PowCert [16, 27, 17, 5] [10, 26, 9]
    ?_ rfl rfl
  have h : polyOfNatList g2List =
      Polynomial.X ^ 4 + 29 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 +
        14 * Polynomial.X + 22 := by
    simp only [g2List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
      Polynomial.C_ofNat]
    ring
  rw [h]
  compute_degree!

/-- The polynomials `exampleF` and `exampleG` have the same factorization structure over
$\mathbb{F}_{31}$ (degrees $\{3, 4\}$). -/
public theorem example_sameFactorizationStructure :
    let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
    SameFactorizationStructure exampleF exampleG := by
  intro _
  have hf1_deg : exampleF₁.natDegree = 3 := by
    have h : exampleF₁ = Polynomial.X ^ 3 + 11 * Polynomial.X ^ 2 + 17 * Polynomial.X + 19 := by
      simp only [exampleF₁, f1List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
        Polynomial.C_ofNat]
      ring
    rw [h]; compute_degree!
  have hf2_deg : exampleF₂.natDegree = 4 := by
    have h : exampleF₂ = Polynomial.X ^ 4 + 14 * Polynomial.X ^ 3 + 24 * Polynomial.X ^ 2 +
        17 * Polynomial.X + 26 := by
      simp only [exampleF₂, f2List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
        Polynomial.C_ofNat]
      ring
    rw [h]; compute_degree!
  have hg1_deg : exampleG₁.natDegree = 3 := by
    rw [exampleG₁_eq]; compute_degree!
  have hg2_deg : exampleG₂.natDegree = 4 := by
    have h : exampleG₂ = Polynomial.X ^ 4 + 29 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 +
        14 * Polynomial.X + 22 := by
      simp only [exampleG₂, g2List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
        Polynomial.C_ofNat]
      ring
    rw [h]; compute_degree!
  have hsepF : exampleF.Separable := by
    rw [exampleF_eq_mul]
    have h1 := PerfectField.separable_of_irreducible exampleF₁_irreducible
    have h2 := PerfectField.separable_of_irreducible exampleF₂_irreducible
    have hcop : IsCoprime exampleF₁ exampleF₂ :=
      exampleF₁_irreducible.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have h1' : exampleF₂.natDegree ≤ exampleF₁.natDegree := by
          rcases hdvd with ⟨r, hr⟩
          have hr_u : IsUnit r := (exampleF₂_irreducible.isUnit_or_isUnit hr).resolve_left
            exampleF₁_irreducible.not_isUnit
          have hr0 := Polynomial.natDegree_eq_zero_of_isUnit hr_u
          rw [hr, Polynomial.natDegree_mul exampleF₁_irreducible.ne_zero hr_u.ne_zero, hr0]
          omega
        omega
    exact h1.mul h2 hcop
  have hsepG : exampleG.Separable := by
    rw [exampleG_eq_mul]
    have h1 := PerfectField.separable_of_irreducible exampleG₁_irreducible
    have h2 := PerfectField.separable_of_irreducible exampleG₂_irreducible
    have hcop : IsCoprime exampleG₁ exampleG₂ :=
      exampleG₁_irreducible.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have h1' : exampleG₂.natDegree ≤ exampleG₁.natDegree := by
          rcases hdvd with ⟨r, hr⟩
          have hr_u : IsUnit r := (exampleG₂_irreducible.isUnit_or_isUnit hr).resolve_left
            exampleG₁_irreducible.not_isUnit
          have hr0 := Polynomial.natDegree_eq_zero_of_isUnit hr_u
          rw [hr, Polynomial.natDegree_mul exampleG₁_irreducible.ne_zero hr_u.ne_zero, hr0]
          omega
        omega
    exact h1.mul h2 hcop
  have hnorm_deg : ∀ p : (ZMod 31)[X], p ≠ 0 → (normalize p).natDegree = p.natDegree := fun p _ ↦ by
    rcases (normalize_associated p).symm with ⟨u, hu⟩
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hcu⟩
    rw [← hu, ← hcu, Polynomial.natDegree_mul_C hc.ne_zero]
  rw [sameFactorizationStructure_iff]
  refine ⟨hsepF, hsepG, ?_⟩
  rw [exampleF_eq_mul, exampleG_eq_mul,
    UniqueFactorizationMonoid.normalizedFactors_mul exampleF₁_irreducible.ne_zero
      exampleF₂_irreducible.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_mul exampleG₁_irreducible.ne_zero
      exampleG₂_irreducible.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible exampleF₁_irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible exampleF₂_irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible exampleG₁_irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible exampleG₂_irreducible]
  simp [hnorm_deg _ exampleF₁_irreducible.ne_zero, hnorm_deg _ exampleF₂_irreducible.ne_zero,
    hnorm_deg _ exampleG₁_irreducible.ne_zero, hnorm_deg _ exampleG₂_irreducible.ne_zero,
    hf1_deg, hf2_deg, hg1_deg, hg2_deg]

/-! ### Explicit Ring Isomorphism $\psi$ and Inverse $\psi^{-1}$ (`main.tex:1602-1641`) -/

/-- The explicit $7 \times 7$ matrices satisfy $\psi \cdot \psi^{-1} = I_7$
(`main.tex:1603-1630`). -/
public theorem examplePsiMat_mul_inv : examplePsiMat * examplePsiInvMat = 1 := by
  decide

private def fImgXCerts : List (List ℕ × List ℕ) :=
  [([9, 9, 2, 9, 20, 25], []),
   ([19, 29, 17, 23, 22, 26], [5, 21, 11, 0, 15, 11, 9]),
   ([18, 20, 20, 5, 1], [18, 26, 19, 7, 26, 27, 23]),
   ([5, 23, 8, 28, 25, 11], [2, 1, 18, 28, 27, 14]),
   ([6, 6, 14, 27, 29, 12], [12, 5, 25, 24, 26, 1, 30]),
   ([24, 25, 22, 10, 23, 28], [21, 28, 8, 11, 20, 14, 13]),
   ([], [1, 0, 3, 26, 6, 17, 20]),
   ([], [1])]

private def gInvXCerts : List (List ℕ × List ℕ) :=
  [([19, 30, 21, 24, 13, 9], []),
   ([1, 19, 20, 17, 3, 26], [5, 12, 22, 30, 21, 15, 2]),
   ([14, 7, 30, 24, 8, 15], [21, 18, 17, 23, 9, 28, 23]),
   ([17, 17, 17, 13, 8, 4], [1, 9, 1, 27, 29, 30, 24]),
   ([1, 17, 10, 21, 15, 7], [14, 4, 2, 4, 0, 24, 25]),
   ([20, 1, 26, 26, 13, 28], [17, 18, 3, 0, 0, 25, 5]),
   ([], [0, 1, 19, 19, 5, 0, 20]),
   ([], [1])]

private def invXImgXCerts : List (List ℕ × List ℕ) :=
  [([6, 11, 20, 30, 4, 17], [0, 1]),
   ([10, 14, 17, 28, 30, 2], [25, 2, 9, 1, 22, 7, 21]),
   ([12, 18, 4, 12, 23, 25], [19, 8, 16, 17, 20, 24, 28]),
   ([24, 20, 6, 4, 23, 4], [24, 19, 26, 5, 21, 22, 9]),
   ([15, 4, 6, 14, 26, 2], [0, 2, 24, 23, 4, 26, 25]),
   ([], [16, 0, 29, 24, 27, 30, 28]),
   ([], [20])]

private def imgXInvXCerts : List (List ℕ × List ℕ) :=
  [([12, 16, 0, 11, 21, 8], [0, 1]),
   ([26, 18, 0, 18, 5, 24], [0, 2, 29, 25, 21, 25, 19]),
   ([0, 29, 25, 14, 30, 10], [5, 21, 17, 27, 13, 7, 26]),
   ([13, 25, 8, 11, 18], [1, 12, 9, 2, 17, 14, 16]),
   ([28, 20, 24, 24, 12, 2], [21, 14, 27, 29, 6, 4]),
   ([], [26, 20, 8, 8, 7, 0, 28]),
   ([], [20])]

private def fsImgXCerts : List (List ℕ × List ℕ) :=
  [([15, 0, 9, 20, 20, 10], [23, 20, 0, 26, 23, 4, 26]),
   ([19, 5, 9, 15, 20, 16], [13, 30, 2, 1, 11, 5, 16]),
   ([0, 20, 6, 1, 13, 5], [29, 28, 20, 16, 29, 26, 7]),
   ([6, 7, 11, 22, 29, 23], [2, 13, 0, 3, 14, 29, 8]),
   ([21, 18, 27, 1, 24, 9], [12, 9, 10, 24, 8, 6, 12]),
   ([], [29, 0, 22, 15, 13, 11, 2]),
   ([], [28])]

private theorem exampleF_aeval_imgX_eq_zero :
    Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({exampleG} : Set (ZMod 31)[X])) (polyOfNatList imgXList))
      exampleF = 0 := by
  have h := mk_aeval_eq_of_checkComp gList imgXList fList fImgXCerts [] rfl
  change Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({polyOfNatList gList} : Set (ZMod 31)[X]))
        (polyOfNatList imgXList))
      (polyOfNatList fList) = 0
  rw [h]
  change Ideal.Quotient.mk _ (0 : (ZMod 31)[X]) = 0
  exact map_zero _

private theorem exampleG_aeval_invX_eq_zero :
    Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({exampleF} : Set (ZMod 31)[X])) (polyOfNatList invXList))
      exampleG = 0 := by
  have h := mk_aeval_eq_of_checkComp fList invXList gList gInvXCerts [] rfl
  change Polynomial.aeval
      (Ideal.Quotient.mk (Ideal.span ({polyOfNatList fList} : Set (ZMod 31)[X]))
        (polyOfNatList invXList))
      (polyOfNatList gList) = 0
  rw [h]
  change Ideal.Quotient.mk _ (0 : (ZMod 31)[X]) = 0
  exact map_zero _

private theorem examplePsi_right_inv :
    (evalQuotHom exampleF
      (Ideal.Quotient.mk (Ideal.span ({exampleG} : Set (ZMod 31)[X])) (polyOfNatList imgXList))
      exampleF_aeval_imgX_eq_zero).comp
      (evalQuotHom exampleG
        (Ideal.Quotient.mk (Ideal.span ({exampleF} : Set (ZMod 31)[X])) (polyOfNatList invXList))
        exampleG_aeval_invX_eq_zero) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · ext c
    rcases ZMod.intCast_surjective c with ⟨a, rfl⟩
    simp
  · simp only [RingHom.comp_apply, RingHom.id_apply, evalQuotHom_mk, Polynomial.aeval_X]
    have h := mk_aeval_eq_of_checkComp gList imgXList invXList invXImgXCerts [0, 1] rfl
    have hX : polyOfNatList [0, 1] = Polynomial.X := by simp [polyOfNatList]
    rw [hX] at h
    exact h

private theorem examplePsi_left_inv :
    (evalQuotHom exampleG
      (Ideal.Quotient.mk (Ideal.span ({exampleF} : Set (ZMod 31)[X])) (polyOfNatList invXList))
      exampleG_aeval_invX_eq_zero).comp
      (evalQuotHom exampleF
        (Ideal.Quotient.mk (Ideal.span ({exampleG} : Set (ZMod 31)[X])) (polyOfNatList imgXList))
        exampleF_aeval_imgX_eq_zero) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · ext c
    rcases ZMod.intCast_surjective c with ⟨a, rfl⟩
    simp
  · simp only [RingHom.comp_apply, RingHom.id_apply, evalQuotHom_mk, Polynomial.aeval_X]
    have h := mk_aeval_eq_of_checkComp fList invXList imgXList imgXInvXCerts [0, 1] rfl
    have hX : polyOfNatList [0, 1] = Polynomial.X := by simp [polyOfNatList]
    rw [hX] at h
    exact h

/-- The explicit ring isomorphism $\psi \colon \mathbb{F}_{31}[x]/(f) \simeq \mathbb{F}_{31}[x]/(g)$
determined by `examplePsiMat` and `examplePsiInvMat` (`main.tex:1598-1631`). -/
@[nolint defsWithUnderscore]
public noncomputable def examplePsi :
    ((ZMod 31)[X] ⧸ Ideal.span ({exampleF} : Set (ZMod 31)[X])) ≃+*
      ((ZMod 31)[X] ⧸ Ideal.span ({exampleG} : Set (ZMod 31)[X])) :=
  RingEquiv.ofRingHom
    (evalQuotHom exampleF
      (Ideal.Quotient.mk (Ideal.span ({exampleG} : Set (ZMod 31)[X])) (polyOfNatList imgXList))
      exampleF_aeval_imgX_eq_zero)
    (evalQuotHom exampleG
      (Ideal.Quotient.mk (Ideal.span ({exampleF} : Set (ZMod 31)[X])) (polyOfNatList invXList))
      exampleG_aeval_invX_eq_zero)
    examplePsi_right_inv
    examplePsi_left_inv

private theorem polyOfNatList_len7 (c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    polyOfNatList [c0, c1, c2, c3, c4, c5, c6] =
      Polynomial.C (c0 : ZMod 31) * Polynomial.X ^ 0 +
      Polynomial.C (c1 : ZMod 31) * Polynomial.X ^ 1 +
      Polynomial.C (c2 : ZMod 31) * Polynomial.X ^ 2 +
      Polynomial.C (c3 : ZMod 31) * Polynomial.X ^ 3 +
      Polynomial.C (c4 : ZMod 31) * Polynomial.X ^ 4 +
      Polynomial.C (c5 : ZMod 31) * Polynomial.X ^ 5 +
      Polynomial.C (c6 : ZMod 31) * Polynomial.X ^ 6 := by
  simp only [polyOfNatList, mul_zero, add_zero]
  ring

private theorem fin7_sum {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Column-by-column agreement of `examplePsi` on $\{1, x, \dots, x^6\}$ with the matrix
`examplePsiMat` (`main.tex:1603-1615`). -/
public theorem examplePsi_pow_X (j : Fin 7) :
    examplePsi (Ideal.Quotient.mk _ (Polynomial.X ^ j.1)) =
      ∑ i : Fin 7, Ideal.Quotient.mk _ (Polynomial.C (examplePsiMat i j) * Polynomial.X ^ i.1) := by
  let φ := Ideal.Quotient.mk (Ideal.span ({exampleG} : Set (ZMod 31)[X]))
  have hcol : ∀ (a : List ℕ) (c0 c1 c2 c3 c4 c5 c6 : ℕ),
      a = [c0, c1, c2, c3, c4, c5, c6] →
      φ (polyOfNatList a) =
        φ (Polynomial.C (c0 : ZMod 31) * Polynomial.X ^ 0) +
        φ (Polynomial.C (c1 : ZMod 31) * Polynomial.X ^ 1) +
        φ (Polynomial.C (c2 : ZMod 31) * Polynomial.X ^ 2) +
        φ (Polynomial.C (c3 : ZMod 31) * Polynomial.X ^ 3) +
        φ (Polynomial.C (c4 : ZMod 31) * Polynomial.X ^ 4) +
        φ (Polynomial.C (c5 : ZMod 31) * Polynomial.X ^ 5) +
        φ (Polynomial.C (c6 : ZMod 31) * Polynomial.X ^ 6) := by
    rintro _ c0 c1 c2 c3 c4 c5 c6 rfl
    rw [polyOfNatList_len7]
    simp only [map_add]
  have hx1 : examplePsi (Ideal.Quotient.mk _ Polynomial.X) = φ (polyOfNatList imgXList) := by
    rw [examplePsi, RingEquiv.ofRingHom_apply, evalQuotHom_mk_X]
  have hpow : ∀ k : ℕ, examplePsi (Ideal.Quotient.mk _ (Polynomial.X ^ k)) =
      (φ (polyOfNatList imgXList)) ^ k := fun k ↦ by
    rw [map_pow, map_pow, hx1]
  have hstep : ∀ (prev q r : List ℕ), nEq (nMul prev imgXList) (nAdd (nMul q gList) r) = true →
      φ (polyOfNatList prev) * φ (polyOfNatList imgXList) = φ (polyOfNatList r) := fun p q r h ↦ by
    have h1 := mk_eq_of_divCert gList (nMul p imgXList) q r h
    rw [polyOfNatList_mul, map_mul] at h1
    exact h1
  have hp2 : (φ (polyOfNatList imgXList)) ^ 2 =
      φ (polyOfNatList [23, 28, 26, 12, 25, 23, 9]) := by
    rw [sq]; exact hstep imgXList [24, 25, 22, 10, 23, 28] _ rfl
  have hp3 : (φ (polyOfNatList imgXList)) ^ 3 =
      φ (polyOfNatList [14, 18, 30, 17, 29, 17, 28]) := by
    rw [pow_succ, hp2]; exact hstep _ [26, 1, 22, 25, 12, 25] _ rfl
  have hp4 : (φ (polyOfNatList imgXList)) ^ 4 =
      φ (polyOfNatList [0, 12, 24, 15, 3, 1, 22]) := by
    rw [pow_succ, hp3]; exact hstep _ [7, 21, 4, 26, 14, 2] _ rfl
  have hp5 : (φ (polyOfNatList imgXList)) ^ 5 =
      φ (polyOfNatList [25, 0, 15, 0, 14, 17, 13]) := by
    rw [pow_succ, hp4]; exact hstep _ [27, 17, 7, 12, 3, 6] _ rfl
  have hp6 : (φ (polyOfNatList imgXList)) ^ 6 =
      φ (polyOfNatList [14, 20, 29, 17, 5, 26, 25]) := by
    rw [pow_succ, hp5]; exact hstep _ [27, 14, 14, 16, 27, 12] _ rfl
  rw [hpow, fin7_sum]
  fin_cases j
  · change (φ (polyOfNatList imgXList)) ^ 0 =
      φ (Polynomial.C 1 * Polynomial.X ^ 0) + φ (Polynomial.C 0 * Polynomial.X ^ 1) +
      φ (Polynomial.C 0 * Polynomial.X ^ 2) + φ (Polynomial.C 0 * Polynomial.X ^ 3) +
      φ (Polynomial.C 0 * Polynomial.X ^ 4) + φ (Polynomial.C 0 * Polynomial.X ^ 5) +
      φ (Polynomial.C 0 * Polynomial.X ^ 6)
    simp only [pow_zero, map_zero, zero_mul, add_zero, mul_one, map_one]
  · change (φ (polyOfNatList imgXList)) ^ 1 = _
    rw [pow_one, hcol imgXList 7 0 3 26 6 17 20 rfl]
    rfl
  · change (φ (polyOfNatList imgXList)) ^ 2 = _
    rw [hp2, hcol _ 23 28 26 12 25 23 9 rfl]
    rfl
  · change (φ (polyOfNatList imgXList)) ^ 3 = _
    rw [hp3, hcol _ 14 18 30 17 29 17 28 rfl]
    rfl
  · change (φ (polyOfNatList imgXList)) ^ 4 = _
    rw [hp4, hcol _ 0 12 24 15 3 1 22 rfl]
    rfl
  · change (φ (polyOfNatList imgXList)) ^ 5 = _
    rw [hp5, hcol _ 25 0 15 0 14 17 13 rfl]
    rfl
  · change (φ (polyOfNatList imgXList)) ^ 6 = _
    rw [hp6, hcol _ 14 20 29 17 5 26 25 rfl]
    rfl

/-- Verification that $\psi(fs(x)) = gs(x)$ in $R'_{31}$ (`main.tex:1632-1641`). -/
public theorem examplePsi_fs_eq_gs :
    examplePsi (Ideal.Quotient.mk _ exampleFs) = Ideal.Quotient.mk _ exampleGs := by
  rw [examplePsi, RingEquiv.ofRingHom_apply, evalQuotHom_mk]
  exact mk_aeval_eq_of_checkComp gList imgXList fsList fsImgXCerts gsList rfl

/-! ### Evaluations, Endomorphism Matrices, and Trace Equality (`main.tex:1643-1700`) -/

/-- Evaluation of $fs(x)$ at the root $\alpha$ of $f_1(x)$ yields $\alpha^2 + 18\alpha + 3$
(`main.tex:1650`). -/
public theorem example_eval_fs_alpha :
    AdjoinRoot.mk exampleF₁ exampleFs =
      AdjoinRoot.mk exampleF₁ (Polynomial.X ^ 2 + 18 * Polynomial.X + 3) := by
  have h := mk_eq_of_divCert f1List fsList [22, 16, 21, 28] [3, 18, 1] rfl
  have hr : polyOfNatList [3, 18, 1] = Polynomial.X ^ 2 + 18 * Polynomial.X + 3 := by
    simp only [polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1, Polynomial.C_ofNat]
    ring
  rw [hr] at h
  exact h

/-- Evaluation of $gs(x)$ at the root $\beta$ of $g_1(x)$ yields $20\beta^2 + 11\beta + 28$
(`main.tex:1657`). -/
public theorem example_eval_gs_beta :
    AdjoinRoot.mk exampleG₁ exampleGs =
      AdjoinRoot.mk exampleG₁ (20 * Polynomial.X ^ 2 + 11 * Polynomial.X + 28) := by
  have h := mk_eq_of_divCert g1List gsList [1, 23, 4, 26] [28, 11, 20] rfl
  have hr : polyOfNatList [28, 11, 20] = 20 * Polynomial.X ^ 2 + 11 * Polynomial.X + 28 := by
    simp only [polyOfNatList, Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  rw [hr] at h
  exact h

private theorem mul_end_matrix_eq_of_divCerts {m a : List ℕ}
    (b : Module.Basis (Fin 3) (ZMod 31) (AdjoinRoot (polyOfNatList m)))
    (hb : ∀ k : Fin 3, b k = (AdjoinRoot.root (polyOfNatList m)) ^ k.1)
    (M : Matrix (Fin 3) (Fin 3) (ZMod 31))
    (q0 q1 q2 : List ℕ)
    (hcol0 : nEq a (nAdd (nMul q0 m) [(M 0 0).val, (M 1 0).val, (M 2 0).val]) = true)
    (hcol1 : nEq (nMul [(M 0 0).val, (M 1 0).val, (M 2 0).val] [0, 1])
      (nAdd (nMul q1 m) [(M 0 1).val, (M 1 1).val, (M 2 1).val]) = true)
    (hcol2 : nEq (nMul [(M 0 0).val, (M 1 0).val, (M 2 0).val] [0, 0, 1])
      (nAdd (nMul q2 m) [(M 0 2).val, (M 1 2).val, (M 2 2).val]) = true) :
    LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk (polyOfNatList m)
        (polyOfNatList a))) = M := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hred0 : AdjoinRoot.mk (polyOfNatList m) (polyOfNatList a) =
      AdjoinRoot.mk (polyOfNatList m)
        (polyOfNatList [(M 0 0).val, (M 1 0).val, (M 2 0).val]) :=
    mk_eq_of_divCert m a q0 _ hcol0
  have hcol : LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk (polyOfNatList m) (polyOfNatList a))
      (b j) = ∑ r : Fin 3, M r j • b r := by
    have hsum_eq : ∑ r : Fin 3, M r j • b r =
        AdjoinRoot.mk (polyOfNatList m)
          (polyOfNatList [(M 0 j).val, (M 1 j).val, (M 2 j).val]) := by
      rw [Fin.sum_univ_three]
      simp only [hb, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        polyOfNatList, ZMod.natCast_zmod_val, Algebra.smul_def, map_add, map_mul,
        mul_zero, add_zero]
      change AdjoinRoot.of _ (M 0 j) * 1 + AdjoinRoot.of _ (M 1 j) * AdjoinRoot.root _ +
          AdjoinRoot.of _ (M 2 j) * (AdjoinRoot.root _) ^ 2 =
        AdjoinRoot.of _ (M 0 j) + AdjoinRoot.root _ * (AdjoinRoot.of _ (M 1 j) +
          AdjoinRoot.root _ * AdjoinRoot.of _ (M 2 j))
      ring
    rw [hsum_eq]
    fin_cases j
    · simp only [LinearMap.mulLeft_apply, hb, pow_zero, mul_one]
      exact hred0
    · simp only [LinearMap.mulLeft_apply, hb, pow_one]
      rw [hred0]
      have h1 := mk_eq_of_divCert m _ q1 _ hcol1
      have hX : polyOfNatList [0, 1] = Polynomial.X := by simp [polyOfNatList]
      rw [polyOfNatList_mul, hX, map_mul] at h1
      exact h1
    · simp only [LinearMap.mulLeft_apply, hb]
      rw [hred0]
      have h2 := mk_eq_of_divCert m _ q2 _ hcol2
      have hX2 : polyOfNatList [0, 0, 1] = Polynomial.X ^ 2 := by
        simp only [polyOfNatList, Nat.cast_zero, map_zero, zero_add, Nat.cast_one, Polynomial.C_1]
        ring
      rw [polyOfNatList_mul, hX2, map_mul, map_pow] at h2
      exact h2
  rw [hcol, map_sum]
  simp [b.repr_self, Finsupp.single_apply]

/-- Verification of the endomorphism matrix $\mathrm{End}(fs(\alpha))$ in the power basis
$\{1, \alpha, \alpha^2\}$ (`main.tex:1670-1677`). -/
public theorem example_end_fs_matrix
    (b : Module.Basis (Fin 3) (ZMod 31) (AdjoinRoot exampleF₁))
    (hb : ∀ k : Fin 3, b k = (AdjoinRoot.root exampleF₁) ^ k.1) :
    LinearMap.toMatrix b b
      (LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk exampleF₁ exampleFs)) = exampleEndFsMat :=
  mul_end_matrix_eq_of_divCerts b hb exampleEndFsMat [22, 16, 21, 28] [1] [7, 1] rfl rfl rfl

/-- Verification of the endomorphism matrix $\mathrm{End}(gs(\beta))$ in the power basis
$\{1, \beta, \beta^2\}$ (`main.tex:1681-1688`). -/
public theorem example_end_gs_matrix
    (b : Module.Basis (Fin 3) (ZMod 31) (AdjoinRoot exampleG₁))
    (hb : ∀ k : Fin 3, b k = (AdjoinRoot.root exampleG₁) ^ k.1) :
    LinearMap.toMatrix b b
      (LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk exampleG₁ exampleGs)) = exampleEndGsMat :=
  mul_end_matrix_eq_of_divCerts b hb exampleEndGsMat [1, 23, 4, 26] [20] [11, 20] rfl rfl rfl

private theorem exists_powerBasis_fin3 {p : (ZMod 31)[X]} (hp : p ≠ 0) (hdeg : p.natDegree = 3) :
    ∃ b : Module.Basis (Fin 3) (ZMod 31) (AdjoinRoot p),
      ∀ k : Fin 3, b k = (AdjoinRoot.root p) ^ k.1 := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let pb := AdjoinRoot.powerBasis hp
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
  refine ⟨pb.basis.reindex (finCongr hdim), fun k ↦ ?_⟩
  rw [Module.Basis.reindex_apply, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  simp

/-- Verification of $\mathrm{Tr}(fs(\alpha)) = 22$ over $\mathbb{F}_{31}$
(`main.tex:1692-1694`). -/
public theorem example_trace_fs_alpha :
    Algebra.trace (ZMod 31) (AdjoinRoot exampleF₁) (AdjoinRoot.mk exampleF₁ exampleFs) = 22 := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hf1_deg : exampleF₁.natDegree = 3 := by
    have h : exampleF₁ = Polynomial.X ^ 3 + 11 * Polynomial.X ^ 2 + 17 * Polynomial.X + 19 := by
      simp only [exampleF₁, f1List, polyOfNatList, Nat.cast_one, Nat.cast_ofNat, Polynomial.C_1,
        Polynomial.C_ofNat]
      ring
    rw [h]; compute_degree!
  rcases exists_powerBasis_fin3 exampleF₁_irreducible.ne_zero hf1_deg with ⟨b, hb⟩
  have hmat := example_end_fs_matrix b hb
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace (R := ZMod 31) b]
  change Matrix.trace (LinearMap.toMatrix b b
    (LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk exampleF₁ exampleFs))) = 22
  rw [hmat]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, exampleEndFsMat, Matrix.of_apply]
  exact ZMod.val_injective 31 rfl

/-- Verification of $\mathrm{Tr}(gs(\beta)) = 22$ over $\mathbb{F}_{31}$
(`main.tex:1697-1699`). -/
public theorem example_trace_gs_beta :
    Algebra.trace (ZMod 31) (AdjoinRoot exampleG₁) (AdjoinRoot.mk exampleG₁ exampleGs) = 22 := by
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hg1_deg : exampleG₁.natDegree = 3 := by
    rw [exampleG₁_eq]; compute_degree!
  rcases exists_powerBasis_fin3 exampleG₁_irreducible.ne_zero hg1_deg with ⟨b, hb⟩
  have hmat := example_end_gs_matrix b hb
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace (R := ZMod 31) b]
  change Matrix.trace (LinearMap.toMatrix b b
    (LinearMap.mulLeft (ZMod 31) (AdjoinRoot.mk exampleG₁ exampleGs))) = 22
  rw [hmat]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, exampleEndGsMat, Matrix.of_apply]
  exact ZMod.val_injective 31 rfl

/-- Concrete verification of Equation `eq.5` for the Section 4.5 example (`main.tex:1692-1699`):
$\mathrm{Tr}(fs(\alpha)) = \mathrm{Tr}(gs(\beta)) = 22$. -/
public theorem example_trace_eq :
    Algebra.trace (ZMod 31) (AdjoinRoot exampleF₁) (AdjoinRoot.mk exampleF₁ exampleFs) =
      Algebra.trace (ZMod 31) (AdjoinRoot exampleG₁) (AdjoinRoot.mk exampleG₁ exampleGs) := by
  rw [example_trace_fs_alpha, example_trace_gs_beta]

end Papers.arxiv_2607_01340
