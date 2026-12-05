module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

/-!
# Algebraic Sets, Benchmark Polynomials, Dimensions, and Mixed Hessians

This module formalizes the geometric, polynomial, and differential-algebraic objects of
`arXiv:2609.17082` (*Tight Lower Bounds for Algebraic Communication and Applications*) inside
`namespace Papers.arxiv_2609_17082` under standard Lean axioms:

* **Two-party coordinates, polynomial evaluation, varieties, and threshold sets (§2)**:
  bipartite equivalences `xyEquivSum`, `sumFinEquivFin2n`, `xyEquivFin2n`, concatenation
  `concatVec`, polynomial evaluation `evalXY`, zero sets `zeroSet`, `commonZeroSet`, `zeroSetXY`,
  `commonZeroSetXY`, distinguished sets `distinguishedSet`, `nonzeroSetXY`, real weak and strict
  threshold sets `thresholdSetXY` ($S(p)$) and `strictThresholdSetXY` ($S_{<0}(p)$), constructible
  sets (`IsConstructibleSet`, `IsConstructibleSetXY`), Euclidean boundaries (`euclideanBoundary`,
  `euclideanBoundaryXY`), real semialgebraic dimension (`IsSemialgebraicXY`,
  `semialgebraicDimXY`), and complex algebraic dimension (`complexAlgDim`, `zariskiClosureXY`,
  `complexAlgDimXY`).
* **Canonical benchmark polynomials and sets (§1, §3, §6, §7)**:
  exact equality (`exactEqualitySet`, `eqPoly`, `epsEqPoly`), unordered equality
  (`unorderedEqualitySet`), $k$-sparse difference (`sparseDiffSet`), inner product (`ipPoly`),
  bilinear form (`bfPoly`), hypercube (`hcPoly`, `epsHcPoly`), set intersection (`siPoly`,
  `epsSiPoly`), and scanner problems (`epsL2DistScannerSet`, `bichromaticCollisionScannerSet`,
  `monicFromRoots`, `gcdNontrivialScannerSet`, `resultantEqScannerSet`).
* **Mixed Hessian, bordered Hessian $R_p$, and rational mixed Hessian (§4, §8.2, §8.3)**:
  formal gradients `gradPoly`, `gradX`, `gradY`, polynomial mixed Hessian `mixedHessianPoly` and
  `mixedHessianPolyOverRat`, bordered $(n+1)\times(n+1)$ Hessian `borderedHessianMatrix` and
  determinant `borderedHessianDet`, localization partial derivatives `ratPderiv`, rational mixed
  Hessian `mixedHessianRat`, and rational tuple evaluation `inlRatHom`, `inrRatHom`, `evalRatTuple`.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix ENNReal
open Polynomial MvPolynomial

/-! ### Bipartite coordinate equivalences and polynomial evaluation (§2) -/

/-- Canonical equivalence identifying a pair of `n`-tuples `(X, Y) ∈ F^n × F^n` with an assignment
`Fin n ⊕ Fin n → F` on bipartite variables. -/
@[expose] def xyEquivSum (F : Type*) (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) ≃ (Fin n ⊕ Fin n → F) where
  toFun u := Sum.elim u.1 u.2
  invFun z := (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
  left_inv u := by ext <;> rfl
  right_inv z := by ext k; rcases k with i | j <;> rfl

@[simp]
theorem xyEquivSum_inl (F : Type*) (n : ℕ) (u : (Fin n → F) × (Fin n → F)) (i : Fin n) :
    xyEquivSum F n u (Sum.inl i) = u.1 i :=
  rfl

@[simp]
theorem xyEquivSum_inr (F : Type*) (n : ℕ) (u : (Fin n → F) × (Fin n → F)) (j : Fin n) :
    xyEquivSum F n u (Sum.inr j) = u.2 j :=
  rfl

@[simp]
theorem xyEquivSum_symm_fst (F : Type*) (n : ℕ) (z : Fin n ⊕ Fin n → F) (i : Fin n) :
    ((xyEquivSum F n).symm z).1 i = z (Sum.inl i) :=
  rfl

@[simp]
theorem xyEquivSum_symm_snd (F : Type*) (n : ℕ) (z : Fin n ⊕ Fin n → F) (j : Fin n) :
    ((xyEquivSum F n).symm z).2 j = z (Sum.inr j) :=
  rfl

/-- Canonical index equivalence `(Fin n ⊕ Fin n) ≃ Fin (2 * n)`. -/
@[expose] def sumFinEquivFin2n (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Canonical equivalence identifying `(X, Y) ∈ F^n × F^n` with a concatenated vector in
`F^(2n)`. -/
@[expose] def xyEquivFin2n (F : Type*) (n : ℕ) : ((Fin n → F) × (Fin n → F)) ≃ (Fin (2 * n) → F) :=
  (xyEquivSum F n).trans (Equiv.arrowCongr (sumFinEquivFin2n n) (Equiv.refl F))

@[simp]
theorem xyEquivFin2n_sumFinEquivFin2n_inl {F : Type*} {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) (i : Fin n) :
    xyEquivFin2n F n u (sumFinEquivFin2n n (Sum.inl i)) = u.1 i := by
  simp [xyEquivFin2n, xyEquivSum]

@[simp]
theorem xyEquivFin2n_sumFinEquivFin2n_inr {F : Type*} {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) (j : Fin n) :
    xyEquivFin2n F n u (sumFinEquivFin2n n (Sum.inr j)) = u.2 j := by
  simp [xyEquivFin2n, xyEquivSum]

@[simp]
theorem xyEquivFin2n_comp_sumFinEquivFin2n {F : Type*} {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) :
    xyEquivFin2n F n u ∘ sumFinEquivFin2n n = xyEquivSum F n u := by
  ext k
  rcases k with i | j <;> simp [xyEquivFin2n, xyEquivSum]

@[simp]
theorem xyEquivFin2n_symm_fst {F : Type*} {n : ℕ} (z : Fin (2 * n) → F) (i : Fin n) :
    ((xyEquivFin2n F n).symm z).1 i = z (sumFinEquivFin2n n (Sum.inl i)) :=
  rfl

@[simp]
theorem xyEquivFin2n_symm_snd {F : Type*} {n : ℕ} (z : Fin (2 * n) → F) (j : Fin n) :
    ((xyEquivFin2n F n).symm z).2 j = z (sumFinEquivFin2n n (Sum.inr j)) :=
  rfl

theorem xyEquivSum_xyEquivFin2n_symm {F : Type*} {n : ℕ} (z : Fin (2 * n) → F) :
    xyEquivSum F n ((xyEquivFin2n F n).symm z) = z ∘ sumFinEquivFin2n n := by
  ext k
  rcases k with i | j <;> rfl

/-- Concatenation `X ∘ Y ∈ F^(2n)` of two vectors `X, Y ∈ F^n` (§7). -/
@[expose] def concatVec {F : Type*} {n : ℕ} (x y : Fin n → F) : Fin (2 * n) → F :=
  xyEquivFin2n F n (x, y)

@[simp]
theorem xyEquivFin2n_symm_concatVec {F : Type*} {n : ℕ} (x y : Fin n → F) :
    (xyEquivFin2n F n).symm (concatVec x y) = (x, y) :=
  (xyEquivFin2n F n).symm_apply_apply (x, y)

@[simp]
theorem concatVec_fst_snd {F : Type*} {n : ℕ} (u : (Fin n → F) × (Fin n → F)) :
    concatVec u.1 u.2 = xyEquivFin2n F n u :=
  rfl

@[simp]
theorem concatVec_sumFinEquivFin2n_inl {F : Type*} {n : ℕ} (x y : Fin n → F) (i : Fin n) :
    concatVec x y (sumFinEquivFin2n n (Sum.inl i)) = x i := by
  simp [concatVec]

@[simp]
theorem concatVec_sumFinEquivFin2n_inr {F : Type*} {n : ℕ} (x y : Fin n → F) (j : Fin n) :
    concatVec x y (sumFinEquivFin2n n (Sum.inr j)) = y j := by
  simp [concatVec]

@[simp]
theorem concatVec_castAdd {F : Type*} {n : ℕ} (x y : Fin n → F) (i : Fin n) :
    concatVec x y (Fin.cast (two_mul n).symm (Fin.castAdd n i)) = x i := by
  simp [concatVec, xyEquivFin2n, xyEquivSum, sumFinEquivFin2n]

theorem concatVec_natAdd {F : Type*} {n : ℕ} (x y : Fin n → F) (j : Fin n) :
    concatVec x y (Fin.cast (two_mul n).symm (Fin.natAdd n j)) = y j := by
  have h : Fin.cast (two_mul n).symm (Fin.natAdd n j) = sumFinEquivFin2n n (Sum.inr j) := rfl
  rw [h, concatVec_sumFinEquivFin2n_inr]

/-- Evaluation of a bipartite polynomial `p ∈ F[X_1, …, X_n, Y_1, …, Y_n]` at
`(X, Y) ∈ F^n × F^n`. -/
@[expose] noncomputable def evalXY {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) : F :=
  MvPolynomial.eval (Sum.elim u.1 u.2) p

@[simp]
theorem eval_xyEquivSum {F : Type*} [CommSemiring F] {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial.eval (xyEquivSum F n u) p = evalXY p u :=
  rfl

@[simp]
theorem aeval_xyEquivSum {F : Type*} [CommSemiring F] {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial.aeval (xyEquivSum F n u) p = evalXY p u :=
  congrFun (MvPolynomial.aeval_eq_eval _) p

@[simp]
theorem evalXY_xyEquivSum_symm {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (z : Fin n ⊕ Fin n → F) :
    evalXY p ((xyEquivSum F n).symm z) = MvPolynomial.eval z p := by
  have hz : Sum.elim ((xyEquivSum F n).symm z).1 ((xyEquivSum F n).symm z).2 = z := by
    ext k; rcases k with i | j <;> rfl
  dsimp [evalXY]
  rw [hz]

@[simp]
theorem eval_rename_sumFinEquivFin2n {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    MvPolynomial.eval (xyEquivFin2n F n u) (MvPolynomial.rename (sumFinEquivFin2n n) p) =
      evalXY p u := by
  rw [MvPolynomial.eval_rename, xyEquivFin2n_comp_sumFinEquivFin2n, eval_xyEquivSum]

theorem eval_renameEquiv_sumFinEquivFin2n {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    MvPolynomial.eval (xyEquivFin2n F n u) (MvPolynomial.renameEquiv F (sumFinEquivFin2n n) p) =
      evalXY p u := by
  rw [MvPolynomial.renameEquiv_apply, eval_rename_sumFinEquivFin2n]

theorem eval_renameEquiv_sumFinEquivFin2n_symm {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (z : Fin (2 * n) → F) :
    MvPolynomial.eval z (MvPolynomial.renameEquiv F (sumFinEquivFin2n n) p) =
      evalXY p ((xyEquivFin2n F n).symm z) := by
  obtain ⟨u, rfl⟩ := (xyEquivFin2n F n).surjective z
  simp

@[simp]
theorem evalXY_C {F : Type*} [CommSemiring F] {n : ℕ} (c : F)
    (u : (Fin n → F) × (Fin n → F)) : evalXY (MvPolynomial.C c) u = c := by simp [evalXY]

@[simp]
theorem evalXY_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) : evalXY 0 u = 0 := by simp [evalXY]

@[simp]
theorem evalXY_one {F : Type*} [CommSemiring F] {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) : evalXY 1 u = 1 := by simp [evalXY]

@[simp]
theorem evalXY_natCast {F : Type*} [CommSemiring F] {n : ℕ} (m : ℕ)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (m : MvPolynomial (Fin n ⊕ Fin n) F) u = m := by simp [evalXY]

@[simp]
theorem evalXY_intCast {F : Type*} [CommRing F] {n : ℕ} (m : ℤ)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (m : MvPolynomial (Fin n ⊕ Fin n) F) u = m := by simp [evalXY]

@[simp]
theorem evalXY_X_inl {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n)
    (u : (Fin n → F) × (Fin n → F)) : evalXY (MvPolynomial.X (Sum.inl i)) u = u.1 i := by
  simp [evalXY]

@[simp]
theorem evalXY_X_inr {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin n)
    (u : (Fin n → F) × (Fin n → F)) : evalXY (MvPolynomial.X (Sum.inr j)) u = u.2 j := by
  simp [evalXY]

@[simp]
theorem evalXY_add {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (p + q) u = evalXY p u + evalXY q u := by simp [evalXY]

@[simp]
theorem evalXY_neg {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (-p) u = -evalXY p u := by simp [evalXY]

@[simp]
theorem evalXY_sub {F : Type*} [CommRing F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (p - q) u = evalXY p u - evalXY q u := by simp [evalXY]

@[simp]
theorem evalXY_mul {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (p * q) u = evalXY p u * evalXY q u := by simp [evalXY]

@[simp]
theorem evalXY_pow {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (k : ℕ) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (p ^ k) u = evalXY p u ^ k := by simp [evalXY]

@[simp]
theorem evalXY_sum {F : Type*} [CommSemiring F] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (∑ i ∈ s, f i) u = ∑ i ∈ s, evalXY (f i) u := by simp [evalXY, map_sum]

@[simp]
theorem evalXY_prod {F : Type*} [CommSemiring F] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (∏ i ∈ s, f i) u = ∏ i ∈ s, evalXY (f i) u := by simp [evalXY, map_prod]

@[simp]
theorem evalXY_listProd {F : Type*} [CommSemiring F] {n : ℕ}
    (L : List (MvPolynomial (Fin n ⊕ Fin n) F)) (u : (Fin n → F) × (Fin n → F)) :
    evalXY L.prod u = (L.map fun p ↦ evalXY p u).prod := by simp [evalXY, map_list_prod]

@[simp]
theorem evalXY_rename_inl {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (MvPolynomial.rename Sum.inl p) u = MvPolynomial.eval u.1 p := by
  simp [evalXY, MvPolynomial.eval_rename]

@[simp]
theorem evalXY_rename_inr {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (MvPolynomial.rename Sum.inr p) u = MvPolynomial.eval u.2 p := by
  simp [evalXY, MvPolynomial.eval_rename]

theorem evalXY_aeval {F : Type*} [CommSemiring F] {n : ℕ} {σ : Type*}
    (g : σ → MvPolynomial (Fin n ⊕ Fin n) F) (P : MvPolynomial σ F)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (MvPolynomial.aeval g P) u = MvPolynomial.eval (fun k ↦ evalXY (g k) u) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, evalXY_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, evalXY_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

@[simp]
theorem evalXY_map_ofReal {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    evalXY (MvPolynomial.map Complex.ofRealHom p) (Complex.ofReal ∘ u.1, Complex.ofReal ∘ u.2) =
      Complex.ofReal (evalXY p u) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q k hq => rcases k with i | j <;> simp [hq]

theorem evalXY_det {F : Type*} [CommRing F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin n ⊕ Fin n) F)) (u : (Fin n → F) × (Fin n → F)) :
    evalXY M.det u = (M.map fun p ↦ evalXY p u).det := by
  simp only [evalXY, ← RingHom.mapMatrix_apply, RingHom.map_det]

@[fun_prop]
theorem continuous_evalXY {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Continuous (evalXY p) := by
  have hcont_elim : Continuous (fun u : (Fin n → ℝ) × (Fin n → ℝ) ↦ Sum.elim u.1 u.2) :=
    continuous_pi fun k ↦ by
      rcases k with i | j
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
  exact (MvPolynomial.continuous_eval p).comp hcont_elim

/-! ### Varieties, distinguished sets, threshold sets, constructible sets, and dimension (§2) -/

/-- Zero set $V(p) = \{x \in F^N \mid p(x) = 0\}$ of a polynomial in $N$ variables. -/
@[expose] def zeroSet {F : Type*} [CommSemiring F] {N : ℕ} (p : MvPolynomial (Fin N) F) :
    Set (Fin N → F) :=
  {x | MvPolynomial.eval x p = 0}

@[simp]
theorem mem_zeroSet {F : Type*} [CommSemiring F] {N : ℕ}
    {p : MvPolynomial (Fin N) F} {x : Fin N → F} :
    x ∈ zeroSet p ↔ MvPolynomial.eval x p = 0 :=
  Iff.rfl

theorem isSemialgebraic_zeroSet {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    TauCeti.IsSemialgebraic (zeroSet p) :=
  TauCeti.isSemialgebraic_eval_eq p 0

theorem zeroSet_eq_zeroLocus {N : ℕ} (p : MvPolynomial (Fin N) ℂ) :
    zeroSet p = MvPolynomial.zeroLocus ℂ (Ideal.span {p}) := by
  ext x
  simp only [mem_zeroSet, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  refine ⟨fun hx q hq ↦ ?_, fun hx ↦ hx p (Ideal.mem_span_singleton_self p)⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  simp [hx]

/-- Common zero set $V(p_1, \dots, p_m)$ of a finite family of polynomials in $N$ variables. -/
@[expose] def commonZeroSet {F : Type*} [CommSemiring F] {N m : ℕ}
    (p : Fin m → MvPolynomial (Fin N) F) : Set (Fin N → F) :=
  {x | ∀ j, MvPolynomial.eval x (p j) = 0}

theorem mem_commonZeroSet_iff {F : Type*} [CommSemiring F] {N m : ℕ}
    {p : Fin m → MvPolynomial (Fin N) F} {x : Fin N → F} :
    x ∈ commonZeroSet p ↔ ∀ j, MvPolynomial.eval x (p j) = 0 :=
  Iff.rfl

/-- Distinguished nonzero set $D(p) = \{x \in F^N \mid p(x) \neq 0\}$. -/
@[expose] def distinguishedSet {F : Type*} [CommSemiring F] {N : ℕ} (p : MvPolynomial (Fin N) F) :
    Set (Fin N → F) :=
  {x | MvPolynomial.eval x p ≠ 0}

@[simp]
theorem mem_distinguishedSet {F : Type*} [CommSemiring F] {N : ℕ}
    {p : MvPolynomial (Fin N) F} {x : Fin N → F} :
    x ∈ distinguishedSet p ↔ MvPolynomial.eval x p ≠ 0 :=
  Iff.rfl

/-- Bipartite zero set $V(p) = \{(X, Y) \in F^n \times F^n \mid p(X, Y) = 0\}$ (`main.tex:354`). -/
@[expose] def zeroSetXY {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | evalXY p u = 0}

@[simp]
theorem mem_zeroSetXY {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n ⊕ Fin n) F} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ zeroSetXY p ↔ evalXY p u = 0 :=
  Iff.rfl

theorem image_xyEquivFin2n_zeroSetXY {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    xyEquivFin2n F n '' zeroSetXY p =
      zeroSet (MvPolynomial.renameEquiv F (sumFinEquivFin2n n) p) := by
  ext z
  simp only [Set.mem_image, mem_zeroSetXY, mem_zeroSet, eval_renameEquiv_sumFinEquivFin2n_symm]
  exact ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ by simpa using hu,
    fun hz ↦ ⟨(xyEquivFin2n F n).symm z, hz, (xyEquivFin2n F n).apply_symm_apply z⟩⟩

theorem image_xyEquivSum_zeroSetXY_eq_zeroLocus {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    xyEquivSum ℂ n '' zeroSetXY p = MvPolynomial.zeroLocus ℂ (Ideal.span {p}) := by
  ext z
  simp only [Set.mem_image, mem_zeroSetXY, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.aeval_eq_eval]
  refine ⟨fun ⟨u, hu, hzu⟩ q hq ↦ ?_, fun hz ↦ ?_⟩
  · subst hzu
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    simp [hu]
  · refine ⟨(xyEquivSum ℂ n).symm z, ?_, (xyEquivSum ℂ n).apply_symm_apply z⟩
    simpa using hz p (Ideal.mem_span_singleton_self p)

/-- Bipartite common zero set $V(p_1, \dots, p_m) \subseteq F^n \times F^n$ (`main.tex:350`). -/
@[expose] def commonZeroSetXY {F : Type*} [CommSemiring F] {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n ⊕ Fin n) F) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | ∀ j, evalXY (p j) u = 0}

theorem mem_commonZeroSetXY_iff {F : Type*} [CommSemiring F] {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n ⊕ Fin n) F} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ commonZeroSetXY p ↔ ∀ j, evalXY (p j) u = 0 :=
  Iff.rfl

/-- Bipartite distinguished nonzero set $D(p) = \{(X, Y) \mid p(X, Y) \neq 0\}$ (`main.tex:357`). -/
@[expose] def nonzeroSetXY {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | evalXY p u ≠ 0}

@[simp]
theorem mem_nonzeroSetXY {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n ⊕ Fin n) F} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ nonzeroSetXY p ↔ evalXY p u ≠ 0 :=
  Iff.rfl

/-- Real weak threshold (sublevel) set $S(p) = \{(X, Y) \in \mathbb{R}^n \times \mathbb{R}^n \mid
p(X, Y) \le 0\}$ (`main.tex:361`). -/
@[expose] def thresholdSetXY {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {u | evalXY p u ≤ 0}

@[simp]
theorem mem_thresholdSetXY {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {u : (Fin n → ℝ) × (Fin n → ℝ)} :
    u ∈ thresholdSetXY p ↔ evalXY p u ≤ 0 :=
  Iff.rfl

/-- Real strict threshold set $S_{<0}(p) = \{(X, Y) \in \mathbb{R}^n \times \mathbb{R}^n \mid
p(X, Y) < 0\}$ (Remark 5.7, `main.tex:1484`). -/
@[expose] def strictThresholdSetXY {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {u | evalXY p u < 0}

@[simp]
theorem mem_strictThresholdSetXY {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {u : (Fin n → ℝ) × (Fin n → ℝ)} :
    u ∈ strictThresholdSetXY p ↔ evalXY p u < 0 :=
  Iff.rfl

/-- **Constructible set** over $\mathbb{C}$ (Definition 2.1, `main.tex:366-374`): a finite union of
locally closed sets $\{z \mid f_1(z) = \dots = f_k(z) = 0 \wedge g(z) \neq 0\}$. -/
@[expose] def IsConstructibleSet {σ : Type*} (W : Set (σ → ℂ)) : Prop :=
  ∃ (m : ℕ) (k : Fin m → ℕ) (f : ∀ i : Fin m, Fin (k i) → MvPolynomial σ ℂ)
    (g : Fin m → MvPolynomial σ ℂ),
    W = ⋃ i : Fin m,
      {z : σ → ℂ | (∀ j : Fin (k i), MvPolynomial.eval z (f i j) = 0) ∧
        MvPolynomial.eval z (g i) ≠ 0}

/-- Constructible subset of $\mathbb{C}^n \times \mathbb{C}^n$. -/
@[expose] def IsConstructibleSetXY {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) : Prop :=
  IsConstructibleSet (xyEquivSum ℂ n '' S)

/-- Open Euclidean ball $B_r(x) \subseteq \mathbb{R}^N$ of radius $r$ centered at $x$. -/
@[expose] def euclBall {N : ℕ} (x : Fin N → ℝ) (r : ℝ) : Set (Fin N → ℝ) :=
  {y | Real.sqrt (∑ i : Fin N, (y i - x i) ^ 2) < r}

@[simp]
theorem mem_euclBall {N : ℕ} {x y : Fin N → ℝ} {r : ℝ} :
    y ∈ euclBall x r ↔ Real.sqrt (∑ i : Fin N, (y i - x i) ^ 2) < r :=
  Iff.rfl

/-- **Euclidean boundary** $\partial S$ of $S \subseteq \mathbb{R}^N$ (Definition 2.2,
`main.tex:376-382`): points every open Euclidean ball around which meets both $S$ and
$\mathbb{R}^N \setminus S$. -/
@[expose] def euclideanBoundary {N : ℕ} (S : Set (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {x | ∀ r : ℝ, 0 < r → (euclBall x r ∩ S).Nonempty ∧ (euclBall x r ∩ Sᶜ).Nonempty}

theorem mem_euclideanBoundary_iff {N : ℕ} {S : Set (Fin N → ℝ)} {x : Fin N → ℝ} :
    x ∈ euclideanBoundary S ↔
      ∀ r : ℝ, 0 < r → (euclBall x r ∩ S).Nonempty ∧ (euclBall x r ∩ Sᶜ).Nonempty :=
  Iff.rfl

/-- Open Euclidean ball in $\mathbb{R}^n \times \mathbb{R}^n$. -/
@[expose] def euclBallXY {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) (r : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {v | Real.sqrt ((∑ i : Fin n, (v.1 i - u.1 i) ^ 2) +
    (∑ j : Fin n, (v.2 j - u.2 j) ^ 2)) < r}

@[simp]
theorem mem_euclBallXY {n : ℕ} {u v : (Fin n → ℝ) × (Fin n → ℝ)} {r : ℝ} :
    v ∈ euclBallXY u r ↔
      Real.sqrt ((∑ i : Fin n, (v.1 i - u.1 i) ^ 2) + (∑ j : Fin n, (v.2 j - u.2 j) ^ 2)) < r :=
  Iff.rfl

/-- Euclidean boundary $\partial S$ of $S \subseteq \mathbb{R}^n \times \mathbb{R}^n$. -/
@[expose] def euclideanBoundaryXY {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {u | ∀ r : ℝ, 0 < r → (euclBallXY u r ∩ S).Nonempty ∧ (euclBallXY u r ∩ Sᶜ).Nonempty}

theorem mem_euclideanBoundaryXY_iff {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {u : (Fin n → ℝ) × (Fin n → ℝ)} :
    u ∈ euclideanBoundaryXY S ↔
      ∀ r : ℝ, 0 < r → (euclBallXY u r ∩ S).Nonempty ∧ (euclBallXY u r ∩ Sᶜ).Nonempty :=
  Iff.rfl

/-- Semialgebraicity of a subset $S \subseteq \mathbb{R}^n \times \mathbb{R}^n$ via
`TauCeti.IsSemialgebraic`. -/
@[expose] def IsSemialgebraicXY {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  TauCeti.IsSemialgebraic (xyEquivFin2n ℝ n '' S)

/-- Semialgebraic dimension of $S \subseteq \mathbb{R}^n \times \mathbb{R}^n$ via
`TauCeti.semialgebraicDim`. -/
@[expose] noncomputable def semialgebraicDimXY {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    WithBot ℕ∞ :=
  TauCeti.semialgebraicDim (xyEquivFin2n ℝ n '' S)

@[simp]
theorem semialgebraicDimXY_empty (n : ℕ) :
    semialgebraicDimXY (∅ : Set ((Fin n → ℝ) × (Fin n → ℝ))) = ⊥ := by
  simp [semialgebraicDimXY]

theorem semialgebraicDimXY_mono {n : ℕ} {S T : Set ((Fin n → ℝ) × (Fin n → ℝ))} (h : S ⊆ T) :
    semialgebraicDimXY S ≤ semialgebraicDimXY T :=
  TauCeti.semialgebraicDim_mono (Set.image_mono h)

theorem semialgebraicDimXY_eq_of_image_eq {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {T : Set (Fin (2 * n) → ℝ)} (h : xyEquivFin2n ℝ n '' S = T) :
    semialgebraicDimXY S = TauCeti.semialgebraicDim T :=
  congrArg TauCeti.semialgebraicDim h

theorem isSemialgebraicXY_zeroSetXY {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    IsSemialgebraicXY (zeroSetXY p) := by
  dsimp [IsSemialgebraicXY]
  rw [image_xyEquivFin2n_zeroSetXY]
  exact isSemialgebraic_zeroSet _

theorem isSemialgebraicXY_zeroSetXY_inter {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    IsSemialgebraicXY (zeroSetXY p ∩ zeroSetXY q) := by
  dsimp [IsSemialgebraicXY]
  rw [Set.image_inter (xyEquivFin2n ℝ n).injective,
    image_xyEquivFin2n_zeroSetXY, image_xyEquivFin2n_zeroSetXY]
  exact (isSemialgebraic_zeroSet _).inter (isSemialgebraic_zeroSet _)

theorem semialgebraicDimXY_union {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (hS : IsSemialgebraicXY S) (T : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    semialgebraicDimXY (S ∪ T) = max (semialgebraicDimXY S) (semialgebraicDimXY T) := by
  dsimp [semialgebraicDimXY, IsSemialgebraicXY] at hS ⊢
  rw [Set.image_union, hS.semialgebraicDim_union]

/-- Complex algebraic dimension $\dim W = \dim \overline{W}$ of a subset $W \subseteq
\mathbb{C}^\sigma$, defined as the Krull dimension of $\mathbb{C}[X_\sigma] / I(W)$. -/
@[expose] noncomputable def complexAlgDim {σ : Type*} (W : Set (σ → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ ℂ ⧸ MvPolynomial.vanishingIdeal ℂ W)

theorem complexAlgDim_eq_of_vanishingIdeal_eq {σ : Type*} {W : Set (σ → ℂ)}
    {I : Ideal (MvPolynomial σ ℂ)} (h : MvPolynomial.vanishingIdeal ℂ W = I) :
    complexAlgDim W = ringKrullDim (MvPolynomial σ ℂ ⧸ I) :=
  congrArg (fun J ↦ ringKrullDim (MvPolynomial σ ℂ ⧸ J)) h

/-- Zariski closure $\overline{S} \subseteq \mathbb{C}^n \times \mathbb{C}^n$ via
`MvPolynomial.zariskiClosure`. -/
@[expose] noncomputable def zariskiClosureXY {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  (xyEquivSum ℂ n).symm '' MvPolynomial.zariskiClosure ℂ (xyEquivSum ℂ n '' S)

/-- Complex algebraic dimension of $S \subseteq \mathbb{C}^n \times \mathbb{C}^n$. -/
@[expose] noncomputable def complexAlgDimXY {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    WithBot ℕ∞ :=
  complexAlgDim (xyEquivSum ℂ n '' S)

theorem complexAlgDimXY_eq_of_vanishingIdeal_eq {n : ℕ} {S : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {I : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)}
    (h : MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' S) = I) :
    complexAlgDimXY S = ringKrullDim (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ I) :=
  complexAlgDim_eq_of_vanishingIdeal_eq h

/-! ### Canonical communication problems (§1, §3, §6, §7) -/

/-- Exact equality set $V(X - Y) = \{(X, X) \mid X \in F^n\}$ (`main.tex:170`). -/
@[expose] def exactEqualitySet (F : Type*) (n : ℕ) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | u.1 = u.2}

@[simp]
theorem mem_exactEqualitySet {F : Type*} {n : ℕ} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ exactEqualitySet F n ↔ u.1 = u.2 :=
  Iff.rfl

/-- Equality polynomial $\mathsf{EQ}_n(X, Y) = \sum_{i=1}^n (X_i - Y_i)^2$
(`main.tex:494, 1607`). -/
@[expose] noncomputable def eqPoly (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2

@[simp]
theorem evalXY_eqPoly {F : Type*} [CommRing F] {n : ℕ} (u : (Fin n → F) × (Fin n → F)) :
    evalXY (eqPoly F n) u = ∑ i : Fin n, (u.1 i - u.2 i) ^ 2 := by
  simp [eqPoly]

@[simp]
theorem map_eqPoly {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (n : ℕ) :
    MvPolynomial.map f (eqPoly F n) = eqPoly K n := by
  simp [eqPoly, map_sum, map_pow, map_sub]

/-- Perturbed $\varepsilon$-equality polynomial $\mathsf{EQ}_{n,\varepsilon} = \mathsf{EQ}_n -
\varepsilon$ (`main.tex:1609`). -/
@[expose] noncomputable def epsEqPoly (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  eqPoly F n - MvPolynomial.C ε

@[simp]
theorem evalXY_epsEqPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (epsEqPoly F n ε) u = (∑ i : Fin n, (u.1 i - u.2 i) ^ 2) - ε := by
  simp [epsEqPoly]

@[simp]
theorem map_epsEqPoly {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (n : ℕ) (ε : F) :
    MvPolynomial.map f (epsEqPoly F n ε) = epsEqPoly K n (f ε) := by
  simp [epsEqPoly, map_sub]

theorem epsEqPoly_eq_sum_sub (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    epsEqPoly F n ε =
      (∑ i : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2) -
        MvPolynomial.C ε := by
  rw [epsEqPoly, eqPoly]

/-- Unordered equality set $V(\mathsf{UEQ}_n) = \{(X, Y) \mid \exists \sigma \in S_n,\ \forall i,\
X_i = Y_{\sigma(i)}\}$ (`main.tex:637`). -/
@[expose] def unorderedEqualitySet (F : Type*) (n : ℕ) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, u.1 i = u.2 (σ i)}

theorem mem_unorderedEqualitySet_iff {F : Type*} {n : ℕ} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ unorderedEqualitySet F n ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, u.1 i = u.2 (σ i) :=
  Iff.rfl

/-- $k$-sparse difference set $V(\mathsf{SD}_{n,k}) = \{(X, Y) \mid \#\{i \mid X_i \neq Y_i\}
\le k\}$ (`main.tex:807`). -/
@[expose] def sparseDiffSet (F : Type*) (n k : ℕ) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | ∃ T : Finset (Fin n), T.card ≤ k ∧ ∀ i : Fin n, u.1 i ≠ u.2 i → i ∈ T}

theorem mem_sparseDiffSet_iff {F : Type*} {n k : ℕ} {u : (Fin n → F) × (Fin n → F)} :
    u ∈ sparseDiffSet F n k ↔
      ∃ T : Finset (Fin n), T.card ≤ k ∧ ∀ i : Fin n, u.1 i ≠ u.2 i → i ∈ T :=
  Iff.rfl

/-- Inner product polynomial $\mathsf{IP}_n(X, Y) = \sum_{i=1}^n X_i Y_i$ (`main.tex:130, 451`). -/
@[expose] noncomputable def ipPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

@[simp]
theorem evalXY_ipPoly {F : Type*} [CommSemiring F] {n : ℕ} (u : (Fin n → F) × (Fin n → F)) :
    evalXY (ipPoly F n) u = ∑ i : Fin n, u.1 i * u.2 i := by
  simp [ipPoly]

theorem ipPoly_succ (F : Type*) [CommSemiring F] (n : ℕ) :
    ipPoly F (n + 1) =
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
        ∑ i : Fin n, MvPolynomial.X (Sum.inl i.succ) * MvPolynomial.X (Sum.inr i.succ) := by
  simp [ipPoly, Fin.sum_univ_succ]

@[simp]
theorem pderiv_inl_ipPoly {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv (Sum.inl i) (ipPoly F n) = MvPolynomial.X (Sum.inr i) := by
  classical
  simp only [ipPoly, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  · intro j _ hji
    have h1 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
    have h2 : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl i := Sum.inr_ne_inl
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, h1, h2]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem pderiv_inr_ipPoly {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin n) :
    MvPolynomial.pderiv (Sum.inr j) (ipPoly F n) = MvPolynomial.X (Sum.inl j) := by
  classical
  simp only [ipPoly, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  · intro i _ hij
    have h1 : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
    have h2 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, h1, h2]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Bilinear form polynomial $\mathsf{BF}_{n,A}(X, Y) = X^T A Y = \sum_{i,j} A_{ij} X_i Y_j$
(`main.tex:1000`). -/
@[expose] noncomputable def bfPoly {F : Type*} [CommSemiring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.C (A i j) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)

@[simp]
theorem evalXY_bfPoly {F : Type*} [CommSemiring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (bfPoly A) u = ∑ i : Fin n, ∑ j : Fin n, A i j * u.1 i * u.2 j := by
  simp [bfPoly]

/-- Hypercube polynomial $\mathsf{HC}_n(X, Y) = \sum_{i=1}^n ((X_i - Y_i)^2 - 1)^2$
(`main.tex:1710`). -/
@[expose] noncomputable def hcPoly (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∑ i : Fin n, ((MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2 - 1) ^ 2

@[simp]
theorem evalXY_hcPoly {F : Type*} [CommRing F] {n : ℕ} (u : (Fin n → F) × (Fin n → F)) :
    evalXY (hcPoly F n) u = ∑ i : Fin n, ((u.1 i - u.2 i) ^ 2 - 1) ^ 2 := by
  simp [hcPoly]

@[simp]
theorem map_hcPoly {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (n : ℕ) :
    MvPolynomial.map f (hcPoly F n) = hcPoly K n := by
  simp [hcPoly, map_sum, map_pow, map_sub]

/-- Perturbed $\varepsilon$-hypercube polynomial $\mathsf{HC}_{n,\varepsilon} = \mathsf{HC}_n -
\varepsilon$ (`main.tex:1713`). -/
@[expose] noncomputable def epsHcPoly (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  hcPoly F n - MvPolynomial.C ε

@[simp]
theorem evalXY_epsHcPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (epsHcPoly F n ε) u = (∑ i : Fin n, ((u.1 i - u.2 i) ^ 2 - 1) ^ 2) - ε := by
  simp [epsHcPoly]

@[simp]
theorem map_epsHcPoly {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) (n : ℕ) (ε : F) :
    MvPolynomial.map f (epsHcPoly F n ε) = epsHcPoly K n (f ε) := by
  simp [epsHcPoly, map_sub]

theorem epsHcPoly_eq_sum_sub (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    epsHcPoly F n ε =
      (∑ i : Fin n, ((MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2 - 1) ^ 2) -
        MvPolynomial.C ε := by
  rw [epsHcPoly, hcPoly]

/-- Set-intersection polynomial $\mathsf{SI}_n(X, Y) = \prod_{i=1}^n \prod_{j=1}^n (X_i - Y_j)$
(`main.tex:1976`). -/
@[expose] noncomputable def siPoly (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  ∏ i : Fin n, ∏ j : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr j))

@[simp]
theorem evalXY_siPoly {F : Type*} [CommRing F] {n : ℕ} (u : (Fin n → F) × (Fin n → F)) :
    evalXY (siPoly F n) u = ∏ i : Fin n, ∏ j : Fin n, (u.1 i - u.2 j) := by
  simp [siPoly]

theorem siPoly_eq_prod_univ (F : Type*) [CommRing F] (n : ℕ) :
    siPoly F n =
      ∏ p : Fin n × Fin n, (MvPolynomial.X (Sum.inl p.1) - MvPolynomial.X (Sum.inr p.2)) := by
  dsimp [siPoly]
  rw [← Finset.univ_product_univ, Finset.prod_product]

theorem algebraMap_siPoly {F R : Type*} [CommRing F] [CommRing R] {n : ℕ}
    [Algebra (MvPolynomial (Fin n ⊕ Fin n) F) R] :
    algebraMap (MvPolynomial (Fin n ⊕ Fin n) F) R (siPoly F n) =
      ∏ i : Fin n, ∏ j : Fin n,
        (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F) R (MvPolynomial.X (Sum.inl i)) -
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) F) R (MvPolynomial.X (Sum.inr j))) := by
  simp [siPoly, map_prod, map_sub]

@[simp]
theorem aeval_siPoly {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] {n : ℕ}
    (g : Fin n ⊕ Fin n → R) :
    MvPolynomial.aeval g (siPoly F n) =
      ∏ i : Fin n, ∏ j : Fin n, (g (Sum.inl i) - g (Sum.inr j)) := by
  simp [siPoly, map_prod, map_sub]

@[simp]
theorem eval_siPoly {F : Type*} [CommRing F] {n : ℕ} (g : Fin n ⊕ Fin n → F) :
    MvPolynomial.eval g (siPoly F n) =
      ∏ i : Fin n, ∏ j : Fin n, (g (Sum.inl i) - g (Sum.inr j)) := by
  simp [siPoly, map_prod, map_sub]

/-- Perturbed $\varepsilon$-SI polynomial $\mathsf{SI}_{n,\varepsilon} = \mathsf{SI}_n -
\varepsilon$ (`main.tex:1978`). -/
@[expose] noncomputable def epsSiPoly (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    MvPolynomial (Fin n ⊕ Fin n) F :=
  siPoly F n - MvPolynomial.C ε

@[simp]
theorem evalXY_epsSiPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F)
    (u : (Fin n → F) × (Fin n → F)) :
    evalXY (epsSiPoly F n ε) u = (∏ i : Fin n, ∏ j : Fin n, (u.1 i - u.2 j)) - ε := by
  simp [epsSiPoly]

@[simp]
theorem aeval_epsSiPoly {F R : Type*} [CommRing F] [CommRing R] [Algebra F R] {n : ℕ}
    (ε : F) (g : Fin n ⊕ Fin n → R) :
    MvPolynomial.aeval g (epsSiPoly F n ε) =
      MvPolynomial.aeval g (siPoly F n) - algebraMap F R ε := by
  simp [epsSiPoly, map_sub]

@[simp]
theorem eval_epsSiPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (g : Fin n ⊕ Fin n → F) :
    MvPolynomial.eval g (epsSiPoly F n ε) = MvPolynomial.eval g (siPoly F n) - ε := by
  simp [epsSiPoly, map_sub]

@[simp]
theorem pderiv_epsSiPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (k : Fin n ⊕ Fin n) :
    MvPolynomial.pderiv k (epsSiPoly F n ε) = MvPolynomial.pderiv k (siPoly F n) := by
  simp [epsSiPoly]

theorem epsSiPoly_add_C (F : Type*) [CommRing F] (n : ℕ) (ε : F) :
    epsSiPoly F n ε + MvPolynomial.C ε = siPoly F n :=
  sub_add_cancel _ _

/-- Scanner problem: $\varepsilon$-$\ell_2$-distance $\{\alpha \circ \beta \in \mathbb{R}^{2n} \mid
\ell_2(\alpha, \beta) \le \varepsilon\}$ (`main.tex:2198`). -/
@[expose] def epsL2DistScannerSet (n : ℕ) (ε : ℝ) : Set (Fin (2 * n) → ℝ) :=
  {z | let u := (xyEquivFin2n ℝ n).symm z
    Real.sqrt (∑ i : Fin n, (u.1 i - u.2 i) ^ 2) ≤ ε}

@[simp]
theorem mem_epsL2DistScannerSet {n : ℕ} {ε : ℝ} {z : Fin (2 * n) → ℝ} :
    z ∈ epsL2DistScannerSet n ε ↔
      Real.sqrt (∑ i : Fin n,
        (((xyEquivFin2n ℝ n).symm z).1 i - ((xyEquivFin2n ℝ n).symm z).2 i) ^ 2) ≤ ε :=
  Iff.rfl

/-- Scanner problem: bichromatic collision $\{\alpha \circ \beta \in F^{2n} \mid \exists i, j,\
\alpha_i = \beta_j\}$ (`main.tex:2202`). -/
@[expose] def bichromaticCollisionScannerSet (F : Type*) (n : ℕ) : Set (Fin (2 * n) → F) :=
  {z | let u := (xyEquivFin2n F n).symm z
    ∃ i j : Fin n, u.1 i = u.2 j}

theorem mem_bichromaticCollisionScannerSet_iff {F : Type*} {n : ℕ} {z : Fin (2 * n) → F} :
    z ∈ bichromaticCollisionScannerSet F n ↔
      ∃ i j : Fin n, ((xyEquivFin2n F n).symm z).1 i = ((xyEquivFin2n F n).symm z).2 j :=
  Iff.rfl

/-- Univariate monic polynomial $\prod_{i=1}^n (t - \alpha_i)$ represented by its root tuple
$\alpha \in F^n$ (`main.tex:2216`). -/
@[expose] noncomputable def monicFromRoots {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) : F[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

@[simp]
theorem monicFromRoots_zero {F : Type*} [CommRing F] (α : Fin 0 → F) :
    monicFromRoots α = 1 := by
  simp [monicFromRoots]

theorem monicFromRoots_succ {F : Type*} [CommRing F] {n : ℕ} (α : Fin (n + 1) → F) :
    monicFromRoots α =
      (Polynomial.X - Polynomial.C (α 0)) * monicFromRoots (α ∘ Fin.succ) := by
  simp [monicFromRoots, Fin.prod_univ_succ]

@[simp]
theorem eval_monicFromRoots {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) (x : F) :
    (monicFromRoots α).eval x = ∏ i : Fin n, (x - α i) := by
  simp [monicFromRoots, Polynomial.eval_prod]

/-- Scanner problem: nontrivial GCD on root-represented monic polynomials over $\mathbb{C}$
($\gcd(f, g) \neq 1$, i.e., $\neg \mathrm{IsCoprime}(f, g)$; `main.tex:2219`). -/
@[expose] def gcdNontrivialScannerSet (n : ℕ) : Set (Fin (2 * n) → ℂ) :=
  {z | let u := (xyEquivFin2n ℂ n).symm z
    ¬ IsCoprime (monicFromRoots u.1) (monicFromRoots u.2)}

@[simp]
theorem mem_gcdNontrivialScannerSet {n : ℕ} {z : Fin (2 * n) → ℂ} :
    z ∈ gcdNontrivialScannerSet n ↔
      ¬ IsCoprime (monicFromRoots ((xyEquivFin2n ℂ n).symm z).1)
        (monicFromRoots ((xyEquivFin2n ℂ n).symm z).2) :=
  Iff.rfl

/-- Scanner problem: resultant equality $\mathrm{Resultant}(f, g) = \varepsilon$ on root-represented
monic polynomials over $\mathbb{C}$ (`main.tex:2223`). -/
@[expose] def resultantEqScannerSet (n : ℕ) (ε : ℂ) : Set (Fin (2 * n) → ℂ) :=
  {z | let u := (xyEquivFin2n ℂ n).symm z
    Polynomial.resultant (monicFromRoots u.1) (monicFromRoots u.2) = ε}

@[simp]
theorem mem_resultantEqScannerSet {n : ℕ} {ε : ℂ} {z : Fin (2 * n) → ℂ} :
    z ∈ resultantEqScannerSet n ε ↔
      Polynomial.resultant (monicFromRoots ((xyEquivFin2n ℂ n).symm z).1)
        (monicFromRoots ((xyEquivFin2n ℂ n).symm z).2) = ε :=
  Iff.rfl

/-- Exact identity $\mathrm{Resultant}(\prod_i (t - \alpha_i), \prod_j (t - \beta_j)) =
\mathsf{SI}_n(\alpha, \beta)$ (`main.tex:2233`). -/
theorem resultant_monicFromRoots_eq_evalXY_siPoly {F : Type*} [Field F] {n : ℕ}
    (α β : Fin n → F) :
    Polynomial.resultant (monicFromRoots α) (monicFromRoots β) =
      evalXY (siPoly F n) (α, β) := by
  dsimp [monicFromRoots]
  have hlc : ∏ i ∈ (Finset.univ : Finset (Fin n)),
      (Polynomial.X - Polynomial.C (α i)).leadingCoeff ≠ 0 := by
    rw [Finset.prod_eq_one fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).leadingCoeff]
    exact one_ne_zero
  rw [Polynomial.resultant_prod_left Finset.univ (fun i ↦ Polynomial.X - Polynomial.C (α i))
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (β j))) _ hlc le_rfl]
  simp only [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    evalXY_siPoly]

/-- Two root-represented monic polynomials over a field have nontrivial GCD
($\neg\mathrm{IsCoprime}$) if and only if they share a root (`main.tex:2233`). -/
theorem not_isCoprime_monicFromRoots_iff {F : Type*} [Field F] {n : ℕ} (α β : Fin n → F) :
    ¬ IsCoprime (monicFromRoots α) (monicFromRoots β) ↔ ∃ i j : Fin n, α i = β j := by
  refine ⟨fun hnc ↦ ?_, fun ⟨i, j, hij⟩ hcop ↦ ?_⟩
  · by_contra hdisj
    push Not at hdisj
    apply hnc
    dsimp [monicFromRoots]
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    have hsub : α i - β j ≠ 0 := sub_ne_zero.mpr (hdisj i j)
    refine ⟨-Polynomial.C (α i - β j)⁻¹, Polynomial.C (α i - β j)⁻¹, ?_⟩
    have hinv : Polynomial.C (α i - β j)⁻¹ * Polynomial.C (α i - β j) = (1 : Polynomial F) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hsub, Polynomial.C_1]
    calc -Polynomial.C (α i - β j)⁻¹ * (Polynomial.X - Polynomial.C (α i)) +
          Polynomial.C (α i - β j)⁻¹ * (Polynomial.X - Polynomial.C (β j))
        = Polynomial.C (α i - β j)⁻¹ * (Polynomial.C (α i) - Polynomial.C (β j)) := by ring
      _ = Polynomial.C (α i - β j)⁻¹ * (Polynomial.C (α i - β j)) := by rw [Polynomial.C_sub]
      _ = 1 := hinv
  · have hdvd1 : Polynomial.X - Polynomial.C (α i) ∣ monicFromRoots α :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd2 : Polynomial.X - Polynomial.C (α i) ∣ monicFromRoots β := by
      rw [hij]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hu : IsUnit (Polynomial.X - Polynomial.C (α i)) :=
      hcop.isUnit_of_dvd' hdvd1 hdvd2
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact Nat.one_ne_zero hdeg

theorem gcdNontrivialScannerSet_eq_bichromaticCollision (n : ℕ) :
    gcdNontrivialScannerSet n = bichromaticCollisionScannerSet ℂ n := by
  ext z
  simp [gcdNontrivialScannerSet, bichromaticCollisionScannerSet,
    not_isCoprime_monicFromRoots_iff]

theorem resultantEqScannerSet_eq_image_zeroSetXY_epsSiPoly (n : ℕ) (ε : ℂ) :
    resultantEqScannerSet n ε = xyEquivFin2n ℂ n '' zeroSetXY (epsSiPoly ℂ n ε) := by
  ext z
  simp only [resultantEqScannerSet, Set.mem_ofPred, Set.mem_image, zeroSetXY, epsSiPoly,
    evalXY_sub, evalXY_C, sub_eq_zero, resultant_monicFromRoots_eq_evalXY_siPoly]
  exact ⟨fun h ↦ ⟨(xyEquivFin2n ℂ n).symm z, h, (xyEquivFin2n ℂ n).apply_symm_apply z⟩,
    fun ⟨u, hu, hzu⟩ ↦ by subst hzu; rwa [(xyEquivFin2n ℂ n).symm_apply_apply]⟩

/-! ### Mixed Hessian, bordered Hessian $R_p$, and rational mixed Hessian (§4, §8.2, §8.3) -/

@[simp]
theorem map_pderiv_eq {F K σ : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    (k : σ) (p : MvPolynomial σ F) :
    MvPolynomial.map f (MvPolynomial.pderiv k p) =
      MvPolynomial.pderiv k (MvPolynomial.map f p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => rw [map_add, map_add, map_add, map_add, hq, hr]
  | mul_X q w hq =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, hq]
    by_cases hwk : w = k
    · subst hwk; simp
    · simp [MvPolynomial.pderiv_X, hwk]

theorem pderiv_renameEquiv {F σ τ : Type*} [CommSemiring F] (e : σ ≃ τ)
    (k : σ) (p : MvPolynomial σ F) :
    MvPolynomial.pderiv (e k) (MvPolynomial.renameEquiv F e p) =
      MvPolynomial.renameEquiv F e (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => rw [map_add, map_add, map_add, map_add, hq, hr]
  | mul_X q w hq =>
    simp only [map_mul, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X] at hq ⊢
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.rename_X, hq]
    by_cases hwk : w = k
    · subst hwk; simp
    · have hew : e w ≠ e k := fun h ↦ hwk (e.injective h)
      simp [MvPolynomial.pderiv_X, hwk, hew]

theorem hasDerivAt_eval_update {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ)
    (z : σ → ℝ) (i₀ : σ) (s : ℝ) :
    HasDerivAt (fun s' ↦ MvPolynomial.eval (Function.update z i₀ (z i₀ + s')) p)
      (MvPolynomial.eval (Function.update z i₀ (z i₀ + s)) (MvPolynomial.pderiv i₀ p)) s := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const s c
  | add q₁ q₂ h1 h2 =>
    convert h1.add h2 using 1
    · funext s'; simp
    · simp
  | mul_X q j hq =>
    have hcoord :
        HasDerivAt (fun s' ↦ Function.update z i₀ (z i₀ + s') j)
          (if j = i₀ then 1 else 0) s := by
      by_cases hji : j = i₀
      · simp only [hji, ↓reduceIte]
        simpa using (hasDerivAt_id s).const_add (z i₀)
      · simp only [hji, ↓reduceIte]
        simpa [Function.update_of_ne hji] using hasDerivAt_const s (z j)
    convert hq.mul hcoord using 1
    · funext s'; simp
    · by_cases hji : j = i₀
      · simp only [hji, ↓reduceIte]
        simp [Derivation.leibniz]
        ring
      · simp only [hji, ↓reduceIte]
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, hji]
        ring

theorem hasDerivAt_evalXY_update_fst {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) (i₀ : Fin n) (s : ℝ) :
    HasDerivAt (fun s' ↦ evalXY p (Function.update u.1 i₀ (u.1 i₀ + s'), u.2))
      (evalXY (MvPolynomial.pderiv (Sum.inl i₀) p)
        (Function.update u.1 i₀ (u.1 i₀ + s), u.2)) s := by
  have heq (s' : ℝ) :
      Sum.elim (Function.update u.1 i₀ (u.1 i₀ + s')) u.2 =
        Function.update (Sum.elim u.1 u.2) (Sum.inl i₀)
          (Sum.elim u.1 u.2 (Sum.inl i₀) + s') := by
    ext k
    rcases k with i | j
    · by_cases hi : i = i₀ <;> simp [Function.update_apply, hi]
    · simp
  simpa only [evalXY, heq] using
    hasDerivAt_eval_update p (Sum.elim u.1 u.2) (Sum.inl i₀) s

theorem hasDerivAt_evalXY_update_snd {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) (j₀ : Fin n) (s : ℝ) :
    HasDerivAt (fun s' ↦ evalXY p (u.1, Function.update u.2 j₀ (u.2 j₀ + s')))
      (evalXY (MvPolynomial.pderiv (Sum.inr j₀) p)
        (u.1, Function.update u.2 j₀ (u.2 j₀ + s))) s := by
  have heq (s' : ℝ) :
      Sum.elim u.1 (Function.update u.2 j₀ (u.2 j₀ + s')) =
        Function.update (Sum.elim u.1 u.2) (Sum.inr j₀)
          (Sum.elim u.1 u.2 (Sum.inr j₀) + s') := by
    ext k
    rcases k with i | j
    · simp
    · by_cases hj : j = j₀ <;> simp [Function.update_apply, hj]
  simpa only [evalXY, heq] using
    hasDerivAt_eval_update p (Sum.elim u.1 u.2) (Sum.inr j₀) s

/-- Formal gradient $\nabla p = (\partial p / \partial x_1, \dots, \partial p / \partial x_N)$. -/
@[expose] noncomputable def gradPoly {F : Type*} [CommSemiring F] {σ : Type*}
    (p : MvPolynomial σ F) : σ → MvPolynomial σ F :=
  fun i ↦ MvPolynomial.pderiv i p

@[simp]
theorem eval_gradPoly {F : Type*} [CommSemiring F] {σ : Type*}
    (p : MvPolynomial σ F) (i : σ) (x : σ → F) :
    MvPolynomial.eval x (gradPoly p i) = MvPolynomial.eval x (MvPolynomial.pderiv i p) :=
  rfl

/-- Partial gradient $\nabla_X p \in F[X, Y]^n$ with respect to Alice's variables
(`main.tex:239`). -/
@[expose] noncomputable def gradX {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) : Fin n → MvPolynomial (Fin n ⊕ Fin n) F :=
  fun i ↦ MvPolynomial.pderiv (Sum.inl i) p

@[simp]
theorem gradX_C {F : Type*} [CommSemiring F] {n : ℕ} (c : F) (i : Fin n) :
    gradX (MvPolynomial.C c : MvPolynomial (Fin n ⊕ Fin n) F) i = 0 := by
  simp [gradX]

@[simp]
theorem gradX_add {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (i : Fin n) :
    gradX (p + q) i = gradX p i + gradX q i := by
  simp [gradX]

@[simp]
theorem gradX_sub {F : Type*} [CommRing F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (i : Fin n) :
    gradX (p - q) i = gradX p i - gradX q i := by
  simp [gradX]

theorem gradX_mul {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (i : Fin n) :
    gradX (p * q) i = p * gradX q i + q * gradX p i := by
  simp [gradX, Derivation.leibniz, smul_eq_mul]

theorem gradX_pow {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (m : ℕ) (i : Fin n) :
    gradX (p ^ m) i = (m : MvPolynomial (Fin n ⊕ Fin n) F) * p ^ (m - 1) * gradX p i := by
  induction m with
  | zero => simp [gradX]
  | succ d ih =>
    rcases d with _ | d
    · simp [gradX]
    · rw [pow_succ, gradX_mul, ih]
      push_cast
      ring

@[simp]
theorem map_gradX {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K) {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (i : Fin n) :
    MvPolynomial.map f (gradX p i) = gradX (MvPolynomial.map f p) i :=
  map_pderiv_eq f (Sum.inl i) p

@[simp]
theorem gradX_rename_inr {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (i : Fin n) :
    gradX (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p) i = 0 := by
  dsimp [gradX]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q j hq =>
    have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl i := Sum.inr_ne_inl
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, hne, hq]

@[simp]
theorem gradX_epsEqPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (i : Fin n) :
    gradX (epsEqPoly F n ε) i =
      2 * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) := by
  classical
  simp only [epsEqPoly, eqPoly, gradX, map_sub, MvPolynomial.pderiv_C, sub_zero, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [sq, Derivation.leibniz]
    ring
  · intro j _ hji
    have h1 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, h1]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem gradX_epsHcPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (i : Fin n) :
    gradX (epsHcPoly F n ε) i =
      4 * (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) *
        ((MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2 - 1) := by
  classical
  simp only [epsHcPoly, hcPoly, gradX, map_sub, MvPolynomial.pderiv_C, sub_zero, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [sq, Derivation.leibniz]
    ring
  · intro j _ hji
    have h1 : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, h1]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Partial gradient $\nabla_Y p \in F[X, Y]^n$ with respect to Bob's variables (`main.tex:239`). -/
@[expose] noncomputable def gradY {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) : Fin n → MvPolynomial (Fin n ⊕ Fin n) F :=
  fun j ↦ MvPolynomial.pderiv (Sum.inr j) p

@[simp]
theorem gradY_C {F : Type*} [CommSemiring F] {n : ℕ} (c : F) (j : Fin n) :
    gradY (MvPolynomial.C c : MvPolynomial (Fin n ⊕ Fin n) F) j = 0 := by
  simp [gradY]

@[simp]
theorem gradY_add {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (j : Fin n) :
    gradY (p + q) j = gradY p j + gradY q j := by
  simp [gradY]

@[simp]
theorem gradY_sub {F : Type*} [CommRing F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (j : Fin n) :
    gradY (p - q) j = gradY p j - gradY q j := by
  simp [gradY]

theorem gradY_mul {F : Type*} [CommSemiring F] {n : ℕ}
    (p q : MvPolynomial (Fin n ⊕ Fin n) F) (j : Fin n) :
    gradY (p * q) j = p * gradY q j + q * gradY p j := by
  simp [gradY, Derivation.leibniz, smul_eq_mul]

theorem gradY_pow {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (m : ℕ) (j : Fin n) :
    gradY (p ^ m) j = (m : MvPolynomial (Fin n ⊕ Fin n) F) * p ^ (m - 1) * gradY p j := by
  induction m with
  | zero => simp [gradY]
  | succ d ih =>
    rcases d with _ | d
    · simp [gradY]
    · rw [pow_succ, gradY_mul, ih]
      push_cast
      ring

@[simp]
theorem map_gradY {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K) {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (j : Fin n) :
    MvPolynomial.map f (gradY p j) = gradY (MvPolynomial.map f p) j :=
  map_pderiv_eq f (Sum.inr j) p

@[simp]
theorem gradY_rename_inl {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (j : Fin n) :
    gradY (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) p) j = 0 := by
  dsimp [gradY]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq =>
    have hne : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, hne, hq]

@[simp]
theorem gradY_epsEqPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (j : Fin n) :
    gradY (epsEqPoly F n ε) j =
      -2 * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) := by
  classical
  simp only [epsEqPoly, eqPoly, gradY, map_sub, MvPolynomial.pderiv_C, sub_zero, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [sq, Derivation.leibniz]
    ring
  · intro i _ hij
    have h1 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, h1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem gradY_epsHcPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) (j : Fin n) :
    gradY (epsHcPoly F n ε) j =
      -4 * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) *
        ((MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) ^ 2 - 1) := by
  classical
  simp only [epsHcPoly, hcPoly, gradY, map_sub, MvPolynomial.pderiv_C, sub_zero, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [sq, Derivation.leibniz]
    ring
  · intro i _ hij
    have h1 : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
    simp [sq, Derivation.leibniz, MvPolynomial.pderiv_X, h1]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Mixed Hessian matrix** $\mathsf{H}_{X|Y}(g) \in F[X, Y]^{n \times n}$ with $(i, j)$ entry
$\frac{\partial^2 g}{\partial X_i \partial Y_j}$ (Definition 4.1, `main.tex:1109-1116`). -/
@[expose] noncomputable def mixedHessianPoly {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) F) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr j) g)

@[simp]
theorem mixedHessianPoly_apply {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) (i j : Fin n) :
    mixedHessianPoly g i j =
      MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr j) g) :=
  rfl

theorem mixedHessianPoly_apply_eq_gradX_gradY {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) (i j : Fin n) :
    mixedHessianPoly g i j = gradX (gradY g j) i :=
  rfl

theorem map_mixedHessianPoly_apply {F K : Type*} [CommSemiring F] [CommSemiring K] (f : F →+* K)
    {n : ℕ} (g : MvPolynomial (Fin n ⊕ Fin n) F) (i j : Fin n) :
    MvPolynomial.map f (mixedHessianPoly g i j) = mixedHessianPoly (MvPolynomial.map f g) i j := by
  rw [mixedHessianPoly_apply_eq_gradX_gradY, map_gradX, map_gradY,
    ← mixedHessianPoly_apply_eq_gradX_gradY]

@[simp]
theorem mixedHessianPoly_epsSiPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) :
    mixedHessianPoly (epsSiPoly F n ε) = mixedHessianPoly (siPoly F n) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [epsSiPoly]

theorem mixedHessianPoly_epsEqPoly_apply {F : Type*} [CommRing F] {n : ℕ}
    (ε : F) (i j : Fin n) :
    mixedHessianPoly (epsEqPoly F n ε) i j = if i = j then -2 else 0 := by
  rw [mixedHessianPoly_apply_eq_gradX_gradY, gradY_epsEqPoly]
  dsimp [gradX]
  have hrw :
      -2 * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin n ⊕ Fin n) F) =
      -(MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) -
        (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) := by ring
  rw [hrw, map_sub, map_neg, map_sub]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hij (Sum.inl.inj h).symm
    simp [MvPolynomial.pderiv_X, hij, hne]

theorem mixedHessianPoly_epsEqPoly {F : Type*} [CommRing F] {n : ℕ} (ε : F) :
    mixedHessianPoly (epsEqPoly F n ε) = Matrix.diagonal (fun _ ↦ -2) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mixedHessianPoly_epsEqPoly_apply, Matrix.diagonal_apply]

/-- Image of $\mathsf{H}_{X|Y}(g)$ over the rational function field $F(X, Y)$ (`main.tex:1135`). -/
@[expose] noncomputable def mixedHessianPolyOverRat {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :=
  (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
    (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).mapMatrix (mixedHessianPoly g)

@[simp]
theorem mixedHessianPolyOverRat_apply {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) (i j : Fin n) :
    mixedHessianPolyOverRat g i j =
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (mixedHessianPoly g i j) :=
  rfl

theorem det_mixedHessianPolyOverRat {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    (mixedHessianPolyOverRat g).det =
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (mixedHessianPoly g).det :=
  (RingHom.map_det _ (mixedHessianPoly g)).symm

/-- Bordered $(n+1) \times (n+1)$ matrix $\begin{pmatrix} \mathsf{H}_{X|Y}(p) & \nabla_X p \\
(\nabla_Y p)^T & 0 \end{pmatrix}$ (`main.tex:240-243, 1229-1233`). -/
@[expose] noncomputable def borderedHessianMatrix {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) (MvPolynomial (Fin n ⊕ Fin n) F) :=
  Matrix.fromBlocks (mixedHessianPoly p)
    (Matrix.of fun i (_ : Unit) ↦ gradX p i)
    (Matrix.of fun (_ : Unit) j ↦ gradY p j)
    0

@[simp]
theorem borderedHessianMatrix_inl_inl {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (i j : Fin n) :
    borderedHessianMatrix p (Sum.inl i) (Sum.inl j) = mixedHessianPoly p i j :=
  rfl

@[simp]
theorem borderedHessianMatrix_inl_inr {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (i : Fin n) (u : Unit) :
    borderedHessianMatrix p (Sum.inl i) (Sum.inr u) = gradX p i :=
  rfl

@[simp]
theorem borderedHessianMatrix_inr_inl {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : Unit) (j : Fin n) :
    borderedHessianMatrix p (Sum.inr u) (Sum.inl j) = gradY p j :=
  rfl

@[simp]
theorem borderedHessianMatrix_inr_inr {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u v : Unit) :
    borderedHessianMatrix p (Sum.inr u) (Sum.inr v) = 0 :=
  rfl

/-- Bordered Hessian determinant $R_p \in F[X, Y]$ (`main.tex:240, 1229`). -/
@[expose] noncomputable def borderedHessianDet {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) : MvPolynomial (Fin n ⊕ Fin n) F :=
  (borderedHessianMatrix p).det

theorem map_borderedHessianDet {F K : Type*} [CommRing F] [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n ⊕ Fin n) F →+* K) (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    f (borderedHessianDet p) = (f.mapMatrix (borderedHessianMatrix p)).det :=
  f.map_det (borderedHessianMatrix p)

@[simp]
theorem evalXY_borderedHessianDet {F : Type*} [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) (u : (Fin n → F) × (Fin n → F)) :
    evalXY (borderedHessianDet p) u =
      ((borderedHessianMatrix p).map fun q ↦ evalXY q u).det :=
  evalXY_det (borderedHessianMatrix p) u

theorem mvMap_borderedHessianDet {F K : Type*} [CommRing F] [CommRing K] (f : F →+* K) {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    MvPolynomial.map f (borderedHessianDet p) =
      borderedHessianDet (MvPolynomial.map f p) := by
  dsimp [borderedHessianDet]
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun r s ↦ ?_
  rcases r with i | u <;> rcases s with j | v <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Formal partial derivative $\partial / \partial z_k$ on the rational function field
`FractionRing (MvPolynomial σ F)`, extended uniquely from `MvPolynomial.pderiv k` via
`Derivation.extendOfIsLocalization`. -/
@[expose] noncomputable def ratPderiv {σ F : Type*} [Field F] (k : σ) :
    Derivation F (FractionRing (MvPolynomial σ F)) (FractionRing (MvPolynomial σ F)) :=
  ((Algebra.linearMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))).compDer
    (MvPolynomial.pderiv k)).extendOfIsLocalization (nonZeroDivisors (MvPolynomial σ F))

@[simp]
theorem ratPderiv_algebraMap {σ F : Type*} [Field F] (k : σ) (p : MvPolynomial σ F) :
    ratPderiv k (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p) =
      algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.pderiv k p) :=
  Derivation.extendOfIsLocalization_algebraMap _ _ p

/-- Mixed Hessian matrix $\mathsf{H}_{X|Y}(g) \in F(X, Y)^{n \times n}$ of a rational function
$g \in F(X, Y)$ (§8.2–8.3, `main.tex:2287, 2428`). -/
@[expose] noncomputable def mixedHessianRat {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :=
  Matrix.of fun i j ↦ ratPderiv (Sum.inl i) (ratPderiv (Sum.inr j) g)

@[simp]
theorem mixedHessianRat_apply {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (i j : Fin n) :
    mixedHessianRat g i j = ratPderiv (Sum.inl i) (ratPderiv (Sum.inr j) g) :=
  rfl

@[simp]
theorem mixedHessianRat_algebraMap {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    mixedHessianRat (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) g) =
      mixedHessianPolyOverRat g := by
  ext i j
  simp

/-- Canonical embedding $F(X) \hookrightarrow F(X, Y)$ induced by `MvPolynomial.rename Sum.inl`. -/
@[expose] noncomputable def inlRatHom {F : Type*} [Field F] {n : ℕ} :
    FractionRing (MvPolynomial (Fin n) F) →+* FractionRing (MvPolynomial (Fin n ⊕ Fin n) F) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).comp
      (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).comp
      (MvPolynomial.rename_injective _ Sum.inl_injective))

@[simp]
theorem inlRatHom_algebraMap {F : Type*} [Field F] {n : ℕ} (p : MvPolynomial (Fin n) F) :
    inlRatHom (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p) =
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (MvPolynomial.rename Sum.inl p) :=
  IsFractionRing.lift_algebraMap _ p

/-- Canonical embedding $F(Y) \hookrightarrow F(X, Y)$ induced by `MvPolynomial.rename Sum.inr`. -/
@[expose] noncomputable def inrRatHom {F : Type*} [Field F] {n : ℕ} :
    FractionRing (MvPolynomial (Fin n) F) →+* FractionRing (MvPolynomial (Fin n ⊕ Fin n) F) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).comp
      (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n)).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).comp
      (MvPolynomial.rename_injective _ Sum.inr_injective))

@[simp]
theorem inrRatHom_algebraMap {F : Type*} [Field F] {n : ℕ} (p : MvPolynomial (Fin n) F) :
    inrRatHom (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p) =
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (MvPolynomial.rename Sum.inr p) :=
  IsFractionRing.lift_algebraMap _ p

/-- Substitution of $(a_1(X), \dots, a_{r_1}(X), b_1(Y), \dots, b_{r_2}(Y)) \in F(X)^{r_1} \times
F(Y)^{r_2}$ into a polynomial in $F[A_1, \dots, A_{r_1}, B_1, \dots, B_{r_2}]$. -/
@[expose] noncomputable def evalRatTuple {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F))
    (b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F)) :
    MvPolynomial (Fin r₁ ⊕ Fin r₂) F →ₐ[F] FractionRing (MvPolynomial (Fin n ⊕ Fin n) F) :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)))

theorem evalRatTuple_C {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F))
    (b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F)) (c : F) :
    evalRatTuple a b (MvPolynomial.C c) =
      algebraMap F (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) c :=
  MvPolynomial.aeval_C _ c

@[simp]
theorem evalRatTuple_X_inl {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F))
    (b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F)) (i : Fin r₁) :
    evalRatTuple a b (MvPolynomial.X (Sum.inl i)) = inlRatHom (a i) :=
  MvPolynomial.aeval_X _ (Sum.inl i)

@[simp]
theorem evalRatTuple_X_inr {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F))
    (b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F)) (j : Fin r₂) :
    evalRatTuple a b (MvPolynomial.X (Sum.inr j)) = inrRatHom (b j) :=
  MvPolynomial.aeval_X _ (Sum.inr j)

end Papers.arxiv_2609_17082
