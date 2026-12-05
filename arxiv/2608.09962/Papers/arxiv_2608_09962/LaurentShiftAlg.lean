module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.Algebra.OreExtension.RightCoeff
import PaperLib.Algebra.OreExtension.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The Laurent Shift Algebra

This module formalizes the Laurent shift algebra, Ore extension isomorphism, and polynomial
action faithfulness from Section 2 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for
Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».LaurentShiftAlg`: the algebra
  $\mathcal{A} = \mathbb{K}[x]\langle S, S^{-1}\rangle / (Sx - (x+1)S)$ of finite Laurent-shift
  operators with polynomial coefficients.
* `Papers.«arxiv-2608.09962».opD`, `opX`, `opF`: the forward difference $D = S - 1$, the dual
  operator $X = x S^{-1}$, and the fixed lowering operator $F = -D = 1 - S$.
* `Papers.«arxiv-2608.09962».laurentEmbed`: the canonical embedding
  $R = \mathbb{K}[S, S^{-1}] \hookrightarrow \mathcal{A}$.
* `Papers.«arxiv-2608.09962».laurentDeriv`: formal differentiation $\partial_D = \partial_S$ on
  $R = \mathbb{K}[S, S^{-1}]$.
* `Papers.«arxiv-2608.09962».oreEquiv`: the $\mathbb{K}$-algebra isomorphism
  $\mathcal{A} \simeq_{\mathbb{K}} R[X; -\partial_D]$.
* `Papers.«arxiv-2608.09962».evalPolyHom`: the natural polynomial representation of
  $\mathcal{A}$ on $\mathbb{K}[x]$.

## Main statements

* `Papers.«arxiv-2608.09962».comm_opD_opX` and `oreEquiv` (`prop:ore`): $[D, X] = 1$,
  $\mathcal{A} \simeq_{\mathbb{K}} R[X; -\partial_D]$, and unique right PBW normal forms.
* `Papers.«arxiv-2608.09962».evalPolyHom_injective` (`lem:faithful`, part 1): faithfulness of
  the polynomial action of $\mathcal{A}$ on $\mathbb{K}[x]$.

## Source correspondence

* `eq:shift-algebra`, `prop:ore`, `lem:faithful` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped LieRing

section

variable {K : Type*} [CommRing K]

/-- Shift of a polynomial `p(x)` by an integer `j`, sending `p(x) ↦ p(x + j)`. -/
def polyShift (j : ℤ) : K[X] →ₐ[K] K[X] :=
  Polynomial.aeval (Polynomial.X + Polynomial.C (j : K))

lemma polyShift_def (j : ℤ) (p : K[X]) :
    polyShift j p = p.comp (Polynomial.X + Polynomial.C (j : K)) := by
  simp [polyShift, Polynomial.aeval_def, Polynomial.comp, Polynomial.eval₂_eq_sum]

@[simp]
lemma polyShift_zero : polyShift (K := K) 0 = AlgHom.id K K[X] := by
  ext p
  simp [polyShift]

@[simp]
lemma polyShift_apply_X (j : ℤ) :
    polyShift j (Polynomial.X : K[X]) = Polynomial.X + Polynomial.C (j : K) := by
  simp [polyShift]

@[simp]
lemma polyShift_apply_C (j : ℤ) (c : K) :
    polyShift j (Polynomial.C c) = Polynomial.C c := by
  simp [polyShift]

lemma polyShift_comp (j k : ℤ) (p : K[X]) :
    polyShift j (polyShift k p) = polyShift (j + k) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [polyShift, add_assoc]

@[simp]
lemma polyShift_natDegree [Nontrivial K] [NoZeroDivisors K] (j : ℤ) (p : K[X]) :
    (polyShift j p).natDegree = p.natDegree := by
  rw [polyShift_def, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

@[simp]
lemma polyShift_eq_zero_iff (j : ℤ) (p : K[X]) :
    polyShift j p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : polyShift (-j) (polyShift j p) = 0 := by simp [h]
  rwa [polyShift_comp, neg_add_cancel, polyShift_zero, AlgHom.id_apply] at h0

end

/-- The Laurent shift algebra $\mathcal{A} = \mathbb{K}[x]\langle S, S^{-1}\rangle /
(Sx - (x+1)S)$, represented by unique finite shift-expansions $\sum_{j \in \mathbb{Z}} t_j(x) S^j$.
-/
structure LaurentShiftAlg (K : Type*) [CommRing K] where
  /-- Extract the coefficient polynomial $t_j(x) \in \mathbb{K}[x]$ of $S^j$. -/
  toFinsupp : ℤ →₀ K[X]

section BasicDefs

variable {K : Type*} [CommRing K]

@[ext]
lemma LaurentShiftAlg.ext {T₁ T₂ : LaurentShiftAlg K}
    (h : ∀ j : ℤ, T₁.toFinsupp j = T₂.toFinsupp j) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; exact Finsupp.ext h

/-- Coefficient polynomial $t_j(x)$ of $S^j$ in $T \in \mathcal{A}$. -/
@[expose] def shiftCoeff (T : LaurentShiftAlg K) (j : ℤ) : K[X] :=
  T.toFinsupp j

@[simp]
lemma shiftCoeff_mk (f : ℤ →₀ K[X]) (j : ℤ) :
    shiftCoeff ⟨f⟩ j = f j := rfl

lemma shiftCoeff_ext {T₁ T₂ : LaurentShiftAlg K}
    (h : ∀ j : ℤ, shiftCoeff T₁ j = shiftCoeff T₂ j) : T₁ = T₂ :=
  LaurentShiftAlg.ext h

/-- The basis monomial $p(x) S^j \in \mathcal{A}$. -/
@[expose] def shiftMonomial (j : ℤ) (p : K[X]) : LaurentShiftAlg K :=
  ⟨Finsupp.single j p⟩

@[simp]
lemma shiftCoeff_shiftMonomial [DecidableEq ℤ] (j k : ℤ) (p : K[X]) :
    shiftCoeff (shiftMonomial j p) k = if j = k then p else 0 := by
  simp [shiftMonomial, shiftCoeff, Finsupp.single_apply]

instance : Zero (LaurentShiftAlg K) := ⟨⟨0⟩⟩
instance : One (LaurentShiftAlg K) := ⟨shiftMonomial 0 1⟩
instance : Add (LaurentShiftAlg K) := ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩
instance : Neg (LaurentShiftAlg K) := ⟨fun a ↦ ⟨-a.toFinsupp⟩⟩
instance : Sub (LaurentShiftAlg K) := ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp⟩⟩
instance : SMul K (LaurentShiftAlg K) := ⟨fun c a ↦ ⟨c • a.toFinsupp⟩⟩

@[simp]
lemma shiftMonomial_zero (j : ℤ) : shiftMonomial (K := K) j 0 = 0 := by
  refine shiftCoeff_ext fun k ↦ ?_
  change (Finsupp.single j (0 : K[X])) k = (0 : ℤ →₀ K[X]) k
  simp

@[simp] lemma shiftCoeff_zero (j : ℤ) : shiftCoeff (0 : LaurentShiftAlg K) j = 0 := by
  change (0 : ℤ →₀ K[X]) j = 0; simp
@[simp] lemma shiftCoeff_one [DecidableEq ℤ] (j : ℤ) :
    shiftCoeff (1 : LaurentShiftAlg K) j = if 0 = j then 1 else 0 := by
  change shiftCoeff (shiftMonomial 0 1) j = _; simp
@[simp] lemma shiftCoeff_add (a b : LaurentShiftAlg K) (j : ℤ) :
    shiftCoeff (a + b) j = shiftCoeff a j + shiftCoeff b j := by
  change (a.toFinsupp + b.toFinsupp) j = a.toFinsupp j + b.toFinsupp j; simp
@[simp] lemma shiftCoeff_neg (a : LaurentShiftAlg K) (j : ℤ) :
    shiftCoeff (-a) j = -shiftCoeff a j := by
  change (-a.toFinsupp) j = -a.toFinsupp j; simp
@[simp] lemma shiftCoeff_sub (a b : LaurentShiftAlg K) (j : ℤ) :
    shiftCoeff (a - b) j = shiftCoeff a j - shiftCoeff b j := by
  change (a.toFinsupp - b.toFinsupp) j = a.toFinsupp j - b.toFinsupp j; simp
@[simp] lemma shiftCoeff_smul (c : K) (a : LaurentShiftAlg K) (j : ℤ) :
    shiftCoeff (c • a) j = c • shiftCoeff a j := by
  change (c • a.toFinsupp) j = c • a.toFinsupp j; simp

instance : AddCommGroup (LaurentShiftAlg K) where
  add_assoc a b c := by refine shiftCoeff_ext fun j ↦ ?_; simp [add_assoc]
  zero_add a := by refine shiftCoeff_ext fun j ↦ ?_; simp
  add_zero a := by refine shiftCoeff_ext fun j ↦ ?_; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by refine shiftCoeff_ext fun j ↦ ?_; simp
  add_comm a b := by refine shiftCoeff_ext fun j ↦ ?_; simp [add_comm]
  sub_eq_add_neg a b := by refine shiftCoeff_ext fun j ↦ ?_; simp [sub_eq_add_neg]

instance : Mul (LaurentShiftAlg K) :=
  ⟨fun a b ↦ ⟨a.toFinsupp.sum fun j p ↦ b.toFinsupp.sum fun k q ↦
    Finsupp.single (j + k) (p * polyShift j q)⟩⟩

lemma shiftCoeff_mul (a b : LaurentShiftAlg K) (n : ℤ) :
    shiftCoeff (a * b) n =
      ∑ j ∈ a.toFinsupp.support, shiftCoeff a j * polyShift j (shiftCoeff b (n - j)) := by
  classical
  change (a.toFinsupp.sum fun j p ↦ b.toFinsupp.sum fun k q ↦
    Finsupp.single (j + k) (p * polyShift j q)) n = _
  simp only [Finsupp.sum_apply, Finsupp.single_apply, shiftCoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : ∀ k : ℤ, (if j + k = n then a.toFinsupp j * polyShift j (b.toFinsupp k) else 0) =
      if k = n - j then a.toFinsupp j * polyShift j (b.toFinsupp (n - j)) else 0 := by
    intro k
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · omega
    · omega
    · rfl
  refine (Finset.sum_congr rfl fun k _ ↦ hsub k).trans ?_
  rw [Finset.sum_ite_eq' b.toFinsupp.support (n - j)
    (fun _ ↦ a.toFinsupp j * polyShift j (b.toFinsupp (n - j)))]
  split_ifs with hmem
  · rfl
  · have hb0 : b.toFinsupp (n - j) = 0 := Finsupp.notMem_support_iff.mp hmem
    simp only [hb0, map_zero, mul_zero]

lemma shiftCoeff_mul_sum_b (a b : LaurentShiftAlg K) (n : ℤ) :
    shiftCoeff (a * b) n =
      ∑ k ∈ b.toFinsupp.support, shiftCoeff a (n - k) * polyShift (n - k) (shiftCoeff b k) := by
  classical
  rw [shiftCoeff_mul]
  have h_expand : ∀ j ∈ a.toFinsupp.support,
      shiftCoeff a j * polyShift j (shiftCoeff b (n - j)) =
        ∑ k ∈ b.toFinsupp.support,
          if j = n - k then a.toFinsupp (n - k) * polyShift (n - k) (b.toFinsupp k) else 0 := by
    intro j _
    by_cases hmem : n - j ∈ b.toFinsupp.support
    · have heq : (∑ k ∈ b.toFinsupp.support,
          if j = n - k then a.toFinsupp (n - k) * polyShift (n - k) (b.toFinsupp k) else 0) =
          ∑ k ∈ b.toFinsupp.support,
            if k = n - j then a.toFinsupp j * polyShift j (b.toFinsupp (n - j)) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h1 h2 h2
        · subst h1; ring_nf
        · omega
        · omega
        · rfl
      rw [heq, Finset.sum_ite_eq' b.toFinsupp.support (n - j)
        (fun _ ↦ a.toFinsupp j * polyShift j (b.toFinsupp (n - j)))]
      simp [hmem, shiftCoeff]
    · have hb0 : b.toFinsupp (n - j) = 0 := Finsupp.notMem_support_iff.mp hmem
      have hzero : ∀ k ∈ b.toFinsupp.support,
          (if j = n - k then a.toFinsupp (n - k) * polyShift (n - k) (b.toFinsupp k)
            else 0) = 0 := by
        intro k hk
        split_ifs with h1
        · have hk_eq : k = n - j := by omega
          subst hk_eq
          exact False.elim (hmem hk)
        · rfl
      rw [Finset.sum_eq_zero hzero]
      simp only [shiftCoeff, hb0, map_zero, mul_zero]
  rw [Finset.sum_congr rfl h_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq' a.toFinsupp.support (n - k)
    (fun _ ↦ a.toFinsupp (n - k) * polyShift (n - k) (b.toFinsupp k))]
  split_ifs with hmem
  · rfl
  · have ha0 : a.toFinsupp (n - k) = 0 := Finsupp.notMem_support_iff.mp hmem
    simp only [shiftCoeff, ha0, zero_mul]

@[simp]
lemma shiftMonomial_mul_shiftMonomial (j k : ℤ) (p q : K[X]) :
    shiftMonomial j p * shiftMonomial k q = shiftMonomial (j + k) (p * polyShift j q) := by
  classical
  refine shiftCoeff_ext fun n ↦ ?_
  rw [shiftCoeff_mul, shiftCoeff_shiftMonomial]
  by_cases hp : p = 0
  · subst hp
    have h0 : shiftMonomial (K := K) j 0 = 0 := shiftMonomial_zero j
    rw [h0]
    simp
  · have hsupp : (shiftMonomial j p).toFinsupp.support = {j} :=
      Finsupp.support_single j hp
    rw [hsupp, Finset.sum_singleton]
    simp only [shiftCoeff_shiftMonomial, ↓reduceIte]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · omega
    · omega
    · simp

lemma shiftMonomial_add (j : ℤ) (p q : K[X]) :
    shiftMonomial j (p + q) = shiftMonomial j p + shiftMonomial j q := by
  refine shiftCoeff_ext fun k ↦ ?_
  simp [shiftMonomial, Finsupp.single_add]

lemma sum_shiftMonomial (a : LaurentShiftAlg K) :
    ∑ j ∈ a.toFinsupp.support, shiftMonomial j (shiftCoeff a j) = a := by
  classical
  refine shiftCoeff_ext fun k ↦ ?_
  have hsum : ∀ (s : Finset ℤ) (f : ℤ → LaurentShiftAlg K),
      shiftCoeff (∑ j ∈ s, f j) k = ∑ j ∈ s, shiftCoeff (f j) k := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [hsum]
  simp only [shiftCoeff_shiftMonomial]
  rw [Finset.sum_ite_eq' a.toFinsupp.support k (fun j ↦ shiftCoeff a j)]
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

instance : Ring (LaurentShiftAlg K) where
  left_distrib a b c := by
    refine shiftCoeff_ext fun n ↦ ?_
    simp only [shiftCoeff_mul, shiftCoeff_add, mul_add, map_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    refine shiftCoeff_ext fun n ↦ ?_
    simp only [shiftCoeff_mul_sum_b, shiftCoeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul a := by refine shiftCoeff_ext fun n ↦ ?_; simp [shiftCoeff_mul]
  mul_zero a := by refine shiftCoeff_ext fun n ↦ ?_; simp [shiftCoeff_mul]
  one_mul a := by
    classical
    refine shiftCoeff_ext fun n ↦ ?_
    rw [shiftCoeff_mul]
    have h1 : (1 : LaurentShiftAlg K).toFinsupp = Finsupp.single 0 1 := rfl
    rw [h1]
    by_cases h0 : (1 : K[X]) = 0
    · have : Subsingleton K[X] := subsingleton_of_zero_eq_one h0.symm
      exact Subsingleton.elim _ _
    · rw [Finsupp.support_single 0 h0, Finset.sum_singleton]
      simp
  mul_one a := by
    classical
    refine shiftCoeff_ext fun n ↦ ?_
    rw [shiftCoeff_mul_sum_b]
    have h1 : (1 : LaurentShiftAlg K).toFinsupp = Finsupp.single 0 1 := rfl
    rw [h1]
    by_cases h0 : (1 : K[X]) = 0
    · have : Subsingleton K[X] := subsingleton_of_zero_eq_one h0.symm
      exact Subsingleton.elim _ _
    · rw [Finsupp.support_single 0 h0, Finset.sum_singleton]
      simp
  mul_assoc a b c := by
    have h_rd : ∀ (x y z : LaurentShiftAlg K), (x + y) * z = x * z + y * z := by
      intro x y z; refine shiftCoeff_ext fun n ↦ ?_
      simp only [shiftCoeff_mul_sum_b, shiftCoeff_add, add_mul, Finset.sum_add_distrib]
    have h_ld : ∀ (x y z : LaurentShiftAlg K), x * (y + z) = x * y + x * z := by
      intro x y z; refine shiftCoeff_ext fun n ↦ ?_
      simp only [shiftCoeff_mul, shiftCoeff_add, mul_add, map_add, Finset.sum_add_distrib]
    have h_zm : ∀ z : LaurentShiftAlg K, (0 : LaurentShiftAlg K) * z = 0 := by
      intro z; refine shiftCoeff_ext fun n ↦ ?_; simp [shiftCoeff_mul]
    have h_mz : ∀ x : LaurentShiftAlg K, x * (0 : LaurentShiftAlg K) = 0 := by
      intro x; refine shiftCoeff_ext fun n ↦ ?_; simp [shiftCoeff_mul]
    have h_sum_mul : ∀ (s : Finset ℤ) (f : ℤ → LaurentShiftAlg K) (z : LaurentShiftAlg K),
        (∑ j ∈ s, f j) * z = ∑ j ∈ s, f j * z := by
      intro s f z; induction s using Finset.induction_on with
      | empty => simp [h_zm]
      | @insert x s hx ih => simp [Finset.sum_insert hx, h_rd, ih]
    have h_mul_sum : ∀ (x : LaurentShiftAlg K) (s : Finset ℤ) (f : ℤ → LaurentShiftAlg K),
        x * (∑ j ∈ s, f j) = ∑ j ∈ s, x * f j := by
      intro x s f; induction s using Finset.induction_on with
      | empty => simp [h_mz]
      | @insert y s hy ih => simp [Finset.sum_insert hy, h_ld, ih]
    have h_mon : ∀ (j k l : ℤ) (p q r : K[X]),
        (shiftMonomial j p * shiftMonomial k q) * shiftMonomial l r =
          shiftMonomial j p * (shiftMonomial k q * shiftMonomial l r) := by
      intro j k l p q r
      simp [mul_assoc, add_assoc, map_mul, polyShift_comp]
    have h_left : ∀ (j : ℤ) (p : K[X]) (y z : LaurentShiftAlg K),
        (shiftMonomial j p * y) * z = shiftMonomial j p * (y * z) := by
      intro j p y z
      rw [← sum_shiftMonomial y, ← sum_shiftMonomial z,
        h_mul_sum (shiftMonomial j p) y.toFinsupp.support
          (fun k ↦ shiftMonomial k (shiftCoeff y k)),
        h_sum_mul y.toFinsupp.support
          (fun k ↦ shiftMonomial j p * shiftMonomial k (shiftCoeff y k))
          (∑ l ∈ z.toFinsupp.support, shiftMonomial l (shiftCoeff z l))]
      conv_rhs =>
        rw [h_sum_mul y.toFinsupp.support
          (fun k ↦ shiftMonomial k (shiftCoeff y k))
          (∑ l ∈ z.toFinsupp.support, shiftMonomial l (shiftCoeff z l)),
          h_mul_sum (shiftMonomial j p) y.toFinsupp.support
          (fun k ↦ shiftMonomial k (shiftCoeff y k) *
            ∑ l ∈ z.toFinsupp.support, shiftMonomial l (shiftCoeff z l))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_mul_sum (shiftMonomial j p * shiftMonomial k (shiftCoeff y k))
        z.toFinsupp.support (fun l ↦ shiftMonomial l (shiftCoeff z l)),
        h_mul_sum (shiftMonomial k (shiftCoeff y k)) z.toFinsupp.support
        (fun l ↦ shiftMonomial l (shiftCoeff z l)),
        h_mul_sum (shiftMonomial j p) z.toFinsupp.support
        (fun l ↦ shiftMonomial k (shiftCoeff y k) * shiftMonomial l (shiftCoeff z l))]
      refine Finset.sum_congr rfl fun l _ ↦ h_mon j k l p (shiftCoeff y k) (shiftCoeff z l)
    rw [← sum_shiftMonomial a,
      h_sum_mul a.toFinsupp.support (fun j ↦ shiftMonomial j (shiftCoeff a j)) (b * c),
      h_sum_mul a.toFinsupp.support (fun j ↦ shiftMonomial j (shiftCoeff a j)) b,
      h_sum_mul a.toFinsupp.support
        (fun j ↦ shiftMonomial j (shiftCoeff a j) * b) c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact h_left j (shiftCoeff a j) b c

/-- Embedding of coefficient polynomials $\mathbb{K}[x] \hookrightarrow \mathcal{A}$. -/
@[expose] def polyC : K[X] →+* LaurentShiftAlg K where
  toFun p := shiftMonomial 0 p
  map_one' := rfl
  map_mul' p q := by simp
  map_zero' := by simp
  map_add' p q := shiftMonomial_add 0 p q

lemma polyC_def (p : K[X]) : polyC p = shiftMonomial 0 p := rfl

lemma polyC_C_mul (c : K) (a : LaurentShiftAlg K) :
    polyC (Polynomial.C c) * a = a * polyC (Polynomial.C c) := by
  classical
  refine shiftCoeff_ext fun n ↦ ?_
  rw [shiftCoeff_mul, shiftCoeff_mul_sum_b]
  have h1 : (polyC (Polynomial.C c)).toFinsupp =
      Finsupp.single 0 (Polynomial.C c) := rfl
  by_cases hc : Polynomial.C c = (0 : K[X])
  · have hc0 : c = 0 := Polynomial.C_eq_zero.mp hc
    subst hc0
    have h0 : polyC (Polynomial.C (0 : K)) = 0 := by simp
    rw [h0]
    simp
  · rw [h1, Finsupp.support_single 0 hc, Finset.sum_singleton, Finset.sum_singleton]
    simp [polyC, mul_comm]

instance : Algebra K (LaurentShiftAlg K) where
  algebraMap := polyC.comp (algebraMap K K[X])
  commutes' c a := polyC_C_mul c a
  smul_def' c a := by
    classical
    refine shiftCoeff_ext fun n ↦ ?_
    rw [shiftCoeff_mul]
    have h1 : (polyC.comp (algebraMap K K[X]) c).toFinsupp =
        Finsupp.single 0 (Polynomial.C c) := rfl
    rw [h1]
    by_cases hc : Polynomial.C c = (0 : K[X])
    · have hc0 : c = 0 := Polynomial.C_eq_zero.mp hc
      subst hc0
      simp
    · rw [Finsupp.support_single 0 hc, Finset.sum_singleton]
      simp [polyC, Polynomial.C_mul']

lemma algebraMap_laurentShiftAlg (c : K) :
    algebraMap K (LaurentShiftAlg K) c = polyC (Polynomial.C c) := rfl

lemma algebraMap_commutes (c : K) (a : LaurentShiftAlg K) :
    algebraMap K (LaurentShiftAlg K) c * a = a * algebraMap K (LaurentShiftAlg K) c :=
  polyC_C_mul c a

/-- The shift element $S^j \in \mathcal{A}$ ($j \in \mathbb{Z}$). -/
@[expose] def shiftS (j : ℤ) : LaurentShiftAlg K := shiftMonomial j 1

lemma shiftS_def (j : ℤ) : (shiftS j : LaurentShiftAlg K) = shiftMonomial j 1 := rfl

/-- The polynomial generator $x \in \mathcal{A}$. -/
@[expose] def polyX : LaurentShiftAlg K := polyC Polynomial.X

lemma polyX_def : (polyX : LaurentShiftAlg K) = polyC Polynomial.X := rfl

/-- The forward difference operator $D = S - 1 \in \mathcal{A}$. -/
@[expose] def opD : LaurentShiftAlg K := shiftS 1 - 1

lemma opD_def : (opD : LaurentShiftAlg K) = shiftS 1 - 1 := rfl

/-- The dual operator $X = x S^{-1} \in \mathcal{A}$. -/
@[expose] def opX : LaurentShiftAlg K := polyX * shiftS (-1)

lemma opX_def : (opX : LaurentShiftAlg K) = polyX * shiftS (-1) := rfl

/-- The fixed lowering operator $F = -D = 1 - S \in \mathcal{A}$. -/
@[expose] def opF : LaurentShiftAlg K := 1 - shiftS 1

lemma opF_def : (opF : LaurentShiftAlg K) = 1 - shiftS 1 := rfl

lemma opF_eq_neg_opD : (opF : LaurentShiftAlg K) = -opD := by
  rw [opF, opD, neg_sub]

@[simp]
lemma shiftS_zero : (shiftS 0 : LaurentShiftAlg K) = 1 := by
  classical
  refine shiftCoeff_ext fun j ↦ ?_
  simp [shiftS]

@[simp]
lemma shiftS_mul_shiftS (j k : ℤ) :
    (shiftS j : LaurentShiftAlg K) * shiftS k = shiftS (j + k) := by
  simp [shiftS]

@[simp]
lemma shiftS_pow_nat (n : ℕ) :
    (shiftS 1 : LaurentShiftAlg K) ^ n = shiftS (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, shiftS_mul_shiftS, Nat.cast_succ]

lemma polyC_mul_shiftS (p : K[X]) (j : ℤ) :
    polyC p * shiftS j = shiftMonomial j p := by
  change shiftMonomial 0 p * shiftMonomial j 1 = shiftMonomial j p
  simp

lemma shiftS_mul_polyC (j : ℤ) (p : K[X]) :
    shiftS j * polyC p = polyC (polyShift j p) * shiftS j := by
  change shiftMonomial j 1 * shiftMonomial 0 p =
    shiftMonomial 0 (polyShift j p) * shiftMonomial j 1
  simp [add_comm]

/-- Defining relation $S x = (x + 1) S$ of $\mathcal{A}$. -/
theorem shiftS_mul_polyX :
    (shiftS 1 : LaurentShiftAlg K) * polyX = (polyX + 1) * shiftS 1 := by
  rw [polyX, shiftS_mul_polyC]
  simp [map_add]

/-- Canonical $\mathbb{K}$-algebra embedding
$R = \mathbb{K}[S, S^{-1}] \hookrightarrow \mathcal{A}$. -/
def laurentEmbed : K[T;T⁻¹] →ₐ[K] LaurentShiftAlg K :=
  AddMonoidAlgebra.lift K (LaurentShiftAlg K) ℤ
    { toFun := fun j ↦ shiftS (Multiplicative.toAdd j)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }

@[simp]
lemma laurentEmbed_T (j : ℤ) :
    laurentEmbed (LaurentPolynomial.T j : K[T;T⁻¹]) = shiftS j := by
  change AddMonoidAlgebra.lift K (LaurentShiftAlg K) ℤ _
    (AddMonoidAlgebra.of K ℤ (Multiplicative.ofAdd j)) = shiftS j
  rw [AddMonoidAlgebra.lift_of]
  rfl

@[simp]
lemma laurentEmbed_C (c : K) :
    laurentEmbed (LaurentPolynomial.C c) = polyC (Polynomial.C c) := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, algebraMap_laurentShiftAlg]

@[simp]
lemma shiftCoeff_laurentEmbed (r : K[T;T⁻¹]) (j : ℤ) :
    shiftCoeff (laurentEmbed r) j = Polynomial.C (r.coeff j) := by
  classical
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, AddMonoidAlgebra.coeff_add]
  | C_mul_T k c =>
    rw [map_mul, laurentEmbed_C, laurentEmbed_T, polyC_mul_shiftS, shiftCoeff_shiftMonomial,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (if k = j then Polynomial.C c else 0) =
      Polynomial.C ((Finsupp.single k c) j)
    rw [Finsupp.single_apply]
    split_ifs <;> simp

lemma laurentEmbed_injective :
    Function.Injective (laurentEmbed : K[T;T⁻¹] →ₐ[K] LaurentShiftAlg K) := by
  intro r₁ r₂ h
  ext j
  have hj := congrArg (fun T ↦ (shiftCoeff T j).coeff 0) h
  simpa using hj

/-- Canonical commutation relation $[D, X] = 1$ in $\mathcal{A}$ (`prop:ore`). -/
theorem comm_opD_opX :
    ⁅(opD : LaurentShiftAlg K), opX⁆ = (1 : LaurentShiftAlg K) := by
  rw [Ring.lie_def]
  have hDX : (opD : LaurentShiftAlg K) * opX = polyX + 1 - polyX * shiftS (-1) := by
    calc (shiftS 1 - 1) * (polyX * shiftS (-1))
        = (shiftS 1 * polyX) * shiftS (-1) - polyX * shiftS (-1) := by noncomm_ring
      _ = ((polyX + 1) * shiftS 1) * shiftS (-1) - polyX * shiftS (-1) := by
          rw [shiftS_mul_polyX]
      _ = (polyX + 1) * (shiftS 1 * shiftS (-1)) - polyX * shiftS (-1) := by noncomm_ring
      _ = polyX + 1 - polyX * shiftS (-1) := by simp
  have hXD : (opX : LaurentShiftAlg K) * opD = polyX - polyX * shiftS (-1) := by
    calc (polyX * shiftS (-1)) * (shiftS 1 - 1)
        = polyX * (shiftS (-1) * shiftS 1) - polyX * shiftS (-1) := by noncomm_ring
      _ = polyX - polyX * shiftS (-1) := by simp
  rw [opD, opX] at hDX hXD ⊢
  rw [hDX, hXD]
  abel

/-- Formal differentiation $\partial_D = \partial_S$ on $R = \mathbb{K}[S, S^{-1}]$. -/
def laurentDeriv : Derivation K K[T;T⁻¹] K[T;T⁻¹] where
  toFun r := r.coeff.sum fun j c ↦ ((j : K) * c) • LaurentPolynomial.T (j - 1)
  map_add' p q := by
    change (p + q).coeff.sum _ = p.coeff.sum _ + q.coeff.sum _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro j; simp
    · intro j a b; simp [mul_add, add_smul]
  map_smul' c r := by
    change (c • r).coeff.sum _ = c • r.coeff.sum _
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index']
    · simp only [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_smul, mul_left_comm]
    · intro j; simp
  map_one_eq_zero' := by
    rw [← LaurentPolynomial.T_zero]
    change (Finsupp.single (0 : ℤ) (1 : K)).sum
      (fun j c ↦ ((j : K) * c) • LaurentPolynomial.T (j - 1)) = 0
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  leibniz' p q := by
    have h_mon : ∀ (j k : ℤ) (a b : K),
        let u : K[T;T⁻¹] := LaurentPolynomial.C a * LaurentPolynomial.T j
        let v : K[T;T⁻¹] := LaurentPolynomial.C b * LaurentPolynomial.T k
        ((u * v).coeff.sum fun i c ↦ ((i : K) * c) • LaurentPolynomial.T (i - 1)) =
          u * (v.coeff.sum fun i c ↦ ((i : K) * c) • LaurentPolynomial.T (i - 1)) +
          (u.coeff.sum fun i c ↦ ((i : K) * c) • LaurentPolynomial.T (i - 1)) * v := by
      intro j k a b
      dsimp only
      have hsingle : ∀ (m : ℤ) (c : K),
          ((LaurentPolynomial.C c * LaurentPolynomial.T m).coeff.sum fun i d ↦
            ((i : K) * d) • (LaurentPolynomial.T (i - 1) : K[T;T⁻¹])) =
            ((m : K) * c) • (LaurentPolynomial.T (m - 1) : K[T;T⁻¹]) := by
        intro m c
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        change (Finsupp.single m c).sum
          (fun i d ↦ ((i : K) * d) • (LaurentPolynomial.T (i - 1) : K[T;T⁻¹])) = _
        rw [Finsupp.sum_single_index]
        simp
      have huv : LaurentPolynomial.C a * LaurentPolynomial.T j *
          (LaurentPolynomial.C b * LaurentPolynomial.T k) =
          LaurentPolynomial.C (a * b) * LaurentPolynomial.T (j + k) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T j), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, map_mul]
      rw [huv, hsingle, hsingle, hsingle]
      simp only [LaurentPolynomial.smul_eq_C_mul, map_mul]
      have h1 : LaurentPolynomial.C a * LaurentPolynomial.T j *
          (LaurentPolynomial.C (k : K) * LaurentPolynomial.C b * LaurentPolynomial.T (k - 1)) =
          LaurentPolynomial.C (k : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
            LaurentPolynomial.T (j + k - 1) := by
        have hk1 : j + (k - 1) = j + k - 1 := by ring
        calc LaurentPolynomial.C a * LaurentPolynomial.T j *
              (LaurentPolynomial.C (k : K) * LaurentPolynomial.C b *
                LaurentPolynomial.T (k - 1))
            = LaurentPolynomial.C a * (LaurentPolynomial.T j *
                (LaurentPolynomial.C (k : K) * LaurentPolynomial.C b)) *
                LaurentPolynomial.T (k - 1) := by ring
          _ = LaurentPolynomial.C a * (LaurentPolynomial.C (k : K) * LaurentPolynomial.C b *
                LaurentPolynomial.T j) * LaurentPolynomial.T (k - 1) := by
                rw [LaurentPolynomial.T_mul]
          _ = LaurentPolynomial.C (k : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
                (LaurentPolynomial.T j * LaurentPolynomial.T (k - 1)) := by ring
          _ = LaurentPolynomial.C (k : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
                LaurentPolynomial.T (j + k - 1) := by
                rw [← LaurentPolynomial.T_add, hk1]
      have h2 : LaurentPolynomial.C (j : K) * LaurentPolynomial.C a * LaurentPolynomial.T (j - 1) *
          (LaurentPolynomial.C b * LaurentPolynomial.T k) =
          LaurentPolynomial.C (j : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
            LaurentPolynomial.T (j + k - 1) := by
        have hj1 : j - 1 + k = j + k - 1 := by ring
        calc LaurentPolynomial.C (j : K) * LaurentPolynomial.C a * LaurentPolynomial.T (j - 1) *
              (LaurentPolynomial.C b * LaurentPolynomial.T k)
            = LaurentPolynomial.C (j : K) * LaurentPolynomial.C a *
                (LaurentPolynomial.T (j - 1) * LaurentPolynomial.C b) *
                LaurentPolynomial.T k := by ring
          _ = LaurentPolynomial.C (j : K) * LaurentPolynomial.C a *
                (LaurentPolynomial.C b * LaurentPolynomial.T (j - 1)) *
                LaurentPolynomial.T k := by rw [LaurentPolynomial.T_mul]
          _ = LaurentPolynomial.C (j : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
                (LaurentPolynomial.T (j - 1) * LaurentPolynomial.T k) := by ring
          _ = LaurentPolynomial.C (j : K) * LaurentPolynomial.C a * LaurentPolynomial.C b *
                LaurentPolynomial.T (j + k - 1) := by
                rw [← LaurentPolynomial.T_add, hj1]
      rw [h1, h2, Int.cast_add, map_add]
      ring
    let d : K[T;T⁻¹] → K[T;T⁻¹] :=
      fun r ↦ r.coeff.sum fun i c ↦ ((i : K) * c) • (LaurentPolynomial.T (i - 1) : K[T;T⁻¹])
    have h_lin : ∀ u v : K[T;T⁻¹], d (u + v) = d u + d v := by
      intro u v
      dsimp only [d]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
      · intro j; simp
      · intro j a b; simp [mul_add, add_smul]
    change d (p * q) = p * d q + q * d p
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, h_lin, hp₁, hp₂, h_lin]
      ring
    | C_mul_T j a =>
      induction q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, h_lin, hq₁, hq₂, h_lin]
        ring
      | C_mul_T k b =>
        dsimp only [d]
        rw [mul_comm (LaurentPolynomial.C b * LaurentPolynomial.T k)]
        exact h_mon j k a b

@[simp]
lemma laurentDeriv_T (j : ℤ) :
    laurentDeriv (LaurentPolynomial.T j : K[T;T⁻¹]) =
      (j : K) • LaurentPolynomial.T (j - 1) := by
  change (Finsupp.single j (1 : K)).sum
    (fun i c ↦ (i * c) • LaurentPolynomial.T (i - 1)) = _
  rw [Finsupp.sum_single_index]
  · simp
  · simp

@[simp]
lemma laurentDeriv_C (c : K) :
    laurentDeriv (LaurentPolynomial.C c) = 0 := by
  rw [← LaurentPolynomial.single_eq_C]
  change (Finsupp.single (0 : ℤ) c).sum
    (fun i d ↦ (i * d) • LaurentPolynomial.T (i - 1)) = 0
  rw [Finsupp.sum_single_index]
  · simp
  · simp

/-- Commutation relation $X r(D) = r(D) X - r'(D)$ in $\mathcal{A}$ (`prop:ore`). -/
theorem opX_mul_laurentEmbed (r : K[T;T⁻¹]) :
    (opX : LaurentShiftAlg K) * laurentEmbed r =
      laurentEmbed r * opX - laurentEmbed (laurentDeriv r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
    abel
  | C_mul_T j c =>
    have h_comm_c : (opX : LaurentShiftAlg K) * laurentEmbed (LaurentPolynomial.C c) =
        laurentEmbed (LaurentPolynomial.C c) * opX := by
      rw [laurentEmbed_C, ← algebraMap_laurentShiftAlg, algebraMap_commutes]
    have h_Tj : (opX : LaurentShiftAlg K) * shiftS j =
        shiftS j * opX - (j : K) • shiftS (j - 1) := by
      have h1 : shiftS j * polyX =
          (polyX + algebraMap K (LaurentShiftAlg K) (j : K)) * shiftS j := by
        rw [polyX, shiftS_mul_polyC, polyShift_apply_X, map_add,
          algebraMap_laurentShiftAlg, add_mul]
      have hj1 : j + -1 = j - 1 := by ring
      calc (opX : LaurentShiftAlg K) * shiftS j
          = polyX * (shiftS (-1) * shiftS j) := by rw [opX, mul_assoc]
        _ = polyX * shiftS (j - 1) := by rw [shiftS_mul_shiftS, add_comm (-1) j, hj1]
        _ = (polyX + algebraMap K (LaurentShiftAlg K) (j : K)) * (shiftS j * shiftS (-1)) -
              algebraMap K (LaurentShiftAlg K) (j : K) * shiftS (j - 1) := by
            rw [shiftS_mul_shiftS, hj1]
            noncomm_ring
        _ = ((polyX + algebraMap K (LaurentShiftAlg K) (j : K)) * shiftS j) * shiftS (-1) -
              (j : K) • shiftS (j - 1) := by
            rw [Algebra.smul_def, mul_assoc]
        _ = (shiftS j * polyX) * shiftS (-1) - (j : K) • shiftS (j - 1) := by rw [h1]
        _ = shiftS j * opX - (j : K) • shiftS (j - 1) := by rw [opX, mul_assoc]
    calc (opX : LaurentShiftAlg K) * laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T j)
        = ((opX : LaurentShiftAlg K) * laurentEmbed (LaurentPolynomial.C c)) * shiftS j := by
            rw [map_mul, laurentEmbed_T, mul_assoc]
      _ = laurentEmbed (LaurentPolynomial.C c) * ((opX : LaurentShiftAlg K) * shiftS j) := by
            rw [h_comm_c, mul_assoc]
      _ = laurentEmbed (LaurentPolynomial.C c) *
            (shiftS j * opX - (j : K) • shiftS (j - 1)) := by rw [h_Tj]
      _ = laurentEmbed (LaurentPolynomial.C c * LaurentPolynomial.T j) * opX -
            laurentEmbed (laurentDeriv (LaurentPolynomial.C c * LaurentPolynomial.T j)) := by
            rw [map_mul, laurentEmbed_T, Derivation.leibniz, laurentDeriv_C, smul_zero, add_zero,
              smul_eq_mul, laurentDeriv_T, map_mul, map_smul, laurentEmbed_T,
              Algebra.mul_smul_comm]
            noncomm_ring

end BasicDefs

section

variable {K : Type*} [CommRing K]

/-- The negative formal derivative $-\partial_D$ as an `id`-twisted derivation on
$R = \mathbb{K}[S, S^{-1}]$. -/
@[expose] def negLaurentDeriv :
    TauCeti.SigmaDerivation (AlgHom.id K K[T;T⁻¹]) where
  toLinearMap := -laurentDeriv.toLinearMap
  leibniz' a b := by
    change -laurentDeriv (a * b) = a * (-laurentDeriv b) + (-laurentDeriv a) * b
    rw [Derivation.leibniz]
    ring
  map_one' := by
    change -laurentDeriv (1 : K[T;T⁻¹]) = 0
    simp

@[simp]
lemma negLaurentDeriv_apply (r : K[T;T⁻¹]) :
    negLaurentDeriv r = -laurentDeriv r := rfl

end

/-- The Ore extension $R[X; -\partial_D]$ over $R = \mathbb{K}[S, S^{-1}]$. -/
abbrev LaurentOre (K : Type*) [CommRing K] :=
  TauCeti.OreExtension (AlgHom.id K K[T;T⁻¹]) (negLaurentDeriv (K := K))

section OreAndFaithfulness

variable {K : Type*} [CommRing K]

/-- Forward homomorphism $R[X; -\partial_D] \to_{\mathbb{K}} \mathcal{A}$ (`prop:ore`). -/
def oreToAlg : LaurentOre K →ₐ[K] LaurentShiftAlg K :=
  TauCeti.OreExtension.liftAlgHom laurentEmbed opX fun r ↦ by
    rw [AlgHom.id_apply, negLaurentDeriv_apply, map_neg, opX_mul_laurentEmbed, sub_eq_add_neg]

@[simp]
lemma oreToAlg_C (r : K[T;T⁻¹]) :
    oreToAlg (TauCeti.OreExtension.C r) = laurentEmbed r :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ r

@[simp]
lemma oreToAlg_X :
    oreToAlg (TauCeti.OreExtension.X : LaurentOre K) = opX :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

private def oreShiftS (j : ℤ) : LaurentOre K :=
  TauCeti.OreExtension.C (LaurentPolynomial.T j)

private lemma oreShiftS_zero : (oreShiftS 0 : LaurentOre K) = 1 := by
  rw [oreShiftS, LaurentPolynomial.T_zero,
    TauCeti.OreExtension.C_one (σ := AlgHom.id K K[T;T⁻¹]) (δ := negLaurentDeriv (K := K))]

private lemma oreShiftS_mul (j k : ℤ) :
    (oreShiftS j : LaurentOre K) * oreShiftS k = oreShiftS (j + k) := by
  rw [oreShiftS, oreShiftS, oreShiftS,
    ← TauCeti.OreExtension.C_mul (σ := AlgHom.id K K[T;T⁻¹]) (δ := negLaurentDeriv (K := K)),
    ← LaurentPolynomial.T_add]

private def orePolyX : LaurentOre K :=
  TauCeti.OreExtension.X * oreShiftS 1

private lemma oreShiftS_mul_orePolyX (j : ℤ) :
    (oreShiftS j : LaurentOre K) * orePolyX =
      (orePolyX + algebraMap K (LaurentOre K) (j : K)) * oreShiftS j := by
  have hcomm : (TauCeti.OreExtension.X : LaurentOre K) * oreShiftS j =
      oreShiftS j * TauCeti.OreExtension.X -
        algebraMap K (LaurentOre K) (j : K) * oreShiftS (j - 1) := by
    have h1 := TauCeti.OreExtension.X_mul_C_id
      (negLaurentDeriv (K := K)) (LaurentPolynomial.T j : K[T;T⁻¹])
    rw [negLaurentDeriv_apply, laurentDeriv_T, map_neg, map_smul,
      Algebra.smul_def, ← sub_eq_add_neg] at h1
    exact h1
  have hj1 : j - 1 + 1 = j := by ring
  have hj2 : j + 1 = 1 + j := by ring
  calc (oreShiftS j : LaurentOre K) * orePolyX
      = (oreShiftS j * TauCeti.OreExtension.X) * oreShiftS 1 := by
          rw [orePolyX, mul_assoc]
    _ = ((TauCeti.OreExtension.X : LaurentOre K) * oreShiftS j +
          algebraMap K (LaurentOre K) (j : K) * oreShiftS (j - 1)) * oreShiftS 1 := by
          rw [hcomm]; noncomm_ring
    _ = (TauCeti.OreExtension.X : LaurentOre K) * (oreShiftS j * oreShiftS 1) +
          algebraMap K (LaurentOre K) (j : K) * (oreShiftS (j - 1) * oreShiftS 1) := by
          noncomm_ring
    _ = (TauCeti.OreExtension.X : LaurentOre K) * (oreShiftS 1 * oreShiftS j) +
          algebraMap K (LaurentOre K) (j : K) * oreShiftS j := by
          rw [oreShiftS_mul, oreShiftS_mul, oreShiftS_mul, hj1, hj2]
    _ = (orePolyX + algebraMap K (LaurentOre K) (j : K)) * oreShiftS j := by
          rw [orePolyX]; noncomm_ring

private def orePolyC : K[X] →ₐ[K] LaurentOre K :=
  Polynomial.aeval orePolyX

private lemma oreShiftS_mul_orePolyC (j : ℤ) (p : K[X]) :
    (oreShiftS j : LaurentOre K) * orePolyC p = orePolyC (polyShift j p) * oreShiftS j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul,
      Polynomial.C_eq_algebraMap, AlgHom.commutes orePolyC c,
      ← mul_assoc (oreShiftS j), ← Algebra.commutes c (oreShiftS j),
      map_mul, AlgHom.commutes (polyShift j) c, AlgHom.commutes orePolyC c]
    simp only [mul_assoc]
    refine congrArg (algebraMap K (LaurentOre K) c * ·) ?_
    induction n with
    | zero => simp [orePolyC]
    | succ n ih =>
      rw [pow_succ, map_mul, ← mul_assoc, ih, mul_assoc,
        orePolyC, Polynomial.aeval_X, oreShiftS_mul_orePolyX]
      have hpow : (orePolyX + algebraMap K (LaurentOre K) (j : K)) ^ n *
          (orePolyX + algebraMap K (LaurentOre K) (j : K)) =
          (orePolyX + algebraMap K (LaurentOre K) (j : K)) ^ (n + 1) :=
        (pow_succ _ n).symm
      calc orePolyC (polyShift j (Polynomial.X ^ n)) *
            ((orePolyX + algebraMap K (LaurentOre K) (j : K)) * oreShiftS j)
          = ((orePolyX + algebraMap K (LaurentOre K) (j : K)) ^ n *
              (orePolyX + algebraMap K (LaurentOre K) (j : K))) * oreShiftS j := by
              simp [orePolyC, mul_assoc]
        _ = orePolyC (polyShift j (Polynomial.X ^ (n + 1))) * oreShiftS j := by
              rw [hpow]
              simp [orePolyC]

/-- Inverse homomorphism $\mathcal{A} \to_{\mathbb{K}} R[X; -\partial_D]$ (`prop:ore`). -/
def algToOre : LaurentShiftAlg K →ₐ[K] LaurentOre K where
  toFun a := a.toFinsupp.sum fun j p ↦ orePolyC p * oreShiftS j
  map_one' := by
    change (Finsupp.single (0 : ℤ) (1 : K[X])).sum (fun j p ↦ orePolyC p * oreShiftS j) = 1
    rw [Finsupp.sum_single_index]
    · simp [oreShiftS_zero]
    · simp
  map_mul' a b := by
    classical
    have h_lin_left : ∀ x y : LaurentShiftAlg K,
        ((x + y).toFinsupp.sum fun j p ↦ orePolyC p * oreShiftS j) =
          (x.toFinsupp.sum fun j p ↦ orePolyC p * oreShiftS j) +
          (y.toFinsupp.sum fun j p ↦ orePolyC p * oreShiftS j) := by
      intro x y
      change (x.toFinsupp + y.toFinsupp).sum _ = _
      rw [Finsupp.sum_add_index']
      · intro j; simp
      · intro j p q; simp [map_add, add_mul]
    have h_zero : ((0 : LaurentShiftAlg K).toFinsupp.sum
        fun j p ↦ orePolyC p * oreShiftS j) = 0 := by
      change (0 : ℤ →₀ K[X]).sum _ = 0; simp
    have h_single : ∀ (j : ℤ) (p : K[X]),
        ((shiftMonomial j p).toFinsupp.sum fun i q ↦ orePolyC q * oreShiftS i) =
          orePolyC p * oreShiftS j := by
      intro j p
      change (Finsupp.single j p).sum _ = _
      rw [Finsupp.sum_single_index]
      simp
    have h_sum_f : ∀ (s : Finset ℤ) (g : ℤ → LaurentShiftAlg K),
        ((∑ j ∈ s, g j).toFinsupp.sum fun i q ↦ orePolyC q * oreShiftS i) =
          ∑ j ∈ s, ((g j).toFinsupp.sum fun i q ↦ orePolyC q * oreShiftS i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [h_zero]
      | @insert x s hx ih => simp [Finset.sum_insert hx, h_lin_left, ih]
    have h_mon : ∀ (j k : ℤ) (p q : K[X]),
        ((shiftMonomial j p * shiftMonomial k q).toFinsupp.sum
          fun i r ↦ orePolyC r * oreShiftS i) =
          (orePolyC p * oreShiftS j) * (orePolyC q * oreShiftS k) := by
      intro j k p q
      rw [shiftMonomial_mul_shiftMonomial, h_single, map_mul, ← oreShiftS_mul,
        mul_assoc (orePolyC p), ← mul_assoc (orePolyC (polyShift j q)),
        ← oreShiftS_mul_orePolyC, mul_assoc, mul_assoc]
    conv_lhs => rw [← sum_shiftMonomial a, ← sum_shiftMonomial b]
    have h_mul_sum_l : ∀ (s : Finset ℤ) (g : ℤ → LaurentShiftAlg K) (y : LaurentShiftAlg K),
        (∑ j ∈ s, g j) * y = ∑ j ∈ s, g j * y := by
      intro s g y
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, add_mul, ih]
    have h_mul_sum_r : ∀ (x : LaurentShiftAlg K) (s : Finset ℤ) (g : ℤ → LaurentShiftAlg K),
        x * (∑ k ∈ s, g k) = ∑ k ∈ s, x * g k := by
      intro x s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert y s hy ih => simp [Finset.sum_insert hy, mul_add, ih]
    rw [h_mul_sum_l, h_sum_f]
    simp only [h_mul_sum_r, h_sum_f, h_mon]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    rfl
  map_zero' := by
    change (0 : ℤ →₀ K[X]).sum _ = 0; simp
  map_add' a b := by
    change (a.toFinsupp + b.toFinsupp).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro j; simp
    · intro j p q; simp [map_add, add_mul]
  commutes' c := by
    change (Finsupp.single (0 : ℤ) (Polynomial.C c)).sum
      (fun j p ↦ orePolyC p * oreShiftS j) = algebraMap K (LaurentOre K) c
    rw [Finsupp.sum_single_index (h_zero := by simp),
      Polynomial.C_eq_algebraMap, AlgHom.commutes orePolyC c, oreShiftS_zero, mul_one]

private lemma algToOre_shiftMonomial (j : ℤ) (p : K[X]) :
    algToOre (shiftMonomial j p) = orePolyC p * oreShiftS j := by
  change (Finsupp.single j p).sum (fun i q ↦ orePolyC q * oreShiftS i) = orePolyC p * oreShiftS j
  rw [Finsupp.sum_single_index]
  simp

private lemma oreToAlg_oreShiftS (j : ℤ) :
    oreToAlg (oreShiftS j : LaurentOre K) = shiftS j := by
  change TauCeti.OreExtension.liftAlgHom laurentEmbed opX _
    (TauCeti.OreExtension.C (LaurentPolynomial.T j : K[T;T⁻¹])) = shiftS j
  rw [TauCeti.OreExtension.liftAlgHom_C, laurentEmbed_T]

private lemma oreToAlg_orePolyX :
    oreToAlg (orePolyX : LaurentOre K) = polyX := by
  rw [orePolyX, map_mul, oreToAlg_X, oreToAlg_oreShiftS, opX, mul_assoc,
    shiftS_mul_shiftS, neg_add_cancel, shiftS_zero, mul_one]

private lemma oreToAlg_orePolyC (p : K[X]) :
    oreToAlg (orePolyC p) = polyC p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul,
      Polynomial.C_eq_algebraMap, AlgHom.commutes orePolyC c,
      AlgHom.commutes oreToAlg c, orePolyC, map_pow, Polynomial.aeval_X,
      map_pow, oreToAlg_orePolyX, map_mul, map_pow]
    rfl

/-- $\mathbb{K}$-algebra isomorphism $\mathcal{A} \simeq_{\mathbb{K}} R[X; -\partial_D]$
(`prop:ore`). -/
def oreEquiv : LaurentShiftAlg K ≃ₐ[K] LaurentOre K :=
  AlgEquiv.ofAlgHom algToOre oreToAlg
    (by
      apply TauCeti.OreExtension.algHom_ext
      · intro r
        simp only [AlgHom.comp_apply, AlgHom.id_apply, oreToAlg_C]
        induction r using LaurentPolynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | C_mul_T j c =>
          rw [map_mul, LaurentPolynomial.C_eq_algebraMap,
            AlgHom.commutes laurentEmbed c, map_mul,
            AlgHom.commutes algToOre c, TauCeti.OreExtension.C_mul,
            ← TauCeti.OreExtension.algebraMap_apply]
          congr 1
          rw [laurentEmbed_T, shiftS, algToOre_shiftMonomial, map_one, one_mul]
          rfl
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, oreToAlg_X]
        have hX : (opX : LaurentShiftAlg K) = shiftMonomial (-1) Polynomial.X := by
          rw [opX, polyX, polyC_mul_shiftS]
        rw [hX, algToOre_shiftMonomial, orePolyC, Polynomial.aeval_X,
          orePolyX, mul_assoc, oreShiftS_mul, add_neg_cancel, oreShiftS_zero, mul_one])
    (by
      ext a : 1
      change oreToAlg (algToOre a) = a
      conv_rhs => rw [← sum_shiftMonomial a]
      change oreToAlg (a.toFinsupp.sum fun j p ↦ orePolyC p * oreShiftS j) = _
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, oreToAlg_orePolyC, oreToAlg_oreShiftS, polyC_mul_shiftS, shiftCoeff])

/-- Unique right PBW normal form $T = \sum_{j=0}^N X^j r_j(D)$ in $\mathcal{A}$ (`prop:ore`). -/
theorem exists_unique_right_normal_form (T : LaurentShiftAlg K) :
    ∃! r : ℕ →₀ K[T;T⁻¹],
      T = r.sum fun j rj ↦ (opX : LaurentShiftAlg K) ^ j * laurentEmbed rj := by
  have hσ : Function.Bijective (AlgHom.id K K[T;T⁻¹]) := Function.bijective_id
  let e := TauCeti.OreExtension.rightCoeffLinearEquiv
    (δ := negLaurentDeriv (K := K)) hσ
  refine ⟨e (oreEquiv T), ?_, ?_⟩
  · have h1 := TauCeti.OreExtension.ofRightCoeff_rightCoeffLinearEquiv
      (δ := negLaurentDeriv (K := K)) hσ (oreEquiv T)
    rw [TauCeti.OreExtension.ofRightCoeff_apply] at h1
    have h2 : oreEquiv.symm (oreEquiv T) = T := oreEquiv.symm_apply_apply T
    rw [← h1, Finsupp.sum, map_sum] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change oreToAlg ((TauCeti.OreExtension.X : LaurentOre K) ^ j *
      TauCeti.OreExtension.C (e (oreEquiv T) j)) = _
    rw [map_mul, map_pow, oreToAlg_X, oreToAlg_C]
  · intro r hr
    have h3 : oreEquiv T = TauCeti.OreExtension.ofRightCoeff r := by
      rw [TauCeti.OreExtension.ofRightCoeff_apply, Finsupp.sum]
      have h4 : oreEquiv.symm (∑ x ∈ r.support,
          (TauCeti.OreExtension.X : LaurentOre K) ^ x * TauCeti.OreExtension.C (r x)) = T := by
        rw [map_sum, hr, Finsupp.sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change oreToAlg ((TauCeti.OreExtension.X : LaurentOre K) ^ j *
          TauCeti.OreExtension.C (r j)) = _
        rw [map_mul, map_pow, oreToAlg_X, oreToAlg_C]
      exact oreEquiv.symm.injective ((oreEquiv.symm_apply_apply T).trans h4.symm)
    dsimp only [e]
    rw [h3, TauCeti.OreExtension.rightCoeffLinearEquiv_ofRightCoeff]

/-- The natural polynomial representation
$\mathcal{A} \to_{\mathbb{K}} \mathrm{End}_{\mathbb{K}}(\mathbb{K}[x])$ (`lem:faithful`). -/
@[expose] def evalPolyHom : LaurentShiftAlg K →ₐ[K] Module.End K K[X] where
  toFun T :=
    { toFun := fun f ↦ T.toFinsupp.sum fun j t ↦ t * polyShift j f
      map_add' := fun f g ↦ by
        simp only [map_add, mul_add, Finsupp.sum_add]
      map_smul' := fun c f ↦ by
        simp only [map_smul, mul_smul_comm, Finsupp.smul_sum, RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun f ↦ ?_
    change (Finsupp.single (0 : ℤ) (1 : K[X])).sum (fun j t ↦ t * polyShift j f) = f
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  map_mul' T₁ T₂ := by
    classical
    refine LinearMap.ext fun f ↦ ?_
    have h_lin : ∀ (A B : LaurentShiftAlg K) (g : K[X]),
        ((A + B).toFinsupp.sum fun j t ↦ t * polyShift j g) =
          (A.toFinsupp.sum fun j t ↦ t * polyShift j g) +
          (B.toFinsupp.sum fun j t ↦ t * polyShift j g) := by
      intro A B g
      change (A.toFinsupp + B.toFinsupp).sum _ = _
      rw [Finsupp.sum_add_index']
      · intro j; simp
      · intro j p q; simp [add_mul]
    have h_zero : ∀ g : K[X],
        ((0 : LaurentShiftAlg K).toFinsupp.sum fun j t ↦ t * polyShift j g) = 0 := by
      intro g; change (0 : ℤ →₀ K[X]).sum _ = 0; simp
    have h_single : ∀ (j : ℤ) (t g : K[X]),
        ((shiftMonomial j t).toFinsupp.sum fun i p ↦ p * polyShift i g) = t * polyShift j g := by
      intro j t g
      change (Finsupp.single j t).sum _ = _
      rw [Finsupp.sum_single_index]
      simp
    have h_sum_f : ∀ (s : Finset ℤ) (u : ℤ → LaurentShiftAlg K) (g : K[X]),
        ((∑ j ∈ s, u j).toFinsupp.sum fun i p ↦ p * polyShift i g) =
          ∑ j ∈ s, ((u j).toFinsupp.sum fun i p ↦ p * polyShift i g) := by
      intro s u g
      induction s using Finset.induction_on with
      | empty => simp [h_zero]
      | @insert x s hx ih => simp [Finset.sum_insert hx, h_lin, ih]
    have h_mul_sum_l : ∀ (s : Finset ℤ) (u : ℤ → LaurentShiftAlg K) (B : LaurentShiftAlg K),
        (∑ j ∈ s, u j) * B = ∑ j ∈ s, u j * B := by
      intro s u B
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih => simp [Finset.sum_insert hx, add_mul, ih]
    have h_mul_sum_r : ∀ (A : LaurentShiftAlg K) (s : Finset ℤ) (u : ℤ → LaurentShiftAlg K),
        A * (∑ k ∈ s, u k) = ∑ k ∈ s, A * u k := by
      intro A s u
      induction s using Finset.induction_on with
      | empty => simp
      | @insert y s hy ih => simp [Finset.sum_insert hy, mul_add, ih]
    change ((T₁ * T₂).toFinsupp.sum fun j t ↦ t * polyShift j f) =
      T₁.toFinsupp.sum fun j t ↦ t * polyShift j (T₂.toFinsupp.sum fun k q ↦ q * polyShift k f)
    conv_lhs => rw [← sum_shiftMonomial T₁, ← sum_shiftMonomial T₂]
    rw [h_mul_sum_l, h_sum_f]
    simp only [h_mul_sum_r, h_sum_f, shiftMonomial_mul_shiftMonomial, h_single]
    rw [Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, polyShift_comp, mul_assoc]
    rfl
  map_zero' := by
    refine LinearMap.ext fun f ↦ ?_
    change (0 : ℤ →₀ K[X]).sum (fun j t ↦ t * polyShift j f) = 0
    simp
  map_add' T₁ T₂ := by
    refine LinearMap.ext fun f ↦ ?_
    change (T₁.toFinsupp + T₂.toFinsupp).sum (fun j t ↦ t * polyShift j f) =
      (T₁.toFinsupp.sum fun j t ↦ t * polyShift j f) +
      (T₂.toFinsupp.sum fun j t ↦ t * polyShift j f)
    rw [Finsupp.sum_add_index']
    · intro j; simp
    · intro j p q; simp [add_mul]
  commutes' c := by
    refine LinearMap.ext fun f ↦ ?_
    change (Finsupp.single (0 : ℤ) (Polynomial.C c)).sum
      (fun j t ↦ t * polyShift j f) = c • f
    rw [Finsupp.sum_single_index (h_zero := by simp), polyShift_zero,
      AlgHom.id_apply, Polynomial.C_mul']

lemma evalPolyHom_apply (T : LaurentShiftAlg K) (f : K[X]) :
    evalPolyHom T f = T.toFinsupp.sum fun j t ↦ t * polyShift j f := rfl

@[simp]
lemma evalPolyHom_shiftMonomial (j : ℤ) (t f : K[X]) :
    evalPolyHom (shiftMonomial j t) f = t * polyShift j f := by
  change (Finsupp.single j t).sum (fun i p ↦ p * polyShift i f) = t * polyShift j f
  rw [Finsupp.sum_single_index]
  simp

@[simp]
lemma evalPolyHom_shiftS (j : ℤ) (f : K[X]) :
    evalPolyHom (shiftS j) f = polyShift j f := by
  rw [shiftS, evalPolyHom_shiftMonomial, one_mul]

@[simp]
lemma evalPolyHom_polyC (p f : K[X]) :
    evalPolyHom (polyC p) f = p * f := by
  change (Finsupp.single (0 : ℤ) p).sum (fun j t ↦ t * polyShift j f) = p * f
  rw [Finsupp.sum_single_index (h_zero := by simp), polyShift_zero, AlgHom.id_apply]

@[simp]
lemma evalPolyHom_opD (f : K[X]) :
    evalPolyHom opD f = polyShift 1 f - f := by
  rw [opD, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, evalPolyHom_shiftS]

@[simp]
lemma evalPolyHom_opX (f : K[X]) :
    evalPolyHom opX f = Polynomial.X * polyShift (-1) f := by
  rw [opX, map_mul, mul_apply_eq_comp, evalPolyHom_shiftS, polyX, evalPolyHom_polyC]

@[simp]
lemma evalPolyHom_opF (f : K[X]) :
    evalPolyHom opF f = f - polyShift 1 f := by
  rw [opF, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, evalPolyHom_shiftS]

/-- Faithfulness of the polynomial action of $\mathcal{A}$ on $\mathbb{K}[x]$ in
characteristic zero (`lem:faithful`). -/
theorem evalPolyHom_injective [IsDomain K] [CharZero K] :
    Function.Injective (evalPolyHom : LaurentShiftAlg K →ₐ[K] Module.End K K[X]) := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  have h_pow : ∀ r : ℕ,
      ∑ j ∈ T.toFinsupp.support,
        shiftCoeff T j * (Polynomial.X + Polynomial.C (j : K)) ^ r = 0 := by
    intro r
    have hr := congrFun (congrArg DFunLike.coe hT) (Polynomial.X ^ r)
    simpa [evalPolyHom_apply, Finsupp.sum, shiftCoeff] using hr
  have h_shift_pow : ∀ m : ℕ,
      ∑ j ∈ T.toFinsupp.support, (j : K) ^ m • shiftCoeff T j = 0 := by
    intro m
    have h_binom : ∀ j : ℤ,
        (j : K) ^ m • shiftCoeff T j =
          ∑ r ∈ Finset.range (m + 1),
            (m.choose r : K) • ((-Polynomial.X) ^ (m - r) *
              (shiftCoeff T j * (Polynomial.X + Polynomial.C (j : K)) ^ r)) := by
      intro j
      have hj : Polynomial.C (j : K) =
          (Polynomial.X + Polynomial.C (j : K)) + (-Polynomial.X) := by ring
      have hjm : (Polynomial.C (j : K)) ^ m =
          ∑ r ∈ Finset.range (m + 1),
            (Polynomial.X + Polynomial.C (j : K)) ^ r * (-Polynomial.X) ^ (m - r) *
              (m.choose r : K[X]) := by
        conv_lhs => rw [hj, add_pow]
      calc (j : K) ^ m • shiftCoeff T j
          = Polynomial.C ((j : K) ^ m) * shiftCoeff T j :=
              (Polynomial.C_mul' (a := (j : K) ^ m) (f := shiftCoeff T j)).symm
        _ = (Polynomial.C (j : K)) ^ m * shiftCoeff T j := by rw [map_pow]
        _ = ∑ r ∈ Finset.range (m + 1),
              (m.choose r : K) • ((-Polynomial.X) ^ (m - r) *
                (shiftCoeff T j * (Polynomial.X + Polynomial.C (j : K)) ^ r)) := by
              rw [hjm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← Polynomial.C_eq_natCast, Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
              ring
    simp_rw [h_binom]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp_rw [← Finset.smul_sum, ← Finset.mul_sum, h_pow r, mul_zero, smul_zero]
  have h_eval_poly : ∀ P : K[X],
      ∑ j ∈ T.toFinsupp.support, P.eval (j : K) • shiftCoeff T j = 0 := by
    intro P
    conv_lhs =>
      arg 2; ext j
      rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hsm : ∀ j : ℤ, (P.coeff m * (j : K) ^ m) • shiftCoeff T j =
        P.coeff m • ((j : K) ^ m • shiftCoeff T j) := fun j ↦ mul_smul _ _ _
    simp_rw [hsm, ← Finset.smul_sum, h_shift_pow m, smul_zero]
  refine shiftCoeff_ext fun j₀ ↦ ?_
  by_cases hj₀ : j₀ ∈ T.toFinsupp.support
  · let P : K[X] := ∏ k ∈ T.toFinsupp.support.erase j₀, (Polynomial.X - Polynomial.C (k : K))
    have hP_zero : ∀ j ∈ T.toFinsupp.support, j ≠ j₀ → P.eval (j : K) = 0 := by
      intro j hj hne
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hj⟩) ?_
      simp
    have hP_ne : P.eval (j₀ : K) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro k hk
      have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun h ↦ hne (Int.cast_injective h.symm)
    have hsum := h_eval_poly P
    rw [Finset.sum_eq_single j₀] at hsum
    · rw [shiftCoeff_zero]
      exact (smul_eq_zero.mp hsum).resolve_left hP_ne
    · intro j hj hne
      rw [hP_zero j hj hne, zero_smul]
    · intro hnot
      exact False.elim (hnot hj₀)
  · exact Finsupp.notMem_support_iff.mp hj₀

end OreAndFaithfulness

end Papers.arxiv_2608_09962
