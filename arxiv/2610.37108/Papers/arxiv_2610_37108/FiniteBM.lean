module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Finite
   $\mathbf{BM}$-algebras and fixed-point combinators", arXiv:2610.37108,
   https://arxiv.org/abs/2610.37108v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37108.FiniteBMI
public import Papers.arxiv_2610_37108.LeftIdeals

/-!
# Finite BM-Algebras, Stabilizers, and Non-Standard Fixed-Point Combinators

This module completes the resolution of the finite algebraic Smullyan problem from Takuma Imamura,
*Finite $\mathbf{BM}$--algebras and fixed-point combinators*, proving that every finite
$\mathbf{BM}$-algebra possesses a $\mathbf{Y}$-element:

1. **Eventual images coincide with fixed-point sets in finite $\mathbf{BM}$-algebras**:
   Combining the $\mathbf{BMI}$-algebra structure on the quotient $\mathcal{Q} = A_\infty / {\sim}$
   (`CombinatoryLogic.LimitQuot`) with idempotence of finite $\mathbf{BMI}$-algebras
   (`CombinatoryLogic.mul_self_of_finite_bmiAlgebra`) and triviality of $\beta$ on $A / {\sim_1}$
   (`CombinatoryLogic.bComb_mul_extEquiv_self`), we prove that for every element $a$ of a finite
   $\mathbf{BM}$-algebra $A$, the eventual image $L_a^\infty[A]$ is precisely the set of fixed
   points of the left translation $L_a$
   (`CombinatoryLogic.mem_eventualImage_iff_mul_eq_self`,
   `CombinatoryLogic.eventualImage_eq_fixedPoints`).

2. **Statman's combinator $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$
   and triangular weak reductions**:
   We define `CombinatoryLogic.statmanCombinator` together with the auxiliary term sequence
   $A_n = (\mathbf{B} x)^n (\mathbf{B}\mathbf{M}(\mathbf{B} x))$
   (`CombinatoryLogic.statmanAux`), prove the multi-step weak reductions
   $T x \to_w^* \mathbf{M} A_1$ (`CombinatoryLogic.statmanCombinator_mul_weakRed_one`),
   $\mathbf{M} A_n \to_w^* x^n (\mathbf{M} A_{n+1})$
   (`CombinatoryLogic.mConst_mul_statmanAux_weakRed`), and
   $T x \to_w^* x^{n(n+1)/2} (\mathbf{M} A_{n+1})$
   (`CombinatoryLogic.statmanCombinator_mul_weakRed_triangular`), and deduce that for every
   $r \in \mathbb{N}$ there exists $R$ with $T x \to_w^* x^r R$
   (`CombinatoryLogic.exists_weakRed_statmanCombinator_mul`).

3. **Non-standard fixed-point combinators and algebraic stabilizers**:
   We define closed non-standard fixed-point combinators
   (`CombinatoryLogic.BMTerm.IsNonStandardFPC`) and magma stabilizers
   (`CombinatoryLogic.IsStabilizer`), verify that `statmanCombinator` is a
   non-standard fixed-point combinator (`CombinatoryLogic.isNonStandardFPC_statmanCombinator`), and
   prove that in any (not necessarily finite) $\mathbf{BM}$-algebra $A$, the interpretation
   $T^{\mathcal{A}}$ of a non-standard fixed-point combinator is a stabilizer
   (`CombinatoryLogic.isStabilizer_interp_of_isNonStandardFPC`).

4. **Existence of $\mathbf{Y}$-elements in all finite $\mathbf{BM}$-algebras**:
   In any finite $\mathbf{BM}$-algebra, stabilizers coincide with $\mathbf{Y}$-elements
   (`CombinatoryLogic.isStabilizer_iff_isYElement_of_finite`), so every non-standard fixed-point
   combinator interprets to a $\mathbf{Y}$-element
   (`CombinatoryLogic.isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC`,
   `CombinatoryLogic.isYElement_interp_statmanCombinator_of_finite`). Consequently, every finite
   $\mathbf{BM}$-algebra — and in particular every $\mathbf{BM}$-algebra of cardinality at most
   $12$ — has a $\mathbf{Y}$-element (`CombinatoryLogic.hasYElement_of_finite_bmAlgebra`,
   `CombinatoryLogic.hasYElement_of_card_le_twelve`), no homomorphism into a finite
   $\mathbf{BM}$-algebra can separate $Y x$ from $x (Y x)$ across all closed $\mathbf{BM}$-terms
   (`CombinatoryLogic.no_finite_bm_separating_invariant`), and on the non-idempotent,
   non-associative benchmark `CombinatoryLogic.ThreeElemBMMagma`, `statmanCombinator` evaluates to
   its unique $\mathbf{Y}$-element $0$
   (`CombinatoryLogic.ThreeElemBMMagma.interp_statmanCombinator`).

## Main declarations

- `CombinatoryLogic.mul_eq_self_of_mem_eventualImage`,
  `CombinatoryLogic.mem_eventualImage_iff_mul_eq_self`,
  `CombinatoryLogic.eventualImage_eq_fixedPoints`,
  `CombinatoryLogic.eventualImage_eq_setOf_mul_eq_self`: the eventual image $L_a^\infty[A]$ in any
  finite $\mathbf{BM}$-algebra equals the fixed-point set of $L_a$.
- `CombinatoryLogic.statmanCombinator`, `CombinatoryLogic.statmanAux`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_zero`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_one`,
  `CombinatoryLogic.mConst_mul_statmanAux_weakRed`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_triangular`,
  `CombinatoryLogic.exists_weakRed_statmanCombinator_mul`: Statman's closed $\mathbf{BM}$-term
  $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$ and its triangular weak
  reductions.
- `CombinatoryLogic.BMTerm.IsNonStandardFPC`,
  `CombinatoryLogic.BMTerm.isNonStandardFPC_iff_of_var`,
  `CombinatoryLogic.isNonStandardFPC_statmanCombinator`: syntactic non-standard fixed-point
  combinators in the $\mathbf{BM}$-fragment and inhabitation by `statmanCombinator`.
- `CombinatoryLogic.IsStabilizer`,
  `CombinatoryLogic.isStabilizer_interp_of_isNonStandardFPC`,
  `CombinatoryLogic.isStabilizer_interp_statmanCombinator`: algebraic stabilizers and the
  interpretation theorem on arbitrary $\mathbf{BM}$-algebras.
- `CombinatoryLogic.isYElement_of_isStabilizer`,
  `CombinatoryLogic.isStabilizer_iff_isYElement_of_finite`,
  `CombinatoryLogic.isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC`,
  `CombinatoryLogic.isYElement_interp_statmanCombinator_of_finite`,
  `CombinatoryLogic.hasYElement_of_finite_bmAlgebra`,
  `CombinatoryLogic.hasYElement_of_card_le_twelve`: every non-standard fixed-point combinator yields
  a $\mathbf{Y}$-element in every finite $\mathbf{BM}$-algebra.
- `CombinatoryLogic.not_exists_finite_bmAlgebra_separating_fpc`,
  `CombinatoryLogic.no_finite_bm_separating_invariant`,
  `CombinatoryLogic.ThreeElemBMMagma.interp_statmanCombinator`: absence of finite separating
  $\mathbf{BM}$-algebra invariants and concrete evaluation on `ThreeElemBMMagma`.

## Source correspondence

Corresponds to `main.tex`:

- `\label{cor:eventual-image-fixed-point}`:
  `CombinatoryLogic.mul_eq_self_of_mem_eventualImage`,
  `CombinatoryLogic.mem_eventualImage_iff_mul_eq_self`,
  `CombinatoryLogic.eventualImage_eq_fixedPoints`,
  `CombinatoryLogic.eventualImage_eq_setOf_mul_eq_self`.
- `\label{exa:ns-fpc}`:
  `CombinatoryLogic.statmanCombinator`, `CombinatoryLogic.statmanAux`,
  `CombinatoryLogic.iterMulLeft_bConst_mul_weakRed`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_zero`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_one`,
  `CombinatoryLogic.mConst_mul_statmanAux_weakRed`,
  `CombinatoryLogic.statmanCombinator_mul_weakRed_triangular`,
  `CombinatoryLogic.exists_weakRed_statmanCombinator_mul`,
  `CombinatoryLogic.BMTerm.IsNonStandardFPC`,
  `CombinatoryLogic.BMTerm.isNonStandardFPC_iff_of_var`,
  `CombinatoryLogic.isNonStandardFPC_statmanCombinator`,
  `CombinatoryLogic.IsStabilizer`.
- `\label{thm:ns-fpc-is-stabiliser}`:
  `CombinatoryLogic.isStabilizer_interp_of_isNonStandardFPC`,
  `CombinatoryLogic.isStabilizer_interp_statmanCombinator`.
- `\label{thm:ns-fpc-is-y}`:
  `CombinatoryLogic.isYElement_of_isStabilizer`,
  `CombinatoryLogic.isStabilizer_iff_isYElement_of_finite`,
  `CombinatoryLogic.isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC`,
  `CombinatoryLogic.isYElement_interp_statmanCombinator_of_finite`,
  `CombinatoryLogic.eval_statmanCombinator_mul_eq_of_finite`,
  `CombinatoryLogic.not_exists_finite_bmAlgebra_separating_fpc`,
  `CombinatoryLogic.no_finite_bm_separating_invariant`.
- `\label{cor:finite-bm-has-y}`:
  `CombinatoryLogic.hasYElement_of_finite_bmAlgebra`.
- `\label{obs:sat-observation}`, `\label{app:code-availability}`:
  `CombinatoryLogic.hasYElement_of_card_le_twelve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CombinatoryLogic

/-! ### Eventual images and fixed points in finite $\mathbf{BM}$-algebras -/

section EventualImageFixedPoints

variable {A : Type*} [BMAlgebra A] [Finite A]

/-- In a finite $\mathbf{BM}$-algebra $A$, every element $x$ in the eventual image $L_a^\infty[A]$
is a fixed point of left multiplication by $a$ ($a \ast x = x$). -/
theorem mul_eq_self_of_mem_eventualImage {a x : A} (hx : x ∈ eventualImage a) : a * x = x := by
  obtain ⟨y, hy, hy_eq⟩ := (bijOn_leftTrans_eventualImage a).surjOn hx
  rw [leftTrans_apply] at hy_eq
  have hy_inf : y ∈ limitIdeal A := eventualImage_subset_limitIdeal a hy
  obtain ⟨a_inf, ha_inf, ha_eq⟩ := exists_mem_limitIdeal_extEquiv a
  have ha_idem_quot :
      LimitQuot.ofMem (a_inf * a_inf) (mul_mem_limitIdeal ha_inf ha_inf) =
        LimitQuot.ofMem a_inf ha_inf := by
    rw [LimitQuot.ofMem_mul]
    exact mul_self_of_finite_bmiAlgebra (LimitQuot.ofMem a_inf ha_inf)
  have ha_idem : extEquiv 1 (a_inf * a_inf) a_inf :=
    LimitQuot.ofMem_eq_ofMem_iff.mp ha_idem_quot
  have hba : extEquiv 2 (bComb * a_inf) a_inf :=
    extEquiv_one_iff_extEquiv_two.mp (bComb_mul_extEquiv_self a_inf)
  have ha_y : a * y = a_inf * y := extEquiv_one_iff.mp ha_eq y hy_inf
  have hay_inf : a_inf * y ∈ limitIdeal A := mul_mem_limitIdeal ha_inf hy_inf
  calc
    a * x = a * (a * y) := by rw [← hy_eq]
    _ = a * (a_inf * y) := by rw [ha_y]
    _ = a_inf * (a_inf * y) := extEquiv_one_iff.mp ha_eq (a_inf * y) hay_inf
    _ = bComb * a_inf * a_inf * y := (bComb_mul_mul_mul a_inf a_inf y).symm
    _ = a_inf * a_inf * y := extEquiv_two_iff.mp hba a_inf ha_inf y hy_inf
    _ = a_inf * y := extEquiv_one_iff.mp ha_idem y hy_inf
    _ = a * y := ha_y.symm
    _ = x := hy_eq

/-- In a finite $\mathbf{BM}$-algebra $A$, an element $x \in A$ belongs to the eventual image
$L_a^\infty[A]$ if and only if $a \ast x = x$. -/
theorem mem_eventualImage_iff_mul_eq_self (a x : A) :
    x ∈ eventualImage a ↔ a * x = x :=
  ⟨mul_eq_self_of_mem_eventualImage, mem_eventualImage_of_fixed⟩

/-- In a finite $\mathbf{BM}$-algebra $A$, the eventual image $L_a^\infty[A]$ equals the set of
fixed points `Function.fixedPoints (leftTrans a)` of $L_a$. -/
theorem eventualImage_eq_fixedPoints (a : A) :
    eventualImage a = Function.fixedPoints (leftTrans a) := by
  ext x
  rw [mem_eventualImage_iff_mul_eq_self, Function.mem_fixedPoints_iff, leftTrans_apply]

/-- Set-comprehension form of `eventualImage_eq_fixedPoints`: in a finite $\mathbf{BM}$-algebra $A$,
$L_a^\infty[A] = \{x \in A \mid a \ast x = x\}$. -/
theorem eventualImage_eq_setOf_mul_eq_self (a : A) :
    eventualImage a = {x : A | a * x = x} :=
  Set.ext (mem_eventualImage_iff_mul_eq_self a)

end EventualImageFixedPoints

/-! ### Statman's combinator $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$
-/

section StatmanCombinator

/-- Statman's non-standard fixed-point combinator
$T := \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$ in the
$\mathbf{BM}$-fragment over a variable alphabet $V$. -/
def statmanCombinator {V : Type*} : BMTerm V :=
  BMTerm.bConst * BMTerm.mConst *
    (BMTerm.bConst * (BMTerm.bConst * BMTerm.mConst) * BMTerm.bConst)

/-- Definitional unfolding of `statmanCombinator`. -/
theorem statmanCombinator_def {V : Type*} :
    (statmanCombinator : BMTerm V) =
      BMTerm.bConst * BMTerm.mConst *
        (BMTerm.bConst * (BMTerm.bConst * BMTerm.mConst) * BMTerm.bConst) := rfl

@[simp, grind =]
theorem mapVars_statmanCombinator {V W : Type*} (f : V → W) :
    (statmanCombinator : BMTerm V).mapVars f = statmanCombinator := rfl

@[simp, grind =]
theorem castEmpty_statmanCombinator {V : Type*} :
    (statmanCombinator : BMTerm Empty).castEmpty = (statmanCombinator : BMTerm V) := rfl

@[simp, grind =]
theorem eval_statmanCombinator {V A : Type*} [BMAlgebra A] (val : V → A) :
    (statmanCombinator : BMTerm V).eval val =
      bComb * mComb * (bComb * (bComb * mComb) * bComb) := rfl

/-- Interpretation of the closed combinator `statmanCombinator` in a $\mathbf{BM}$-algebra $A$. -/
theorem interp_statmanCombinator (A : Type*) [BMAlgebra A] :
    (statmanCombinator : BMTerm Empty).interp A =
      bComb * mComb * (bComb * (bComb * mComb) * bComb) := rfl

/-- Auxiliary term sequence $A_n := (\mathbf{B} x)^n (\mathbf{B}\mathbf{M}(\mathbf{B} x))$ governing
the weak reduction of `statmanCombinator * .var x`. -/
def statmanAux {V : Type*} (x : V) (n : ℕ) : BMTerm V :=
  iterMulLeft (BMTerm.bConst * BMTerm.var x) n
    (BMTerm.bConst * BMTerm.mConst * (BMTerm.bConst * BMTerm.var x))

/-- Definitional unfolding of `statmanAux`. -/
theorem statmanAux_def {V : Type*} (x : V) (n : ℕ) :
    statmanAux x n =
      iterMulLeft (BMTerm.bConst * BMTerm.var x) n
        (BMTerm.bConst * BMTerm.mConst * (BMTerm.bConst * BMTerm.var x)) := rfl

@[simp, grind =]
theorem statmanAux_zero {V : Type*} (x : V) :
    statmanAux x 0 = BMTerm.bConst * BMTerm.mConst * (BMTerm.bConst * BMTerm.var x) := rfl

@[simp, grind =]
theorem statmanAux_succ {V : Type*} (x : V) (n : ℕ) :
    statmanAux x (n + 1) = BMTerm.bConst * BMTerm.var x * statmanAux x n := rfl

@[simp, grind =]
theorem mapVars_statmanAux {V W : Type*} (f : V → W) (x : V) (n : ℕ) :
    (statmanAux x n).mapVars f = statmanAux (f x) n := by
  rw [statmanAux_def, statmanAux_def, BMTerm.mapVars_iterMulLeft]
  rfl

/-- Iterated composition reduction $((\mathbf{B} t)^n u) v \to_w^* t^n (u v)$ in `BMTerm V`. -/
theorem iterMulLeft_bConst_mul_weakRed {V : Type*} (t u v : BMTerm V) (n : ℕ) :
    BMTerm.WeakRed (iterMulLeft (.bConst * t) n u * v) (iterMulLeft t n (u * v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterMulLeft_succ, iterMulLeft_succ]
    exact BMTerm.WeakRed.head (.stepB t (iterMulLeft (.bConst * t) n u) v) (ih.mul_right t)

/-- Initial two-step weak reduction $T x \to_w^* \mathbf{M} A_0$ for `statmanCombinator`. -/
theorem statmanCombinator_mul_weakRed_zero {V : Type*} (x : V) :
    BMTerm.WeakRed (statmanCombinator * BMTerm.var x) (BMTerm.mConst * statmanAux x 0) := by
  rw [statmanCombinator_def, statmanAux_zero]
  refine BMTerm.WeakRed.head
    (.stepB .mConst (.bConst * (.bConst * .mConst) * .bConst) (.var x)) ?_
  exact BMTerm.WeakRed.single (.appRight (.stepB (.bConst * .mConst) .bConst (.var x)))

/-- Multi-step weak reduction $\mathbf{M} A_n \to_w^* x^n (\mathbf{M} A_{n+1})$ for all
$n \in \mathbb{N}$. -/
theorem mConst_mul_statmanAux_weakRed {V : Type*} (x : V) (n : ℕ) :
    BMTerm.WeakRed (BMTerm.mConst * statmanAux x n)
      (iterMulLeft (BMTerm.var x) n (BMTerm.mConst * statmanAux x (n + 1))) := by
  refine BMTerm.WeakRed.head (.stepM (statmanAux x n)) ?_
  have hiter :
      BMTerm.WeakRed (statmanAux x n * statmanAux x n)
        (iterMulLeft (BMTerm.var x) n (statmanAux x 0 * statmanAux x n)) := by
    conv_lhs => rw [statmanAux_def x n, ← statmanAux_zero x]
    exact iterMulLeft_bConst_mul_weakRed (.var x) (statmanAux x 0) (statmanAux x n) n
  refine hiter.trans (BMTerm.WeakRed.iterMulLeft (.refl _) n ?_)
  rw [statmanAux_zero, statmanAux_succ]
  exact BMTerm.WeakRed.single (.stepB .mConst (.bConst * .var x) (statmanAux x n))

/-- Multi-step weak reduction $T x \to_w^* \mathbf{M} A_1$ for `statmanCombinator`. -/
theorem statmanCombinator_mul_weakRed_one {V : Type*} (x : V) :
    BMTerm.WeakRed (statmanCombinator * BMTerm.var x) (BMTerm.mConst * statmanAux x 1) :=
  (statmanCombinator_mul_weakRed_zero x).trans (mConst_mul_statmanAux_weakRed x 0)

private lemma triangular_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by
    rw [Nat.mul_add (n + 1) n 2, Nat.mul_comm (n + 1) n]
  rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private lemma le_triangular (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n _ =>
    rw [triangular_succ]
    exact Nat.le_add_left (n + 1) (n * (n + 1) / 2)

/-- Triangular weak reduction $T x \to_w^* x^{n(n+1)/2} (\mathbf{M} A_{n+1})$ for every
$n \in \mathbb{N}$. -/
theorem statmanCombinator_mul_weakRed_triangular {V : Type*} (x : V) (n : ℕ) :
    BMTerm.WeakRed (statmanCombinator * BMTerm.var x)
      (iterMulLeft (BMTerm.var x) (n * (n + 1) / 2) (BMTerm.mConst * statmanAux x (n + 1))) := by
  induction n with
  | zero => exact statmanCombinator_mul_weakRed_one x
  | succ n ih =>
    rw [triangular_succ, iterMulLeft_add]
    exact ih.trans (BMTerm.WeakRed.iterMulLeft (.refl _) (n * (n + 1) / 2)
      (mConst_mul_statmanAux_weakRed x (n + 1)))

/-- For every variable $x \in V$ and every $r \in \mathbb{N}$, `statmanCombinator * .var x` weakly
reduces to a term of the form $x^r R$. -/
theorem exists_weakRed_statmanCombinator_mul {V : Type*} (x : V) (r : ℕ) :
    ∃ R : BMTerm V,
      BMTerm.WeakRed (statmanCombinator * BMTerm.var x) (iterMulLeft (BMTerm.var x) r R) := by
  refine ⟨iterMulLeft (.var x) (r * (r + 1) / 2 - r) (.mConst * statmanAux x (r + 1)), ?_⟩
  rw [← iterMulLeft_add, Nat.add_sub_of_le (le_triangular r)]
  exact statmanCombinator_mul_weakRed_triangular x r

end StatmanCombinator

/-! ### Non-standard fixed-point combinators and algebraic stabilizers -/

/-- A closed $\mathbf{BM}$-term $T$ is a non-standard fixed-point combinator if for every
$r \in \mathbb{N}$ there exists a one-variable $\mathbf{BM}$-term $R$ satisfying
$T x =_w x^r R$. -/
def BMTerm.IsNonStandardFPC (T : BMTerm Empty) : Prop :=
  ∀ r : ℕ, ∃ R : BMTerm Unit,
    BMTerm.WeakEq (T.castEmpty * BMTerm.var ()) (iterMulLeft (BMTerm.var ()) r R)

/-- Definitional unfolding of `BMTerm.IsNonStandardFPC`. -/
theorem BMTerm.isNonStandardFPC_def (T : BMTerm Empty) :
    T.IsNonStandardFPC =
      ∀ r : ℕ, ∃ R : BMTerm Unit,
        BMTerm.WeakEq (T.castEmpty * BMTerm.var ()) (iterMulLeft (BMTerm.var ()) r R) := rfl

@[simp, grind =]
theorem BMTerm.isNonStandardFPC_iff {T : BMTerm Empty} :
    T.IsNonStandardFPC ↔
      ∀ r : ℕ, ∃ R : BMTerm Unit,
        BMTerm.WeakEq (T.castEmpty * BMTerm.var ()) (iterMulLeft (BMTerm.var ()) r R) := Iff.rfl

/-- Variable-polymorphic instantiation of `BMTerm.IsNonStandardFPC`: for any variable $x \in V$ and
$r \in \mathbb{N}$, there exists $R \in \mathcal{T}_{\mathbf{BM}}(V)$ with $T x =_w x^r R$. -/
theorem BMTerm.IsNonStandardFPC.weakEq_iterMulLeft {T : BMTerm Empty} (hT : T.IsNonStandardFPC)
    {V : Type*} (x : V) (r : ℕ) :
    ∃ R : BMTerm V,
      BMTerm.WeakEq (T.castEmpty * BMTerm.var x) (iterMulLeft (BMTerm.var x) r R) := by
  obtain ⟨R, hR⟩ := hT r
  have hm := hR.mapVars (fun _ : Unit ↦ x)
  simp only [BMTerm.mapVars_mul, BMTerm.mapVars_castEmpty, BMTerm.mapVars_var,
    BMTerm.mapVars_iterMulLeft] at hm
  exact ⟨R.mapVars (fun _ : Unit ↦ x), hm⟩

/-- Over any variable alphabet $V$ containing a variable $x$, `T.IsNonStandardFPC` is equivalent to
$\forall r \in \mathbb{N},\; \exists R \in \mathcal{T}_{\mathbf{BM}}(V),\; T x =_w x^r R$. -/
theorem BMTerm.isNonStandardFPC_iff_of_var {T : BMTerm Empty} {V : Type*} (x : V) :
    T.IsNonStandardFPC ↔
      ∀ r : ℕ, ∃ R : BMTerm V,
        BMTerm.WeakEq (T.castEmpty * BMTerm.var x) (iterMulLeft (BMTerm.var x) r R) := by
  refine ⟨fun hT r ↦ hT.weakEq_iterMulLeft x r, fun h r ↦ ?_⟩
  obtain ⟨R, hR⟩ := h r
  have hm := hR.mapVars (fun _ : V ↦ ())
  simp only [BMTerm.mapVars_mul, BMTerm.mapVars_castEmpty, BMTerm.mapVars_var,
    BMTerm.mapVars_iterMulLeft] at hm
  exact ⟨R.mapVars (fun _ : V ↦ ()), hm⟩

/-- Statman's combinator $T = \mathbf{B}\mathbf{M}(\mathbf{B}(\mathbf{B}\mathbf{M})\mathbf{B})$ is a
non-standard fixed-point combinator. -/
theorem isNonStandardFPC_statmanCombinator :
    (statmanCombinator : BMTerm Empty).IsNonStandardFPC := by
  intro r
  obtain ⟨R, hR⟩ := exists_weakRed_statmanCombinator_mul () r
  exact ⟨R, by rw [castEmpty_statmanCombinator]; exact .of_weakRed hR⟩

/-- An element $\xi$ of a magma $A$ is a stabilizer if $\xi \ast a \in L_a^\infty[A]$ holds for
every $a \in A$. -/
def IsStabilizer {A : Type*} [Mul A] (ξ : A) : Prop :=
  ∀ a : A, ξ * a ∈ eventualImage a

/-- Definitional unfolding of `IsStabilizer`. -/
theorem isStabilizer_def {A : Type*} [Mul A] (ξ : A) :
    IsStabilizer ξ = ∀ a : A, ξ * a ∈ eventualImage a := rfl

@[simp, grind =]
theorem isStabilizer_iff {A : Type*} [Mul A] {ξ : A} :
    IsStabilizer ξ ↔ ∀ a : A, ξ * a ∈ eventualImage a := Iff.rfl

/-- Every $\mathbf{Y}$-element of a magma is a stabilizer. -/
theorem IsYElement.isStabilizer {A : Type*} [Mul A] {y : A} (hy : IsYElement y) :
    IsStabilizer y :=
  fun a ↦ mem_eventualImage_of_fixed (hy a).symm

/-- In any $\mathbf{BM}$-algebra $A$, the interpretation $T^{\mathcal{A}}$ of any non-standard
fixed-point combinator $T$ is a stabilizer. -/
theorem isStabilizer_interp_of_isNonStandardFPC {A : Type*} [BMAlgebra A] {T : BMTerm Empty}
    (hT : T.IsNonStandardFPC) : IsStabilizer (T.interp A) := by
  rw [isStabilizer_iff]
  intro a
  rw [mem_eventualImage_iff_iterMulLeft]
  intro r
  obtain ⟨R, hR⟩ := hT r
  have heval := BMTerm.eval_eq_of_weakEq (fun _ : Unit ↦ a) hR
  simp only [BMTerm.eval_mul, BMTerm.eval_castEmpty, BMTerm.eval_var,
    BMTerm.eval_iterMulLeft] at heval
  exact ⟨R.eval (fun _ : Unit ↦ a), heval.symm⟩

/-- In any $\mathbf{BM}$-algebra $A$, the interpretation of `statmanCombinator` is a stabilizer. -/
theorem isStabilizer_interp_statmanCombinator (A : Type*) [BMAlgebra A] :
    IsStabilizer ((statmanCombinator : BMTerm Empty).interp A) :=
  isStabilizer_interp_of_isNonStandardFPC isNonStandardFPC_statmanCombinator

/-! ### Existence of $\mathbf{Y}$-elements in finite $\mathbf{BM}$-algebras -/

section FiniteBMYElements

/-- In a finite $\mathbf{BM}$-algebra $A$, every stabilizer is a $\mathbf{Y}$-element. -/
theorem isYElement_of_isStabilizer {A : Type*} [BMAlgebra A] [Finite A] {ξ : A}
    (hξ : IsStabilizer ξ) : IsYElement ξ :=
  fun a ↦ (mul_eq_self_of_mem_eventualImage (hξ a)).symm

/-- In a finite $\mathbf{BM}$-algebra $A$, an element $\xi \in A$ is a stabilizer if and only if it
is a $\mathbf{Y}$-element. -/
theorem isStabilizer_iff_isYElement_of_finite {A : Type*} [BMAlgebra A] [Finite A] {ξ : A} :
    IsStabilizer ξ ↔ IsYElement ξ :=
  ⟨isYElement_of_isStabilizer, IsYElement.isStabilizer⟩

/-- In any finite $\mathbf{BM}$-algebra $A$, the interpretation $T^{\mathcal{A}}$ of any
non-standard fixed-point combinator $T$ is a $\mathbf{Y}$-element. -/
theorem isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC {A : Type*} [BMAlgebra A]
    [Finite A] {T : BMTerm Empty} (hT : T.IsNonStandardFPC) : IsYElement (T.interp A) :=
  isYElement_of_isStabilizer (isStabilizer_interp_of_isNonStandardFPC hT)

/-- In any finite $\mathbf{BM}$-algebra $A$, the interpretation of `statmanCombinator` is a
$\mathbf{Y}$-element. -/
theorem isYElement_interp_statmanCombinator_of_finite {A : Type*} [BMAlgebra A] [Finite A] :
    IsYElement ((statmanCombinator : BMTerm Empty).interp A) :=
  isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC isNonStandardFPC_statmanCombinator

/-- In any finite $\mathbf{BM}$-algebra $A$, `statmanCombinator` satisfies the fixed-point equation
$(T u)^{\mathcal{A}} = (u (T u))^{\mathcal{A}}$ under every valuation. -/
theorem eval_statmanCombinator_mul_eq_of_finite {V A : Type*} [BMAlgebra A] [Finite A]
    (val : V → A) (u : BMTerm V) :
    (statmanCombinator * u).eval val = (u * (statmanCombinator * u)).eval val := by
  have hcast : (statmanCombinator : BMTerm V).eval val =
      (statmanCombinator : BMTerm Empty).interp A := by
    rw [← castEmpty_statmanCombinator, BMTerm.eval_castEmpty]
  simp only [BMTerm.eval_mul, hcast]
  exact isYElement_interp_statmanCombinator_of_finite (u.eval val)

/-- Every finite $\mathbf{BM}$-algebra has a $\mathbf{Y}$-element. -/
theorem hasYElement_of_finite_bmAlgebra (A : Type*) [BMAlgebra A] [Finite A] :
    HasYElement A :=
  ⟨(statmanCombinator : BMTerm Empty).interp A, isYElement_interp_statmanCombinator_of_finite⟩

/-- Every $\mathbf{BM}$-algebra of cardinality at most $12$ has a $\mathbf{Y}$-element. -/
theorem hasYElement_of_card_le_twelve (A : Type*) [BMAlgebra A] (hcard : ENat.card A ≤ 12) :
    HasYElement A := by
  have _ : Finite A := ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top (12 : ℕ)))
  exact hasYElement_of_finite_bmAlgebra A

/-- Any $\mathbf{BM}$-algebra homomorphism out of `BMQuot V` maps the equivalence class of an
embedded closed term `t.castEmpty` to `t.interp A`. -/
@[simp, grind =]
theorem BMHom.map_mk_castEmpty {V A : Type*} [BMAlgebra A] (f : BMHom (BMQuot V) A)
    (t : BMTerm Empty) : f (BMQuot.mk t.castEmpty) = t.interp A := by
  have hmk : BMQuot.mk (t.castEmpty : BMTerm V) = t.interp (BMQuot V) := by
    rw [← BMQuot.eval_mk_var t.castEmpty, BMTerm.eval_castEmpty]
  rw [hmk, BMTerm.map_interp]

/-- For every finite $\mathbf{BM}$-algebra $A$, homomorphism
$f \colon \mathcal{T}_{\mathbf{BM}}(V) / {=_w} \to A$, non-standard fixed-point combinator $T$, and
term $u$, the images $f([T u])$ and $f([u (T u)])$ are equal. -/
theorem map_mk_castEmpty_mul_eq_of_finite_bmAlgebra_of_isNonStandardFPC {V A : Type*} [BMAlgebra A]
    [Finite A] (f : BMHom (BMQuot V) A) {T : BMTerm Empty} (hT : T.IsNonStandardFPC)
    (u : BMTerm V) :
    f (BMQuot.mk (T.castEmpty * u)) = f (BMQuot.mk (u * (T.castEmpty * u))) := by
  simp only [BMQuot.mk_mul, map_mul, BMHom.map_mk_castEmpty]
  exact isYElement_interp_of_finite_bmAlgebra_of_isNonStandardFPC hT (f (BMQuot.mk u))

/-- Given any variable symbol $x \in V$, there is no pair $(A, f)$ of a finite
$\mathbf{BM}$-algebra $A$ and a homomorphism $f \colon \mathcal{T}_{\mathbf{BM}}(V) / {=_w} \to A$
satisfying $f([Y x]) \neq f([x (Y x)])$ for all closed $\mathbf{BM}$-terms $Y$. -/
theorem not_exists_finite_bmAlgebra_separating_fpc.{u} {V : Type*} (x : V) :
    ¬ ∃ (A : Type u) (_ : BMAlgebra A) (_ : Finite A) (f : BMHom (BMQuot V) A),
      ∀ Y : BMTerm Empty,
        f (BMQuot.mk (Y.castEmpty * .var x)) ≠
          f (BMQuot.mk (.var x * (Y.castEmpty * .var x))) := by
  rintro ⟨A, _, _, f, hf⟩
  exact hf statmanCombinator
    (map_mk_castEmpty_mul_eq_of_finite_bmAlgebra_of_isNonStandardFPC f
      isNonStandardFPC_statmanCombinator (.var x))

/-- Over any nonempty variable alphabet $V$, there is no pair $(A, f)$ of a finite
$\mathbf{BM}$-algebra $A$ and a homomorphism $f \colon \mathcal{T}_{\mathbf{BM}}(V) / {=_w} \to A$
satisfying $f([Y x]) \neq f([x (Y x)])$ for all closed $\mathbf{BM}$-terms $Y$ and variables
$x \in V$. -/
theorem no_finite_bm_separating_invariant.{u} (V : Type*) [Nonempty V] :
    ¬ ∃ (A : Type u) (_ : BMAlgebra A) (_ : Finite A) (f : BMHom (BMQuot V) A),
      ∀ (Y : BMTerm Empty) (x : V),
        f (BMQuot.mk (Y.castEmpty * .var x)) ≠
          f (BMQuot.mk (.var x * (Y.castEmpty * .var x))) := by
  let ⟨x⟩ := ‹Nonempty V›
  rintro ⟨A, hBM, hFin, f, hf⟩
  exact not_exists_finite_bmAlgebra_separating_fpc x ⟨A, hBM, hFin, f, fun Y ↦ hf Y x⟩

end FiniteBMYElements

/-! ### Concrete benchmark on `ThreeElemBMMagma` -/

namespace ThreeElemBMMagma

/-- In the three-element non-idempotent, non-associative $\mathbf{BM}$-algebra
`ThreeElemBMMagma`, `statmanCombinator` evaluates to the unique $\mathbf{Y}$-element `e0`. -/
@[simp, grind =]
theorem interp_statmanCombinator :
    (statmanCombinator : BMTerm Empty).interp ThreeElemBMMagma = e0 := rfl

/-- In `ThreeElemBMMagma`, the eventual image of every element $a \in \{0, 1, 2\}$ is $\{0\}$. -/
theorem eventualImage_eq_singleton_e0 (a : ThreeElemBMMagma) :
    eventualImage a = {e0} := by
  ext x
  rw [mem_eventualImage_iff_mul_eq_self, Set.mem_singleton_iff]
  rcases a with ⟨a⟩
  rcases x with ⟨x⟩
  simp only [ThreeElemBMMagma.ext_iff, val_mul, val_e0]
  revert a x
  decide

/-- In `ThreeElemBMMagma`, the stabilizers are precisely $\{0\}$. -/
theorem isStabilizer_iff_eq_e0 {x : ThreeElemBMMagma} :
    IsStabilizer x ↔ x = e0 :=
  isStabilizer_iff_isYElement_of_finite.trans isYElement_iff_eq_e0

end ThreeElemBMMagma

end CombinatoryLogic
