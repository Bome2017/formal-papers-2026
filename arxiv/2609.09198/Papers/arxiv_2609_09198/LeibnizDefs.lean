module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import Papers.arxiv_2609_09198.Defs

/-!
# Bracket Arrangements and Leibniz Derivations

Definitions and Lie subalgebra structures for bracket arrangements and Leibniz derivations in
Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J.
Math., 2026), recalling bracket arrangements, $f$-Leibniz, order-$n$ Leibniz, and left/right
Leibniz derivations from `NonAssocRing` and defining their local counterparts via
`reflexiveHullSubmodule`.

## Main declarations

- `BracketTree`, `BracketArrangement`, `leftArrangement`, `rightArrangement`,
  `BracketTree.eval`, `BracketArrangement.eval`, `BracketArrangement.toMultilinearMap`
- `IsFLeibnizDer`, `fLeibnizDerSubmodule`, `fLeibnizDerSubmodule_eq_multilinearDer`,
  `fLeibnizDerLieSubalgebra`, `leibnizDerSubmodule`, `leibnizDerLieSubalgebra`,
  `leftLeibnizDerSubmodule`, `leftLeibnizDerLieSubalgebra`,
  `rightLeibnizDerSubmodule`, `rightLeibnizDerLieSubalgebra`
- `leibnizDerSet`, `leftLeibnizDerSet`, `rightLeibnizDerSet`
- `localFLeibnizDerSubmodule`, `localFLeibnizDerSubmodule_eq_multilinearLocDer`,
  `localLeibnizDerSubmodule`, `localLeftLeibnizDerSubmodule`, `localRightLeibnizDerSubmodule`,
  `localLeibnizDerSet`, `localLeftLeibnizDerSet`, `localRightLeibnizDerSet`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`): Remark 2.9 (L241), `\label{def:local-Leibniz-derivation}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Bracket trees, arrangements, and multilinear realization -/

section BracketArrangements

/-- A full binary tree representing an arrangement of brackets in a nonassociative product. -/
public abbrev BracketTree := NonAssocRing.BracketTree
/-- A single leaf of a bracket tree. -/
public abbrev BracketTree.leaf : BracketTree := NonAssocRing.BracketTree.leaf
/-- A binary internal node combining two bracket subtrees. -/
public abbrev BracketTree.node (l r : BracketTree) : BracketTree :=
  NonAssocRing.BracketTree.node l r
/-- Number of leaves of a bracket tree. -/
public abbrev BracketTree.leaves (t : BracketTree) : ℕ := NonAssocRing.BracketTree.leaves t
theorem BracketTree.leaves_leaf : BracketTree.leaf.leaves = 1 :=
  NonAssocRing.BracketTree.leaves_leaf
theorem BracketTree.leaves_node (l r : BracketTree) :
    (BracketTree.node l r).leaves = l.leaves + r.leaves := NonAssocRing.BracketTree.leaves_node l r
theorem BracketTree.leaves_pos (t : BracketTree) : 0 < t.leaves :=
  NonAssocRing.BracketTree.leaves_pos t
/-- The left-associated bracket arrangement $l(n)$ of length $n$. -/
public abbrev BracketTree.leftTree (n : ℕ) : BracketTree := NonAssocRing.BracketTree.leftTree n
/-- The right-associated bracket arrangement $r(n)$ of length $n$. -/
public abbrev BracketTree.rightTree (n : ℕ) : BracketTree := NonAssocRing.BracketTree.rightTree n
theorem BracketTree.leftTree_leaves {n : ℕ} (hn : 1 ≤ n) : (BracketTree.leftTree n).leaves = n :=
  NonAssocRing.BracketTree.leftTree_leaves hn
theorem BracketTree.rightTree_leaves {n : ℕ} (hn : 1 ≤ n) : (BracketTree.rightTree n).leaves = n :=
  NonAssocRing.BracketTree.rightTree_leaves hn
/-- The type $\mathcal{F}_n$ of all bracket arrangements of length `n`. -/
public abbrev BracketArrangement (n : ℕ) := NonAssocRing.BracketArrangement n
/-- Underlying bracket tree of a bracket arrangement. -/
public abbrev BracketArrangement.tree {n : ℕ} (f : BracketArrangement n) : BracketTree :=
  NonAssocRing.BracketArrangement.tree f
/-- Proof that a bracket arrangement of length `n` has `n` leaves. -/
public abbrev BracketArrangement.leaves_eq {n : ℕ} (f : BracketArrangement n) :
    f.tree.leaves = n := NonAssocRing.BracketArrangement.leaves_eq f
theorem BracketArrangement.ext {n : ℕ} {f g : BracketArrangement n} (h : f.tree = g.tree) : f = g :=
  NonAssocRing.BracketArrangement.ext h
theorem BracketArrangement.ext_iff {n : ℕ} {f g : BracketArrangement n} :
    f = g ↔ f.tree = g.tree := NonAssocRing.BracketArrangement.ext_iff
/-- The left-associated bracket arrangement $l(n) \in \mathcal{F}_n$ for $n \ge 1$. -/
public abbrev leftArrangement {n : ℕ} (hn : 1 ≤ n) : BracketArrangement n :=
  NonAssocRing.leftArrangement hn
/-- The right-associated bracket arrangement $r(n) \in \mathcal{F}_n$ for $n \ge 1$. -/
public abbrev rightArrangement {n : ℕ} (hn : 1 ≤ n) : BracketArrangement n :=
  NonAssocRing.rightArrangement hn
/-- Evaluation of a bracket tree `t` on a tuple `x : Fin t.leaves → A` in a magma `A`. -/
public abbrev BracketTree.eval {A : Type*} [Mul A] (t : BracketTree) (x : Fin t.leaves → A) : A :=
  NonAssocRing.BracketTree.eval t x
theorem BracketTree.eval_leaf {A : Type*} [Mul A] (x : Fin 1 → A) :
    BracketTree.leaf.eval x = x 0 := NonAssocRing.BracketTree.eval_leaf x
theorem BracketTree.eval_node {A : Type*} [Mul A] (l r : BracketTree)
    (x : Fin (l.leaves + r.leaves) → A) :
    (BracketTree.node l r).eval x =
      l.eval (fun i ↦ x (Fin.castAdd r.leaves i)) *
        r.eval (fun j ↦ x (Fin.natAdd l.leaves j)) := NonAssocRing.BracketTree.eval_node l r x
/-- Evaluation $[x_1, \dots, x_n]_f$ of $f \in \mathcal{F}_n$ on $x : \mathrm{Fin}\,n \to A$. -/
public abbrev BracketArrangement.eval {A : Type*} [Mul A] {n : ℕ} (f : BracketArrangement n)
    (x : Fin n → A) : A := NonAssocRing.BracketArrangement.eval f x
theorem BracketArrangement.eval_def {A : Type*} [Mul A] {n : ℕ} (f : BracketArrangement n)
    (x : Fin n → A) : f.eval x = f.tree.eval (x ∘ Fin.cast f.leaves_eq) :=
  NonAssocRing.BracketArrangement.eval_def f x
/-- Viewing $[x_1, \dots, x_n]_f$ as an $R$-multilinear map $A^n \to A$ (Remark 2.9). -/
public abbrev BracketArrangement.toMultilinearMap (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : BracketArrangement n) : (Fin n → A) →ₘₗ[R] A :=
  NonAssocRing.BracketArrangement.toMultilinearMap R A f
theorem BracketArrangement.toMultilinearMap_apply (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {n : ℕ} (f : BracketArrangement n) (x : Fin n → A) :
    f.toMultilinearMap R A x = f.eval x :=
  NonAssocRing.BracketArrangement.toMultilinearMap_apply R A f x

end BracketArrangements

/-! ### 2. $f$-Leibniz, Leibniz, and local Leibniz derivations -/

section LeibnizDerivations

/-- `D` is an $f$-Leibniz derivation if $D([x]_f) = \sum_i [x[i \mapsto D(x_i)]]_f$. -/
public abbrev IsFLeibnizDer (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {n : ℕ} (f : BracketArrangement n) (D : Module.End R A) : Prop :=
  NonAssocRing.IsFLeibnizDer R A f D
theorem isFLeibnizDer_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    {n : ℕ} (f : BracketArrangement n) (D : Module.End R A) :
    IsFLeibnizDer R A f D ↔
      ∀ x : Fin n → A, D (f.eval x) = ∑ i : Fin n, f.eval (Function.update x i (D (x i))) :=
  NonAssocRing.isFLeibnizDer_iff
theorem isFLeibnizDer_iff (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] {n : ℕ} (f : BracketArrangement n) (D : Module.End R A) :
    IsFLeibnizDer R A f D ↔
      ∀ x : Fin n → A, D (f.eval x) = ∑ i : Fin n, f.eval (Function.update x i (D (x i))) :=
  NonAssocRing.isFLeibnizDer_iff

section LeibnizSubmodules

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The submodule $\mathrm{LDer}_f(A) \subseteq \mathrm{End}_R(A)$ of $f$-Leibniz derivations. -/
public abbrev fLeibnizDerSubmodule {n : ℕ} (f : BracketArrangement n) :
    Submodule R (Module.End R A) := NonAssocRing.fLeibnizDerSubmodule R A f
theorem mem_fLeibnizDerSubmodule_iff {n : ℕ} (f : BracketArrangement n) {D : Module.End R A} :
    D ∈ fLeibnizDerSubmodule R A f ↔ IsFLeibnizDer R A f D :=
  NonAssocRing.mem_fLeibnizDerSubmodule_iff

/-- `fLeibnizDerSubmodule R A f` coincides with `multilinearDerLieSubalgebra` for the singleton
family `fun _ : Unit ↦ f.toMultilinearMap R A` (Remark 2.9). -/
theorem fLeibnizDerSubmodule_eq_multilinearDer {n : ℕ} (f : BracketArrangement n) :
    fLeibnizDerSubmodule R A f =
      (multilinearDerLieSubalgebra (fun _ : Unit ↦ f.toMultilinearMap R A)).toSubmodule := by
  ext D
  simp only [NonAssocRing.mem_fLeibnizDerSubmodule_iff, NonAssocRing.isFLeibnizDer_iff,
    LieSubalgebra.mem_toSubmodule, mem_multilinearDerLieSubalgebra_iff, isMultilinearDer_iff,
    BracketArrangement.toMultilinearMap_apply]
  exact ⟨fun h _ x ↦ h x, fun h x ↦ h () x⟩

/-- The Lie subalgebra $\mathrm{LDer}_f(A) \subseteq \mathrm{End}_R(A)$ (Remark 2.9). -/
public abbrev fLeibnizDerLieSubalgebra {n : ℕ} (f : BracketArrangement n) :
    LieSubalgebra R (Module.End R A) := NonAssocRing.fLeibnizDerLieSubalgebra R A f
theorem toSubmodule_fLeibnizDerLieSubalgebra {n : ℕ} (f : BracketArrangement n) :
    (fLeibnizDerLieSubalgebra R A f).toSubmodule = fLeibnizDerSubmodule R A f :=
  NonAssocRing.toSubmodule_fLeibnizDerLieSubalgebra R A f
theorem mem_fLeibnizDerLieSubalgebra_iff {n : ℕ} (f : BracketArrangement n) {D : Module.End R A} :
    D ∈ fLeibnizDerLieSubalgebra R A f ↔ IsFLeibnizDer R A f D :=
  NonAssocRing.mem_fLeibnizDerLieSubalgebra_iff
/-- The submodule $\mathrm{LDer}_n(A) = \bigcap_{f \in \mathcal{F}_n} \mathrm{LDer}_f(A)$. -/
public noncomputable abbrev leibnizDerSubmodule (n : ℕ) : Submodule R (Module.End R A) :=
  NonAssocRing.leibnizDerSubmodule R A n
theorem mem_leibnizDerSubmodule_iff {n : ℕ} {D : Module.End R A} :
    D ∈ leibnizDerSubmodule R A n ↔ ∀ f : BracketArrangement n, IsFLeibnizDer R A f D :=
  NonAssocRing.mem_leibnizDerSubmodule_iff
/-- The Lie subalgebra $\mathrm{LDer}_n(A)$ under the commutator bracket (Remark 2.9). -/
public noncomputable abbrev leibnizDerLieSubalgebra (n : ℕ) : LieSubalgebra R (Module.End R A) :=
  NonAssocRing.leibnizDerLieSubalgebra R A n
theorem mem_leibnizDerLieSubalgebra_iff {n : ℕ} {D : Module.End R A} :
    D ∈ leibnizDerLieSubalgebra R A n ↔ ∀ f : BracketArrangement n, IsFLeibnizDer R A f D :=
  NonAssocRing.mem_leibnizDerLieSubalgebra_iff
theorem toSubmodule_leibnizDerLieSubalgebra (n : ℕ) :
    (leibnizDerLieSubalgebra R A n).toSubmodule = leibnizDerSubmodule R A n :=
  NonAssocRing.toSubmodule_leibnizDerLieSubalgebra R A n
/-- The submodule $\mathrm{LDer}_{l(n)}(A)$ of left Leibniz derivations of order `n ≥ 1`. -/
public abbrev leftLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) : Submodule R (Module.End R A) :=
  NonAssocRing.leftLeibnizDerSubmodule R A hn
theorem leftLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    leftLeibnizDerSubmodule R A hn = fLeibnizDerSubmodule R A (leftArrangement hn) :=
  NonAssocRing.leftLeibnizDerSubmodule_def R A hn
theorem mem_leftLeibnizDerSubmodule_iff {n : ℕ} (hn : 1 ≤ n) {D : Module.End R A} :
    D ∈ leftLeibnizDerSubmodule R A hn ↔ IsFLeibnizDer R A (leftArrangement hn) D :=
  NonAssocRing.mem_leftLeibnizDerSubmodule_iff
/-- The Lie subalgebra $\mathrm{LDer}_{l(n)}(A)$ of order `n ≥ 1` (Remark 2.9). -/
public abbrev leftLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    LieSubalgebra R (Module.End R A) := NonAssocRing.leftLeibnizDerLieSubalgebra R A hn
theorem leftLeibnizDerLieSubalgebra_def {n : ℕ} (hn : 1 ≤ n) :
    leftLeibnizDerLieSubalgebra R A hn = fLeibnizDerLieSubalgebra R A (leftArrangement hn) :=
  NonAssocRing.leftLeibnizDerLieSubalgebra_def R A hn
theorem toSubmodule_leftLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    (leftLeibnizDerLieSubalgebra R A hn).toSubmodule = leftLeibnizDerSubmodule R A hn :=
  NonAssocRing.toSubmodule_leftLeibnizDerLieSubalgebra R A hn
theorem mem_leftLeibnizDerLieSubalgebra_iff {n : ℕ} (hn : 1 ≤ n) {D : Module.End R A} :
    D ∈ leftLeibnizDerLieSubalgebra R A hn ↔ IsFLeibnizDer R A (leftArrangement hn) D :=
  NonAssocRing.mem_leftLeibnizDerLieSubalgebra_iff
/-- The submodule $\mathrm{LDer}_{r(n)}(A)$ of right Leibniz derivations of order `n ≥ 1`. -/
public abbrev rightLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) : Submodule R (Module.End R A) :=
  NonAssocRing.rightLeibnizDerSubmodule R A hn
theorem rightLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    rightLeibnizDerSubmodule R A hn = fLeibnizDerSubmodule R A (rightArrangement hn) :=
  NonAssocRing.rightLeibnizDerSubmodule_def R A hn
theorem mem_rightLeibnizDerSubmodule_iff {n : ℕ} (hn : 1 ≤ n) {D : Module.End R A} :
    D ∈ rightLeibnizDerSubmodule R A hn ↔ IsFLeibnizDer R A (rightArrangement hn) D :=
  NonAssocRing.mem_rightLeibnizDerSubmodule_iff
/-- The Lie subalgebra $\mathrm{LDer}_{r(n)}(A)$ of order `n ≥ 1` (Remark 2.9). -/
public abbrev rightLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    LieSubalgebra R (Module.End R A) := NonAssocRing.rightLeibnizDerLieSubalgebra R A hn
theorem rightLeibnizDerLieSubalgebra_def {n : ℕ} (hn : 1 ≤ n) :
    rightLeibnizDerLieSubalgebra R A hn = fLeibnizDerLieSubalgebra R A (rightArrangement hn) :=
  NonAssocRing.rightLeibnizDerLieSubalgebra_def R A hn
theorem toSubmodule_rightLeibnizDerLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    (rightLeibnizDerLieSubalgebra R A hn).toSubmodule = rightLeibnizDerSubmodule R A hn :=
  NonAssocRing.toSubmodule_rightLeibnizDerLieSubalgebra R A hn
theorem mem_rightLeibnizDerLieSubalgebra_iff {n : ℕ} (hn : 1 ≤ n) {D : Module.End R A} :
    D ∈ rightLeibnizDerLieSubalgebra R A hn ↔ IsFLeibnizDer R A (rightArrangement hn) D :=
  NonAssocRing.mem_rightLeibnizDerLieSubalgebra_iff
/-- The set $\mathrm{LDer}(A) = \bigcup_{n \ge 2} \mathrm{LDer}_n(A)$. -/
public abbrev leibnizDerSet : Set (Module.End R A) := NonAssocRing.leibnizDerSet R A
theorem leibnizDerSet_def :
    leibnizDerSet R A = {D | ∃ n : ℕ, 2 ≤ n ∧ D ∈ leibnizDerSubmodule R A n} :=
  NonAssocRing.leibnizDerSet_def R A
theorem mem_leibnizDerSet_iff {D : Module.End R A} :
    D ∈ leibnizDerSet R A ↔ ∃ n : ℕ, 2 ≤ n ∧ D ∈ leibnizDerSubmodule R A n :=
  NonAssocRing.mem_leibnizDerSet_iff
/-- The set $\mathrm{LDer}_l(A) = \bigcup_{n \ge 2} \mathrm{LDer}_{l(n)}(A)$. -/
public abbrev leftLeibnizDerSet : Set (Module.End R A) := NonAssocRing.leftLeibnizDerSet R A
theorem leftLeibnizDerSet_def :
    leftLeibnizDerSet R A =
      {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ leftLeibnizDerSubmodule R A (by omega : 1 ≤ n)} :=
  NonAssocRing.leftLeibnizDerSet_def R A
theorem mem_leftLeibnizDerSet_iff {D : Module.End R A} :
    D ∈ leftLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ leftLeibnizDerSubmodule R A (by omega : 1 ≤ n) :=
  NonAssocRing.mem_leftLeibnizDerSet_iff

/-- The set $\mathrm{LDer}_r(A) = \bigcup_{n \ge 2} \mathrm{LDer}_{r(n)}(A)$. -/
public abbrev rightLeibnizDerSet : Set (Module.End R A) := NonAssocRing.rightLeibnizDerSet R A
theorem rightLeibnizDerSet_def :
    rightLeibnizDerSet R A =
      {D | ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ rightLeibnizDerSubmodule R A (by omega : 1 ≤ n)} :=
  NonAssocRing.rightLeibnizDerSet_def R A
theorem mem_rightLeibnizDerSet_iff {D : Module.End R A} :
    D ∈ rightLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), D ∈ rightLeibnizDerSubmodule R A (by omega : 1 ≤ n) :=
  NonAssocRing.mem_rightLeibnizDerSet_iff

/-- The submodule $\mathrm{LocLDer}_f(A) = \mathrm{Ref}_a(\mathrm{LDer}_f(A))$ of local
$f$-Leibniz derivations. -/
noncomputable def localFLeibnizDerSubmodule {n : ℕ} (f : BracketArrangement n) :
    Submodule R (Module.End R A) := reflexiveHullSubmodule (fLeibnizDerSubmodule R A f)
theorem localFLeibnizDerSubmodule_def {n : ℕ} (f : BracketArrangement n) :
    localFLeibnizDerSubmodule R A f = reflexiveHullSubmodule (fLeibnizDerSubmodule R A f) := (rfl)
@[simp, grind =] theorem mem_localFLeibnizDerSubmodule_iff {n : ℕ} (f : BracketArrangement n)
    {Δ : Module.End R A} :
    Δ ∈ localFLeibnizDerSubmodule R A f ↔
      ∀ x : A, ∃ D ∈ fLeibnizDerSubmodule R A f, Δ x = D x := by
  rw [localFLeibnizDerSubmodule_def, mem_reflexiveHullSubmodule_iff]

/-- `localFLeibnizDerSubmodule R A f` coincides with `multilinearLocDerSubmodule` for the
singleton family `fun _ : Unit ↦ f.toMultilinearMap R A`. -/
theorem localFLeibnizDerSubmodule_eq_multilinearLocDer {n : ℕ} (f : BracketArrangement n) :
    localFLeibnizDerSubmodule R A f =
      multilinearLocDerSubmodule (fun _ : Unit ↦ f.toMultilinearMap R A) := by
  rw [localFLeibnizDerSubmodule_def, multilinearLocDerSubmodule_def,
    fLeibnizDerSubmodule_eq_multilinearDer]

/-- The submodule $\mathrm{LocLDer}_n(A) = \mathrm{Ref}_a(\mathrm{LDer}_n(A))$ of local Leibniz
derivations of order `n`. -/
noncomputable def localLeibnizDerSubmodule (n : ℕ) : Submodule R (Module.End R A) :=
  reflexiveHullSubmodule (leibnizDerSubmodule R A n)
theorem localLeibnizDerSubmodule_def (n : ℕ) :
    localLeibnizDerSubmodule R A n = reflexiveHullSubmodule (leibnizDerSubmodule R A n) := (rfl)
@[simp, grind =] theorem mem_localLeibnizDerSubmodule_iff {n : ℕ} {Δ : Module.End R A} :
    Δ ∈ localLeibnizDerSubmodule R A n ↔
      ∀ x : A, ∃ D ∈ leibnizDerSubmodule R A n, Δ x = D x := by
  rw [localLeibnizDerSubmodule_def, mem_reflexiveHullSubmodule_iff]

/-- The submodule $\mathrm{LocLDer}_{l(n)}(A)$ of local left Leibniz derivations (`n ≥ 1`). -/
noncomputable def localLeftLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Submodule R (Module.End R A) := localFLeibnizDerSubmodule R A (leftArrangement hn)
theorem localLeftLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    localLeftLeibnizDerSubmodule R A hn = localFLeibnizDerSubmodule R A (leftArrangement hn) :=
  (rfl)
@[simp, grind =] theorem mem_localLeftLeibnizDerSubmodule_iff {n : ℕ} (hn : 1 ≤ n)
    {Δ : Module.End R A} :
    Δ ∈ localLeftLeibnizDerSubmodule R A hn ↔
      ∀ x : A, ∃ D ∈ leftLeibnizDerSubmodule R A hn, Δ x = D x := by
  rw [localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def,
    mem_reflexiveHullSubmodule_iff, leftLeibnizDerSubmodule_def]

/-- The submodule $\mathrm{LocLDer}_{r(n)}(A)$ of local right Leibniz derivations (`n ≥ 1`). -/
noncomputable def localRightLeibnizDerSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Submodule R (Module.End R A) := localFLeibnizDerSubmodule R A (rightArrangement hn)
theorem localRightLeibnizDerSubmodule_def {n : ℕ} (hn : 1 ≤ n) :
    localRightLeibnizDerSubmodule R A hn = localFLeibnizDerSubmodule R A (rightArrangement hn) :=
  (rfl)
@[simp, grind =] theorem mem_localRightLeibnizDerSubmodule_iff {n : ℕ} (hn : 1 ≤ n)
    {Δ : Module.End R A} :
    Δ ∈ localRightLeibnizDerSubmodule R A hn ↔
      ∀ x : A, ∃ D ∈ rightLeibnizDerSubmodule R A hn, Δ x = D x := by
  rw [localRightLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def,
    mem_reflexiveHullSubmodule_iff, rightLeibnizDerSubmodule_def]

/-- The set $\mathrm{LocLDer}(A) = \bigcup_{n \ge 2} \mathrm{LocLDer}_n(A)$. -/
def localLeibnizDerSet : Set (Module.End R A) :=
  {Δ | ∃ n : ℕ, 2 ≤ n ∧ Δ ∈ localLeibnizDerSubmodule R A n}
theorem localLeibnizDerSet_def :
    localLeibnizDerSet R A = {Δ | ∃ n : ℕ, 2 ≤ n ∧ Δ ∈ localLeibnizDerSubmodule R A n} := (rfl)
@[simp, grind =] theorem mem_localLeibnizDerSet_iff {Δ : Module.End R A} :
    Δ ∈ localLeibnizDerSet R A ↔ ∃ n : ℕ, 2 ≤ n ∧ Δ ∈ localLeibnizDerSubmodule R A n := (Iff.rfl)

/-- The set $\mathrm{LocLDer}_l(A) = \bigcup_{n \ge 2} \mathrm{LocLDer}_{l(n)}(A)$. -/
def localLeftLeibnizDerSet : Set (Module.End R A) :=
  {Δ | ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localLeftLeibnizDerSubmodule R A (by omega : 1 ≤ n)}
theorem localLeftLeibnizDerSet_def : localLeftLeibnizDerSet R A =
    {Δ | ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localLeftLeibnizDerSubmodule R A (by omega : 1 ≤ n)} := (rfl)
@[simp, grind =] theorem mem_localLeftLeibnizDerSet_iff {Δ : Module.End R A} :
    Δ ∈ localLeftLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localLeftLeibnizDerSubmodule R A (by omega : 1 ≤ n) := (Iff.rfl)

/-- The set $\mathrm{LocLDer}_r(A) = \bigcup_{n \ge 2} \mathrm{LocLDer}_{r(n)}(A)$. -/
def localRightLeibnizDerSet : Set (Module.End R A) :=
  {Δ | ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localRightLeibnizDerSubmodule R A (by omega : 1 ≤ n)}
theorem localRightLeibnizDerSet_def : localRightLeibnizDerSet R A =
    {Δ | ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localRightLeibnizDerSubmodule R A (by omega : 1 ≤ n)} := (rfl)
@[simp, grind =] theorem mem_localRightLeibnizDerSet_iff {Δ : Module.End R A} :
    Δ ∈ localRightLeibnizDerSet R A ↔
      ∃ (n : ℕ) (_ : 2 ≤ n), Δ ∈ localRightLeibnizDerSubmodule R A (by omega : 1 ≤ n) := (Iff.rfl)

end LeibnizSubmodules
end LeibnizDerivations
end Papers.arxiv_2609_09198
