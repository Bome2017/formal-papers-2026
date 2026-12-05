module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoichi Kamada, "Identities that represent
   powers of positive integers using multinomial coefficients", arXiv:2603.17332,
   https://arxiv.org/abs/2603.17332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.Enumerative.Multinomial.PermutationOrbit

import Mathlib.Data.Fintype.Fin

/-!
# Matrix Spaces, Symmetric-Group Invariance, and Row-Column Equivalence Relations

This module formalizes the matrix spaces, coordinate-permutation invariance of vector sets, and
row- and column-permutation equivalence relations introduced by Shoichi Kamada
(`arXiv:2603.17332`) for representing powers $s^m$ via equivalence-class cardinalities, inside
`namespace Papers.arxiv_2603_17332`.

Given a set $K$, dimensions $m, n \in \mathbb{N}$, and a subset $V \subseteq K^n$, the matrix
carrier $\mathcal{X} \subseteq \mathcal{M}_{m, n}(K)$ (`rowMatrixSet m V`) consists of all
$m \times n$ matrices whose rows belong to $V$. When $V$ is finite with $|V| = s$, the carrier has
cardinality $|\mathcal{X}| = s^m$, and partitioning $\mathcal{X}$ by any equivalence relation
$\sim$ yields the fiber-cardinality sum $s^m = \sum_{[A] \in \mathcal{X}/{\sim}} |[A]|$. In
particular, taking the diagonal image $V = \{(x, \ldots, x) : x \in S\} \subseteq K^n$ for a
finite subset $S \subseteq K$ of cardinality $s$ and $n > 0$ yields an $\mathcal{S}_n$-invariant
witness with $|V| = s$ and $|\mathcal{X}| = s^m$.

We construct the column multiset $\mathrm{col}(A)$ (`colMultiset`), the row-entry multiset
$\mathrm{row}_f(A)$ (`rowEntryMultiset`), the associated equivalence relations
$\overset{\mathrm{c}}{\sim}$ (`ColEquiv`), $\overset{\mathrm{r}}{\sim}$ (`RowEntryEquiv`), and
$\overset{\mathrm{r,c}}{\sim}$ (`RowColEquiv`), and their restrictions as `Setoid`s on
$\mathcal{X}$ together with `Setoid.r` and `HasEquiv.Equiv` APIs. When $K$ carries an inversion
operation, we further define the asymmetric-row count $t(A)$ (`asymmInvRowCount`) and the
group-symmetric relations $\overset{\mathrm{s}}{\sim}$ (`RowSymVecEquiv`),
$\overset{\mathrm{rs}}{\sim}$ (`RowSymEquiv`), and $\overset{\mathrm{rs,c}}{\sim}$
(`RowSymColEquiv`), together with the implication $\overset{\mathrm{c}}{\sim} \implies
\overset{\mathrm{r,c}}{\sim} \implies \overset{\mathrm{rs,c}}{\sim}$ (showing both combined
relations coincide with $\overset{\mathrm{c}}{\sim}$).

## Main declarations

- **Symmetric-group invariance**: `permOrbitSet`, `permOrbitSet_def`, `mem_permOrbitSet`,
  `IsSymmGroupInvariant`, `isSymmGroupInvariant_def`, `isSymmGroupInvariant_iff`,
  `isSymmGroupInvariant_empty`, `isSymmGroupInvariant_univ`, `IsSymmGroupInvariant.union`,
  `IsSymmGroupInvariant.inter`, `isSymmGroupInvariant_permOrbit`,
  `isSymmGroupInvariant_coe_ofFn_eq`, `isSymmGroupInvariant_const_image`.
- **Row-constrained matrix space and diagonal witness**: `rowMatrixSet`, `rowMatrixSet_def`,
  `mem_rowMatrixSet`, `finite_rowMatrixSet`, `submatrix_perm_left_mem_rowMatrixSet`,
  `submatrix_perm_right_mem_rowMatrixSet`, `ncard_rowMatrixSet`, `pow_eq_ncard_rowMatrixSet`,
  `finite_quotient_rowMatrixSet`, `pow_eq_finsum_quotient_ncard`, `ncard_const_image_of_pos`,
  `pow_eq_ncard_rowMatrixSet_const_image`, `pow_eq_finsum_quotient_ncard_const_image`.
- **Row and column multiset equivalence relations**: `colMultiset`, `colMultiset_def`,
  `card_colMultiset`, `colMultiset_submatrix_perm_right`, `ColEquiv`, `colEquiv_def`,
  `colEquiv_iff`, `colEquiv_iff_exists_perm`, `equivalence_colEquiv`, `colSetoid`,
  `colSetoid_rel_iff`, `colSetoid_r`, `equiv_colSetoid_iff`, `mem_rowMatrixSet_of_colEquiv`,
  `rowEntryMultiset`, `rowEntryMultiset_def`, `card_rowEntryMultiset`,
  `rowEntryMultiset_submatrix_perm_left`, `RowEntryEquiv`, `rowEntryEquiv_def`,
  `rowEntryEquiv_iff`, `rowEntryEquiv_iff_exists_perm`, `equivalence_rowEntryEquiv`,
  `rowEntrySetoid`, `rowEntrySetoid_rel_iff`, `rowEntrySetoid_r`, `equiv_rowEntrySetoid_iff`,
  `RowColEquiv`, `rowColEquiv_def`, `rowColEquiv_iff`, `equivalence_rowColEquiv`, `rowColSetoid`,
  `rowColSetoid_rel_iff`, `rowColSetoid_r`, `equiv_rowColSetoid_iff`, `ofFn_row_eq_of_colEquiv`,
  `rowEntryEquiv_of_colEquiv`, `rowColEquiv_of_colEquiv`, `rowColSetoid_of_colSetoid`,
  `rowColEquiv_iff_colEquiv`.
- **Inversion-symmetric row equivalence relations**: `asymmInvRowCount`, `asymmInvRowCount_def`,
  `asymmInvRowCount_le`, `asymmInvRowCount_eq_zero_iff`, `asymmInvRowCount_eq_of_colEquiv`,
  `RowSymVecEquiv`, `rowSymVecEquiv_def`, `rowSymVecEquiv_iff`, `RowSymEquiv`,
  `rowSymEquiv_def`, `RowSymColEquiv`, `rowSymColEquiv_def`, `rowSymColEquiv_iff`,
  `rowSymEquiv_of_rowEntryEquiv`, `rowSymColEquiv_of_rowColEquiv`,
  `rowSymColEquiv_iff_colEquiv`, `equivalence_rowSymVecEquiv`, `equivalence_rowSymEquiv`,
  `equivalence_rowSymColEquiv`, `rowSymSetoid`, `rowSymSetoid_rel_iff`, `rowSymSetoid_r`,
  `equiv_rowSymSetoid_iff`, `rowSymColSetoid`, `rowSymColSetoid_rel_iff`, `rowSymColSetoid_r`,
  `equiv_rowSymColSetoid_iff`, `rowSymColSetoid_of_rowColSetoid`.

## Source correspondence

- Section 1.2, `\label{eq:trivial_identity}`: `ncard_rowMatrixSet`, `pow_eq_ncard_rowMatrixSet`.
- Section 1.2, `\label{eq:basic_identity}`: `pow_eq_finsum_quotient_ncard`.
- Section 1.2, diagonal witness $V = \{(i, \ldots, i) : i \in S\}$ and $\mathcal{S}_n$-invariance:
  `permOrbitSet`, `IsSymmGroupInvariant`, `isSymmGroupInvariant_const_image`,
  `ncard_const_image_of_pos`, `pow_eq_ncard_rowMatrixSet_const_image`,
  `pow_eq_finsum_quotient_ncard_const_image`.
- Section 2, $\mathrm{col}(A)$, $\overset{\mathrm{c}}{\sim}$, $\mathrm{row}_f(A)$, and
  $\overset{\mathrm{r}}{\sim}$: `colMultiset`, `ColEquiv`, `colSetoid`, `rowEntryMultiset`,
  `RowEntryEquiv`, `rowEntrySetoid`.
- Section 3, $\overset{\mathrm{r,c}}{\sim}$, and
  `\label{lem:implication_between_equivalence_relations}`: `RowColEquiv`, `rowColSetoid`,
  `ofFn_row_eq_of_colEquiv`, `rowEntryEquiv_of_colEquiv`, `rowColEquiv_of_colEquiv`,
  `rowColSetoid_of_colSetoid`, `rowColEquiv_iff_colEquiv`.
- Section 4, $t(A)$, $\overset{\mathrm{s}}{\sim}$, $\overset{\mathrm{rs}}{\sim}$,
  $\overset{\mathrm{rs,c}}{\sim}$, and
  `\label{lem:implication_between_equivalence_relations_r_c_to_rs_c}`: `asymmInvRowCount`,
  `RowSymVecEquiv`, `RowSymEquiv`, `rowSymSetoid`, `RowSymColEquiv`, `rowSymColSetoid`,
  `rowSymEquiv_of_rowEntryEquiv`, `rowSymColEquiv_of_rowColEquiv`,
  `rowSymColSetoid_of_rowColSetoid`, `rowSymColEquiv_iff_colEquiv`.

## Formalization Notes

None.
-/

public section

namespace Multiset
export PaperLib.Multiset (multiplicityMultiset)
end Multiset

namespace Papers.arxiv_2603_17332

open PaperLib
open scoped Matrix

section SymmGroupInvariant

variable {n : ℕ} {K : Type*}

/-- Coordinate-permutation orbit $\mathcal{S}_n V = \{r \circ \sigma : r \in V, \sigma \in
\mathcal{S}_n\}$ of a subset $V \subseteq K^n$. -/
def permOrbitSet (V : Set (Fin n → K)) : Set (Fin n → K) :=
  { u | ∃ r ∈ V, ∃ σ : Equiv.Perm (Fin n), u = r ∘ σ }

theorem permOrbitSet_def (V : Set (Fin n → K)) :
    permOrbitSet V = { u | ∃ r ∈ V, ∃ σ : Equiv.Perm (Fin n), u = r ∘ σ } := by
  unfold permOrbitSet; rfl

@[simp, grind =]
theorem mem_permOrbitSet {V : Set (Fin n → K)} {u : Fin n → K} :
    u ∈ permOrbitSet V ↔ ∃ r ∈ V, ∃ σ : Equiv.Perm (Fin n), u = r ∘ σ := by
  rw [permOrbitSet_def]; rfl

/-- A subset $V \subseteq K^n$ is $\mathcal{S}_n$-invariant if $\mathcal{S}_n V = V$, i.e. $V$ is
closed under coordinate permutations. -/
def IsSymmGroupInvariant (V : Set (Fin n → K)) : Prop := permOrbitSet V = V

theorem isSymmGroupInvariant_def (V : Set (Fin n → K)) :
    IsSymmGroupInvariant V = (permOrbitSet V = V) := by
  unfold IsSymmGroupInvariant; rfl

@[simp, grind =]
theorem isSymmGroupInvariant_iff {V : Set (Fin n → K)} :
    IsSymmGroupInvariant V ↔ ∀ r ∈ V, ∀ σ : Equiv.Perm (Fin n), r ∘ σ ∈ V := by
  rw [isSymmGroupInvariant_def, Set.ext_iff]
  refine ⟨fun h r hr σ ↦ (h (r ∘ σ)).mp (mem_permOrbitSet.mpr ⟨r, hr, σ, rfl⟩),
    fun h u ↦ ⟨fun hu ↦ let ⟨r, hr, σ, hru⟩ := mem_permOrbitSet.mp hu; hru ▸ h r hr σ,
      fun hu ↦ mem_permOrbitSet.mpr ⟨u, hu, 1, rfl⟩⟩⟩

/-- The empty subset of $K^n$ is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_empty (n : ℕ) (K : Type*) :
    IsSymmGroupInvariant (∅ : Set (Fin n → K)) := by simp [isSymmGroupInvariant_iff]

/-- The full space $K^n$ is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_univ (n : ℕ) (K : Type*) :
    IsSymmGroupInvariant (Set.univ : Set (Fin n → K)) := by simp [isSymmGroupInvariant_iff]

/-- The union of two $\mathcal{S}_n$-invariant subsets of $K^n$ is $\mathcal{S}_n$-invariant. -/
theorem IsSymmGroupInvariant.union {V₁ V₂ : Set (Fin n → K)}
    (h₁ : IsSymmGroupInvariant V₁) (h₂ : IsSymmGroupInvariant V₂) :
    IsSymmGroupInvariant (V₁ ∪ V₂) := by
  rw [isSymmGroupInvariant_iff] at h₁ h₂ ⊢
  exact fun r hr σ ↦ hr.elim (fun h ↦ Or.inl (h₁ r h σ)) (fun h ↦ Or.inr (h₂ r h σ))

/-- The intersection of two $\mathcal{S}_n$-invariant subsets of $K^n$ is
$\mathcal{S}_n$-invariant. -/
theorem IsSymmGroupInvariant.inter {V₁ V₂ : Set (Fin n → K)}
    (h₁ : IsSymmGroupInvariant V₁) (h₂ : IsSymmGroupInvariant V₂) :
    IsSymmGroupInvariant (V₁ ∩ V₂) := by
  rw [isSymmGroupInvariant_iff] at h₁ h₂ ⊢
  exact fun r hr σ ↦ ⟨h₁ r hr.1 σ, h₂ r hr.2 σ⟩

/-- The coordinate-permutation orbit of a single vector $r \in K^n$ is
$\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_permOrbit (r : Fin n → K) :
    IsSymmGroupInvariant { u : Fin n → K | ∃ σ : Equiv.Perm (Fin n), u = r ∘ σ } := by
  rw [isSymmGroupInvariant_iff]
  rintro _ ⟨τ, rfl⟩ σ
  exact ⟨τ * σ, rfl⟩

/-- The fiber of tuples in $K^n$ realizing a prescribed multiset $s$ of entries is
$\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_coe_ofFn_eq (s : Multiset K) :
    IsSymmGroupInvariant { u : Fin n → K | (List.ofFn u : Multiset K) = s } := by
  rw [isSymmGroupInvariant_iff]
  rintro r (rfl : (List.ofFn r : Multiset K) = _) σ
  exact Multiset.coe_ofFn_comp_perm r σ

/-- The diagonal image $\{(x, \ldots, x) : x \in S\} \subseteq K^n$ of any subset $S \subseteq K$
is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_const_image (S : Set K) :
    IsSymmGroupInvariant ((Function.const (Fin n)) '' S) := by
  rw [isSymmGroupInvariant_iff]
  rintro _ ⟨x, hx, rfl⟩ _
  exact ⟨x, hx, rfl⟩

end SymmGroupInvariant

section RowMatrixSet

variable {m n : ℕ} {K : Type*}

/-- The carrier set $\mathcal{X} \subseteq \mathcal{M}_{m, n}(K)$ of $m \times n$ matrices whose
rows all belong to $V \subseteq K^n$. -/
def rowMatrixSet (m : ℕ) (V : Set (Fin n → K)) : Set (Matrix (Fin m) (Fin n) K) :=
  { A | ∀ i : Fin m, A i ∈ V }

theorem rowMatrixSet_def (m : ℕ) (V : Set (Fin n → K)) :
    rowMatrixSet m V = { A | ∀ i : Fin m, A i ∈ V } := by
  unfold rowMatrixSet; rfl

@[simp, grind =]
theorem mem_rowMatrixSet {V : Set (Fin n → K)} {A : Matrix (Fin m) (Fin n) K} :
    A ∈ rowMatrixSet m V ↔ ∀ i : Fin m, A i ∈ V := by
  rw [rowMatrixSet_def]; rfl

private lemma rowMatrixSet_eq_image_univ_pi (m : ℕ) (V : Set (Fin n → K)) :
    rowMatrixSet m V = Matrix.of '' Set.pi Set.univ (fun _ : Fin m ↦ V) := by
  ext A
  simp only [mem_rowMatrixSet, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun h ↦ ⟨Matrix.of.symm A, h, Matrix.of.apply_symm_apply A⟩,
    by rintro ⟨B, hB, rfl⟩; exact hB⟩

/-- If $V \subseteq K^n$ is finite, then the matrix space
$\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ is finite. -/
theorem finite_rowMatrixSet {V : Set (Fin n → K)} (hV : V.Finite) : (rowMatrixSet m V).Finite :=
  rowMatrixSet_eq_image_univ_pi m V ▸ (Set.Finite.pi fun _ ↦ hV).image Matrix.of

/-- Permuting the rows of a matrix in `rowMatrixSet m V` preserves membership in
`rowMatrixSet m V`. -/
theorem submatrix_perm_left_mem_rowMatrixSet {V : Set (Fin n → K)} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ rowMatrixSet m V) (σ : Equiv.Perm (Fin m)) : A.submatrix σ id ∈ rowMatrixSet m V :=
  mem_rowMatrixSet.mpr fun i ↦ mem_rowMatrixSet.mp hA (σ i)

/-- If $V \subseteq K^n$ is $\mathcal{S}_n$-invariant, permuting the columns of a matrix in
`rowMatrixSet m V` preserves membership in `rowMatrixSet m V`. -/
theorem submatrix_perm_right_mem_rowMatrixSet {V : Set (Fin n → K)}
    (hV : IsSymmGroupInvariant V) {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ rowMatrixSet m V) (τ : Equiv.Perm (Fin n)) : A.submatrix id τ ∈ rowMatrixSet m V :=
  mem_rowMatrixSet.mpr fun i ↦ isSymmGroupInvariant_iff.mp hV (A i) (mem_rowMatrixSet.mp hA i) τ

/-- For a finite subset $V \subseteq K^n$, the cardinality of the matrix space
`rowMatrixSet m V` is $|V|^m$. -/
theorem ncard_rowMatrixSet (m : ℕ) {V : Set (Fin n → K)} (hV : V.Finite) :
    (rowMatrixSet m V).ncard = V.ncard ^ m := by
  have hfin : (Set.pi Set.univ fun _ : Fin m ↦ V).Finite := Set.Finite.pi fun _ ↦ hV
  rw [rowMatrixSet_eq_image_univ_pi, Set.ncard_image_of_injective _ Matrix.of.injective]
  exact ENat.natCast_inj.mp (by
    rw [hfin.cast_ncard_eq, Set.encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← hV.cast_ncard_eq, Nat.cast_pow])

/-- If $V \subseteq K^n$ is finite with $|V| = s$, then $s^m = |\mathrm{rowMatrixSet}\,m\,V|$. -/
theorem pow_eq_ncard_rowMatrixSet {s : ℕ} {V : Set (Fin n → K)} (hV : V.Finite)
    (hs : V.ncard = s) : s ^ m = (rowMatrixSet m V).ncard := by
  rw [ncard_rowMatrixSet m hV, hs]

/-- If $V \subseteq K^n$ is finite, the quotient of `rowMatrixSet m V` by any `Setoid` is a
finite type. -/
theorem finite_quotient_rowMatrixSet {V : Set (Fin n → K)} (hV : V.Finite)
    (r : Setoid ↥(rowMatrixSet m V)) : Finite (Quotient r) := by
  have : Finite ↥(rowMatrixSet m V) := (finite_rowMatrixSet hV).to_subtype
  exact Quotient.finite r

/-- Partitioning the finite matrix space $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ of row
cardinality $|V| = s$ by any equivalence relation $r$ expresses $s^m$ as the sum of the
equivalence-class cardinalities. -/
theorem pow_eq_finsum_quotient_ncard {s : ℕ} {V : Set (Fin n → K)} (hV : V.Finite)
    (hs : V.ncard = s) (r : Setoid ↥(rowMatrixSet m V)) :
    s ^ m = ∑ᶠ q : Quotient r, { x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard := by
  classical
  have : Finite ↥(rowMatrixSet m V) := (finite_rowMatrixSet hV).to_subtype
  have : Finite (Quotient r) := finite_quotient_rowMatrixSet hV r
  cases nonempty_fintype ↥(rowMatrixSet m V)
  cases nonempty_fintype (Quotient r)
  rw [pow_eq_ncard_rowMatrixSet hV hs, ← Set.ncard_coe (rowMatrixSet m V), Set.ncard_univ,
    Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  have hcard : Fintype.card ↥(rowMatrixSet m V) =
      ∑ q : Quotient r,
        (Finset.univ.filter fun x : ↥(rowMatrixSet m V) ↦ (⟦x⟧ : Quotient r) = q).card := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun x : ↥(rowMatrixSet m V) ↦ (⟦x⟧ : Quotient r))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  rw [hcard]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1; ext x; simp

/-- For $n > 0$, the diagonal image $\{(x, \ldots, x) : x \in S\} \subseteq K^n$ of a finite
subset $S \subseteq K$ has the same cardinality as $S$. -/
theorem ncard_const_image_of_pos {n : ℕ} {K : Type*} (hn : 0 < n) (S : Set K) :
    ((Function.const (Fin n)) '' S).ncard = S.ncard := by
  have hinj : Function.Injective (Function.const (Fin n) : K → Fin n → K) := fun _ _ h ↦
    congr_fun h ⟨0, hn⟩
  exact Set.ncard_image_of_injective S hinj

/-- For $n > 0$ and a finite subset $S \subseteq K$ with $|S| = s$, the diagonal witness
$V = \{(x, \ldots, x) : x \in S\} \subseteq K^n$ yields $s^m = |\mathrm{rowMatrixSet}\,m\,V|$. -/
theorem pow_eq_ncard_rowMatrixSet_const_image {m n s : ℕ} {K : Type*} (hn : 0 < n) {S : Set K}
    (hS : S.Finite) (hs : S.ncard = s) :
    s ^ m = (rowMatrixSet m ((Function.const (Fin n)) '' S)).ncard :=
  pow_eq_ncard_rowMatrixSet (hS.image _) ((ncard_const_image_of_pos hn S).trans hs)

/-- Partitioning the diagonal-witness matrix space
$\mathcal{X} = \mathrm{rowMatrixSet}\,m\,(\{(x, \ldots, x) : x \in S\})$ for a finite subset
$S \subseteq K$ with $|S| = s$ ($n > 0$) by any equivalence relation $r$ expresses $s^m$ as the
sum of equivalence-class cardinalities. -/
theorem pow_eq_finsum_quotient_ncard_const_image {m n s : ℕ} {K : Type*} (hn : 0 < n)
    {S : Set K} (hS : S.Finite) (hs : S.ncard = s)
    (r : Setoid ↥(rowMatrixSet m ((Function.const (Fin n)) '' S))) :
    s ^ m =
      ∑ᶠ q : Quotient r,
        { x : ↥(rowMatrixSet m ((Function.const (Fin n)) '' S)) | ⟦x⟧ = q }.ncard :=
  pow_eq_finsum_quotient_ncard (hS.image _) ((ncard_const_image_of_pos hn S).trans hs) r

end RowMatrixSet

section ColRowEquiv

variable {m n : ℕ} {K : Type*}

/-- The multiset $\mathrm{col}(A)$ of the $n$ columns of an $m \times n$ matrix $A$. -/
def colMultiset (A : Matrix (Fin m) (Fin n) K) : Multiset (Fin m → K) :=
  (List.ofFn Aᵀ : Multiset (Fin m → K))

theorem colMultiset_def (A : Matrix (Fin m) (Fin n) K) :
    colMultiset A = (List.ofFn Aᵀ : Multiset (Fin m → K)) := by
  unfold colMultiset; rfl

@[simp, grind =]
theorem card_colMultiset (A : Matrix (Fin m) (Fin n) K) : (colMultiset A).card = n := by
  rw [colMultiset_def]
  exact List.length_ofFn (f := A.col)

@[simp]
theorem colMultiset_submatrix_perm_right (A : Matrix (Fin m) (Fin n) K) (τ : Equiv.Perm (Fin n)) :
    colMultiset (A.submatrix id τ) = colMultiset A := by
  rw [colMultiset_def, colMultiset_def]
  exact Multiset.coe_ofFn_comp_perm A.col τ

/-- Column-multiset equivalence $A \overset{\mathrm{c}}{\sim} B$, holding when $\mathrm{col}(A) =
\mathrm{col}(B)$. -/
def ColEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop := colMultiset A = colMultiset B

theorem colEquiv_def (A B : Matrix (Fin m) (Fin n) K) :
    ColEquiv A B = (colMultiset A = colMultiset B) := by
  unfold ColEquiv; rfl

@[simp, grind =]
theorem colEquiv_iff {A B : Matrix (Fin m) (Fin n) K} :
    ColEquiv A B ↔ colMultiset A = colMultiset B := by
  rw [colEquiv_def]

/-- Two matrices $A, B \in \mathcal{M}_{m, n}(K)$ satisfy $A \overset{\mathrm{c}}{\sim} B$ if and
only if $A$ is obtained from $B$ by permuting columns. -/
theorem colEquiv_iff_exists_perm {A B : Matrix (Fin m) (Fin n) K} :
    ColEquiv A B ↔ ∃ τ : Equiv.Perm (Fin n), A = B.submatrix id τ := by
  rw [colEquiv_iff, colMultiset_def, colMultiset_def]
  refine (Multiset.coe_ofFn_eq_iff_exists_perm (u := A.col) (v := B.col)).trans
    (exists_congr fun τ ↦ ?_)
  simp only [funext_iff, Function.comp_apply, Matrix.col_apply, ← Matrix.ext_iff,
    Matrix.submatrix_apply, id_eq]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

/-- Column-multiset equivalence `ColEquiv` is an equivalence relation on $m \times n$ matrices. -/
theorem equivalence_colEquiv (m n : ℕ) (K : Type*) : Equivalence (@ColEquiv m n K) :=
  ⟨fun _ ↦ colEquiv_iff.mpr rfl,
    fun h ↦ colEquiv_iff.mpr (colEquiv_iff.mp h).symm,
    fun h₁ h₂ ↦ colEquiv_iff.mpr ((colEquiv_iff.mp h₁).trans (colEquiv_iff.mp h₂))⟩

/-- The `Setoid` on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ induced by column equivalence
`ColEquiv`. -/
def colSetoid (m : ℕ) (V : Set (Fin n → K)) : Setoid ↥(rowMatrixSet m V) where
  r x y := ColEquiv x.1 y.1
  iseqv := (equivalence_colEquiv m n K).comap Subtype.val

@[simp]
theorem colSetoid_rel_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    colSetoid m V x y ↔ ColEquiv x.1 y.1 := by
  unfold colSetoid; rfl

/-- The `Setoid.r` relation of `colSetoid m V` coincides with `ColEquiv` on the underlying
matrices. -/
theorem colSetoid_r {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    (colSetoid m V).r x y ↔ ColEquiv x.1 y.1 := by
  unfold colSetoid; rfl

/-- Equivalence under `colSetoid m V` coincides with `ColEquiv` on the underlying matrices. -/
theorem equiv_colSetoid_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    @HasEquiv.Equiv ↥(rowMatrixSet m V) (@instHasEquivOfSetoid _ (colSetoid m V)) x y ↔
      ColEquiv x.1 y.1 := by
  unfold colSetoid; rfl

/-- If $V \subseteq K^n$ is $\mathcal{S}_n$-invariant, `rowMatrixSet m V` is closed under
column equivalence `ColEquiv`. -/
theorem mem_rowMatrixSet_of_colEquiv {V : Set (Fin n → K)} (hV : IsSymmGroupInvariant V)
    {A B : Matrix (Fin m) (Fin n) K} (hA : A ∈ rowMatrixSet m V) (hAB : ColEquiv B A) :
    B ∈ rowMatrixSet m V := by
  obtain ⟨τ, rfl⟩ := colEquiv_iff_exists_perm.mp hAB
  exact submatrix_perm_right_mem_rowMatrixSet hV hA τ

/-- The multiset $\mathrm{row}_f(A) = \{f(\mathbf{r}_1), \ldots, f(\mathbf{r}_m)\}$ of row entry
multisets of an $m \times n$ matrix $A$. -/
def rowEntryMultiset (A : Matrix (Fin m) (Fin n) K) : Multiset (Multiset K) :=
  (List.ofFn (fun i ↦ (List.ofFn (A i) : Multiset K)) : Multiset (Multiset K))

theorem rowEntryMultiset_def (A : Matrix (Fin m) (Fin n) K) :
    rowEntryMultiset A =
      (List.ofFn (fun i ↦ (List.ofFn (A i) : Multiset K)) : Multiset (Multiset K)) := by
  unfold rowEntryMultiset; rfl

@[simp, grind =]
theorem card_rowEntryMultiset (A : Matrix (Fin m) (Fin n) K) : (rowEntryMultiset A).card = m := by
  simp [rowEntryMultiset_def]

@[simp]
theorem rowEntryMultiset_submatrix_perm_left (A : Matrix (Fin m) (Fin n) K)
    (σ : Equiv.Perm (Fin m)) :
    rowEntryMultiset (A.submatrix σ id) = rowEntryMultiset A := by
  rw [rowEntryMultiset_def, rowEntryMultiset_def]
  exact Multiset.coe_ofFn_comp_perm (fun i ↦ (List.ofFn (A i) : Multiset K)) σ

/-- Row-entry-multiset equivalence $A \overset{\mathrm{r}}{\sim} B$, holding when
$\mathrm{row}_f(A) = \mathrm{row}_f(B)$. -/
def RowEntryEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop := rowEntryMultiset A = rowEntryMultiset B

theorem rowEntryEquiv_def (A B : Matrix (Fin m) (Fin n) K) :
    RowEntryEquiv A B = (rowEntryMultiset A = rowEntryMultiset B) := by
  unfold RowEntryEquiv; rfl

@[simp, grind =]
theorem rowEntryEquiv_iff {A B : Matrix (Fin m) (Fin n) K} :
    RowEntryEquiv A B ↔ rowEntryMultiset A = rowEntryMultiset B := by
  rw [rowEntryEquiv_def]

/-- Two matrices $A, B \in \mathcal{M}_{m, n}(K)$ satisfy $A \overset{\mathrm{r}}{\sim} B$ if and
only if there exists a row permutation $\sigma \in \mathcal{S}_m$ matching the entry multisets of
all rows. -/
theorem rowEntryEquiv_iff_exists_perm {A B : Matrix (Fin m) (Fin n) K} :
    RowEntryEquiv A B ↔
      ∃ σ : Equiv.Perm (Fin m),
        ∀ i : Fin m, (List.ofFn (A i) : Multiset K) = (List.ofFn (B (σ i)) : Multiset K) := by
  rw [rowEntryEquiv_iff, rowEntryMultiset_def, rowEntryMultiset_def,
    Multiset.coe_ofFn_eq_iff_exists_perm]
  simp only [funext_iff, Function.comp_apply]

/-- Row-entry-multiset equivalence `RowEntryEquiv` is an equivalence relation on $m \times n$
matrices. -/
theorem equivalence_rowEntryEquiv (m n : ℕ) (K : Type*) : Equivalence (@RowEntryEquiv m n K) :=
  ⟨fun _ ↦ rowEntryEquiv_iff.mpr rfl,
    fun h ↦ rowEntryEquiv_iff.mpr (rowEntryEquiv_iff.mp h).symm,
    fun h₁ h₂ ↦ rowEntryEquiv_iff.mpr ((rowEntryEquiv_iff.mp h₁).trans (rowEntryEquiv_iff.mp h₂))⟩

/-- The `Setoid` on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ induced by row-entry-multiset
equivalence `RowEntryEquiv`. -/
def rowEntrySetoid (m : ℕ) (V : Set (Fin n → K)) : Setoid ↥(rowMatrixSet m V) where
  r x y := RowEntryEquiv x.1 y.1
  iseqv := (equivalence_rowEntryEquiv m n K).comap Subtype.val

@[simp]
theorem rowEntrySetoid_rel_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    rowEntrySetoid m V x y ↔ RowEntryEquiv x.1 y.1 := by
  unfold rowEntrySetoid; rfl

/-- The `Setoid.r` relation of `rowEntrySetoid m V` coincides with `RowEntryEquiv` on the
underlying matrices. -/
theorem rowEntrySetoid_r {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    (rowEntrySetoid m V).r x y ↔ RowEntryEquiv x.1 y.1 := by
  unfold rowEntrySetoid; rfl

/-- Equivalence under `rowEntrySetoid m V` coincides with `RowEntryEquiv` on the underlying
matrices. -/
theorem equiv_rowEntrySetoid_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    @HasEquiv.Equiv ↥(rowMatrixSet m V) (@instHasEquivOfSetoid _ (rowEntrySetoid m V)) x y ↔
      RowEntryEquiv x.1 y.1 := by
  unfold rowEntrySetoid; rfl

/-- Combined row-and-column equivalence $A \overset{\mathrm{r,c}}{\sim} B$, holding when
$A \overset{\mathrm{r}}{\sim} B$ and $A \overset{\mathrm{c}}{\sim} B$. -/
def RowColEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop := RowEntryEquiv A B ∧ ColEquiv A B

theorem rowColEquiv_def (A B : Matrix (Fin m) (Fin n) K) :
    RowColEquiv A B = (RowEntryEquiv A B ∧ ColEquiv A B) := by
  unfold RowColEquiv; rfl

@[simp, grind =]
theorem rowColEquiv_iff {A B : Matrix (Fin m) (Fin n) K} :
    RowColEquiv A B ↔ RowEntryEquiv A B ∧ ColEquiv A B := by
  rw [rowColEquiv_def]

/-- Combined row-and-column equivalence `RowColEquiv` is an equivalence relation on $m \times n$
matrices. -/
theorem equivalence_rowColEquiv (m n : ℕ) (K : Type*) : Equivalence (@RowColEquiv m n K) :=
  ⟨fun _ ↦ rowColEquiv_iff.mpr ⟨rowEntryEquiv_iff.mpr rfl, colEquiv_iff.mpr rfl⟩,
    fun h ↦ rowColEquiv_iff.mpr
      ⟨rowEntryEquiv_iff.mpr (rowEntryEquiv_iff.mp (rowColEquiv_iff.mp h).1).symm,
        colEquiv_iff.mpr (colEquiv_iff.mp (rowColEquiv_iff.mp h).2).symm⟩,
    fun h₁ h₂ ↦ rowColEquiv_iff.mpr
      ⟨rowEntryEquiv_iff.mpr
          ((rowEntryEquiv_iff.mp (rowColEquiv_iff.mp h₁).1).trans
            (rowEntryEquiv_iff.mp (rowColEquiv_iff.mp h₂).1)),
        colEquiv_iff.mpr
          ((colEquiv_iff.mp (rowColEquiv_iff.mp h₁).2).trans
            (colEquiv_iff.mp (rowColEquiv_iff.mp h₂).2))⟩⟩

/-- The `Setoid` on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ induced by combined row-and-column
equivalence `RowColEquiv`. -/
def rowColSetoid (m : ℕ) (V : Set (Fin n → K)) : Setoid ↥(rowMatrixSet m V) where
  r x y := RowColEquiv x.1 y.1
  iseqv := (equivalence_rowColEquiv m n K).comap Subtype.val

@[simp]
theorem rowColSetoid_rel_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    rowColSetoid m V x y ↔ RowColEquiv x.1 y.1 := by
  unfold rowColSetoid; rfl

/-- The `Setoid.r` relation of `rowColSetoid m V` coincides with `RowColEquiv` on the underlying
matrices. -/
theorem rowColSetoid_r {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    (rowColSetoid m V).r x y ↔ RowColEquiv x.1 y.1 := by
  unfold rowColSetoid; rfl

/-- Equivalence under `rowColSetoid m V` coincides with `RowColEquiv` on the underlying
matrices. -/
theorem equiv_rowColSetoid_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    @HasEquiv.Equiv ↥(rowMatrixSet m V) (@instHasEquivOfSetoid _ (rowColSetoid m V)) x y ↔
      RowColEquiv x.1 y.1 := by
  unfold rowColSetoid; rfl

/-- Column equivalence $A \overset{\mathrm{c}}{\sim} B$ preserves the entry multiset $f(A_i)$ of
each individual row $i$. -/
theorem ofFn_row_eq_of_colEquiv {A B : Matrix (Fin m) (Fin n) K} (h : ColEquiv A B) (i : Fin m) :
    (List.ofFn (A i) : Multiset K) = (List.ofFn (B i) : Multiset K) := by
  obtain ⟨τ, rfl⟩ := colEquiv_iff_exists_perm.mp h
  exact Multiset.coe_ofFn_comp_perm (B i) τ

/-- Column equivalence $A \overset{\mathrm{c}}{\sim} B$ implies row-entry-multiset equivalence
$A \overset{\mathrm{r}}{\sim} B$. -/
theorem rowEntryEquiv_of_colEquiv {A B : Matrix (Fin m) (Fin n) K} (h : ColEquiv A B) :
    RowEntryEquiv A B := by
  rw [rowEntryEquiv_iff, rowEntryMultiset_def, rowEntryMultiset_def]
  exact congrArg Multiset.ofList (congrArg List.ofFn (funext (ofFn_row_eq_of_colEquiv h)))

/-- Column equivalence $A \overset{\mathrm{c}}{\sim} B$ implies combined row-and-column
equivalence $A \overset{\mathrm{r,c}}{\sim} B$. -/
theorem rowColEquiv_of_colEquiv {A B : Matrix (Fin m) (Fin n) K} (h : ColEquiv A B) :
    RowColEquiv A B :=
  rowColEquiv_iff.mpr ⟨rowEntryEquiv_of_colEquiv h, h⟩

/-- On the matrix space $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$, column equivalence implies
combined row-and-column equivalence. -/
theorem rowColSetoid_of_colSetoid {V : Set (Fin n → K)} {a b : ↥(rowMatrixSet m V)}
    (h : colSetoid m V a b) : rowColSetoid m V a b :=
  rowColSetoid_rel_iff.mpr (rowColEquiv_of_colEquiv (colSetoid_rel_iff.mp h))

/-- Combined row-and-column equivalence $A \overset{\mathrm{r,c}}{\sim} B$ is equivalent to
column equivalence $A \overset{\mathrm{c}}{\sim} B$. -/
theorem rowColEquiv_iff_colEquiv {A B : Matrix (Fin m) (Fin n) K} :
    RowColEquiv A B ↔ ColEquiv A B :=
  ⟨fun h ↦ (rowColEquiv_iff.mp h).2, rowColEquiv_of_colEquiv⟩

end ColRowEquiv

section GroupSymmEquiv

section Inv

variable {m n : ℕ} {K : Type*} [Inv K]

/-- Number $t(A)$ of row indices $i \in \{1, \ldots, m\}$ for which the entry multiset $f(A_i)$
differs from the entry multiset $f(A_i^{-1})$ of the pointwise inverse row. -/
noncomputable def asymmInvRowCount (A : Matrix (Fin m) (Fin n) K) : ℕ :=
  { i : Fin m | (List.ofFn (A i) : Multiset K) ≠ (List.ofFn ((A i)⁻¹) : Multiset K) }.ncard

theorem asymmInvRowCount_def (A : Matrix (Fin m) (Fin n) K) :
    asymmInvRowCount A =
      { i : Fin m | (List.ofFn (A i) : Multiset K) ≠ (List.ofFn ((A i)⁻¹) : Multiset K) }.ncard :=
  by unfold asymmInvRowCount; rfl

/-- The asymmetric-row count $t(A)$ of an $m \times n$ matrix is at most $m$. -/
theorem asymmInvRowCount_le (A : Matrix (Fin m) (Fin n) K) : asymmInvRowCount A ≤ m := by
  simpa only [asymmInvRowCount_def, Nat.card_eq_fintype_card, Fintype.card_fin] using
    Set.ncard_le_card
      { i : Fin m | (List.ofFn (A i) : Multiset K) ≠ (List.ofFn ((A i)⁻¹) : Multiset K) }

@[simp, grind =]
theorem asymmInvRowCount_eq_zero_iff {A : Matrix (Fin m) (Fin n) K} :
    asymmInvRowCount A = 0 ↔
      ∀ i : Fin m, (List.ofFn (A i) : Multiset K) = (List.ofFn ((A i)⁻¹) : Multiset K) := by
  rw [asymmInvRowCount_def, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_not]

/-- Column-equivalent matrices have the same asymmetric-row count $t(A) = t(B)$. -/
theorem asymmInvRowCount_eq_of_colEquiv {A B : Matrix (Fin m) (Fin n) K} (h : ColEquiv A B) :
    asymmInvRowCount A = asymmInvRowCount B := by
  obtain ⟨τ, rfl⟩ := colEquiv_iff_exists_perm.mp h
  rw [asymmInvRowCount_def, asymmInvRowCount_def]
  congr 1; ext i
  have h1 : (List.ofFn (B.submatrix id τ i) : Multiset K) = (List.ofFn (B i) : Multiset K) :=
    Multiset.coe_ofFn_comp_perm (B i) τ
  have h2 : (List.ofFn ((B.submatrix id τ i)⁻¹) : Multiset K) =
      (List.ofFn ((B i)⁻¹) : Multiset K) :=
    Multiset.coe_ofFn_comp_perm ((B i)⁻¹) τ
  simp only [Set.mem_ofPred_eq, h1, h2]

/-- Inversion-symmetric vector relation $\mathbf{r}_1 \overset{\mathrm{s}}{\sim} \mathbf{r}_2$,
holding when $f(\mathbf{r}_1) = f(\mathbf{r}_2)$ or $f(\mathbf{r}_1) = f(\mathbf{r}_2^{-1})$. -/
def RowSymVecEquiv (r₁ r₂ : Fin n → K) : Prop :=
  (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) ∨
    (List.ofFn r₁ : Multiset K) = (List.ofFn (r₂⁻¹) : Multiset K)

theorem rowSymVecEquiv_def (r₁ r₂ : Fin n → K) :
    RowSymVecEquiv r₁ r₂ =
      ((List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) ∨
        (List.ofFn r₁ : Multiset K) = (List.ofFn (r₂⁻¹) : Multiset K)) := by
  unfold RowSymVecEquiv; rfl

@[simp, grind =]
theorem rowSymVecEquiv_iff {r₁ r₂ : Fin n → K} :
    RowSymVecEquiv r₁ r₂ ↔
      (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) ∨
        (List.ofFn r₁ : Multiset K) = (List.ofFn (r₂⁻¹) : Multiset K) := by
  rw [rowSymVecEquiv_def]

/-- Inversion-symmetric row equivalence $A \overset{\mathrm{rs}}{\sim} B$, holding when some row
permutation $\sigma \in \mathcal{S}_m$ relates every row $A_i$ to $B_{\sigma(i)}$ via
$\overset{\mathrm{s}}{\sim}$. -/
def RowSymEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, RowSymVecEquiv (A i) (B (σ i))

theorem rowSymEquiv_def (A B : Matrix (Fin m) (Fin n) K) :
    RowSymEquiv A B =
      (∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, RowSymVecEquiv (A i) (B (σ i))) := by
  unfold RowSymEquiv; rfl

/-- Combined inversion-symmetric row and column equivalence
$A \overset{\mathrm{rs,c}}{\sim} B$, holding when $A \overset{\mathrm{rs}}{\sim} B$ and
$A \overset{\mathrm{c}}{\sim} B$. -/
def RowSymColEquiv (A B : Matrix (Fin m) (Fin n) K) : Prop := RowSymEquiv A B ∧ ColEquiv A B

theorem rowSymColEquiv_def (A B : Matrix (Fin m) (Fin n) K) :
    RowSymColEquiv A B = (RowSymEquiv A B ∧ ColEquiv A B) := by
  unfold RowSymColEquiv; rfl

@[simp, grind =]
theorem rowSymColEquiv_iff {A B : Matrix (Fin m) (Fin n) K} :
    RowSymColEquiv A B ↔ RowSymEquiv A B ∧ ColEquiv A B := by
  rw [rowSymColEquiv_def]

/-- Row-entry-multiset equivalence $A \overset{\mathrm{r}}{\sim} B$ implies inversion-symmetric
row equivalence $A \overset{\mathrm{rs}}{\sim} B$. -/
theorem rowSymEquiv_of_rowEntryEquiv {A B : Matrix (Fin m) (Fin n) K} (h : RowEntryEquiv A B) :
    RowSymEquiv A B := by
  rw [rowSymEquiv_def]
  obtain ⟨σ, hσ⟩ := rowEntryEquiv_iff_exists_perm.mp h
  exact ⟨σ, fun i ↦ rowSymVecEquiv_iff.mpr (Or.inl (hσ i))⟩

/-- Combined row-and-column equivalence $A \overset{\mathrm{r,c}}{\sim} B$ implies
inversion-symmetric row-and-column equivalence $A \overset{\mathrm{rs,c}}{\sim} B$. -/
theorem rowSymColEquiv_of_rowColEquiv {A B : Matrix (Fin m) (Fin n) K} (h : RowColEquiv A B) :
    RowSymColEquiv A B :=
  rowSymColEquiv_iff.mpr ⟨rowSymEquiv_of_rowEntryEquiv (rowColEquiv_iff.mp h).1,
    (rowColEquiv_iff.mp h).2⟩

/-- Combined inversion-symmetric row-and-column equivalence $A \overset{\mathrm{rs,c}}{\sim} B$
is equivalent to column equivalence $A \overset{\mathrm{c}}{\sim} B$. -/
theorem rowSymColEquiv_iff_colEquiv {A B : Matrix (Fin m) (Fin n) K} :
    RowSymColEquiv A B ↔ ColEquiv A B :=
  ⟨fun h ↦ (rowSymColEquiv_iff.mp h).2,
    fun h ↦ rowSymColEquiv_of_rowColEquiv (rowColEquiv_of_colEquiv h)⟩

end Inv

section InvolutiveInv

private lemma coe_ofFn_inv {n : ℕ} {K : Type*} [Inv K] (r : Fin n → K) :
    (List.ofFn (r⁻¹) : Multiset K) = ((List.ofFn r : Multiset K).map Inv.inv) := by
  rw [Multiset.map_coe, ← List.ofFn_comp']; rfl

private lemma coe_ofFn_inv_congr {n : ℕ} {K : Type*} [Inv K] {r₁ r₂ : Fin n → K}
    (h : (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K)) :
    (List.ofFn (r₁⁻¹) : Multiset K) = (List.ofFn (r₂⁻¹) : Multiset K) := by
  rw [coe_ofFn_inv, coe_ofFn_inv, h]

/-- When inversion on $K$ is involutive (in particular for any group $K$), the vector relation
$\overset{\mathrm{s}}{\sim}$ (`RowSymVecEquiv`) is an equivalence relation on $K^n$. -/
theorem equivalence_rowSymVecEquiv (n : ℕ) (K : Type*) [InvolutiveInv K] :
    Equivalence (@RowSymVecEquiv n K _) := by
  refine ⟨fun _ ↦ rowSymVecEquiv_iff.mpr (Or.inl rfl), ?_, ?_⟩
  · intro r₁ r₂ h
    rw [rowSymVecEquiv_iff] at h ⊢
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa only [inv_inv] using (coe_ofFn_inv_congr h).symm)
  · intro r₁ r₂ r₃ h₁ h₂
    rw [rowSymVecEquiv_iff] at h₁ h₂ ⊢
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr (h₁.trans h₂)
    · exact Or.inr (h₁.trans (coe_ofFn_inv_congr h₂))
    · exact Or.inl (h₁.trans (by simpa only [inv_inv] using coe_ofFn_inv_congr h₂))

/-- When inversion on $K$ is involutive, `RowSymEquiv` ($\overset{\mathrm{rs}}{\sim}$) is an
equivalence relation on $m \times n$ matrices. -/
theorem equivalence_rowSymEquiv (m n : ℕ) (K : Type*) [InvolutiveInv K] :
    Equivalence (@RowSymEquiv m n K _) := by
  have heq := equivalence_rowSymVecEquiv n K
  refine ⟨fun A ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · rw [rowSymEquiv_def]
    exact ⟨1, fun i ↦ heq.refl (A i)⟩
  · rw [rowSymEquiv_def] at h ⊢
    obtain ⟨σ, hσ⟩ := h
    exact ⟨σ.symm, fun i ↦ by simpa using heq.symm (hσ (σ.symm i))⟩
  · rw [rowSymEquiv_def] at h₁ h₂ ⊢
    obtain ⟨σ, hσ⟩ := h₁
    obtain ⟨τ, hτ⟩ := h₂
    exact ⟨τ * σ, fun i ↦ heq.trans (hσ i) (hτ (σ i))⟩

/-- When inversion on $K$ is involutive, `RowSymColEquiv` ($\overset{\mathrm{rs,c}}{\sim}$) is an
equivalence relation on $m \times n$ matrices. -/
theorem equivalence_rowSymColEquiv (m n : ℕ) (K : Type*) [InvolutiveInv K] :
    Equivalence (@RowSymColEquiv m n K _) := by
  have hrs := equivalence_rowSymEquiv m n K
  refine ⟨fun A ↦ rowSymColEquiv_iff.mpr ⟨hrs.refl A, colEquiv_iff.mpr rfl⟩,
    fun h ↦ rowSymColEquiv_iff.mpr
      ⟨hrs.symm (rowSymColEquiv_iff.mp h).1,
        colEquiv_iff.mpr (colEquiv_iff.mp (rowSymColEquiv_iff.mp h).2).symm⟩,
    fun h₁ h₂ ↦ rowSymColEquiv_iff.mpr
      ⟨hrs.trans (rowSymColEquiv_iff.mp h₁).1 (rowSymColEquiv_iff.mp h₂).1,
        colEquiv_iff.mpr
          ((colEquiv_iff.mp (rowSymColEquiv_iff.mp h₁).2).trans
            (colEquiv_iff.mp (rowSymColEquiv_iff.mp h₂).2))⟩⟩

variable {m n : ℕ} {K : Type*} [InvolutiveInv K]

/-- The `Setoid` on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ induced by inversion-symmetric row
equivalence `RowSymEquiv`. -/
def rowSymSetoid (m : ℕ) (V : Set (Fin n → K)) : Setoid ↥(rowMatrixSet m V) where
  r x y := RowSymEquiv x.1 y.1
  iseqv := (equivalence_rowSymEquiv m n K).comap Subtype.val

@[simp]
theorem rowSymSetoid_rel_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    rowSymSetoid m V x y ↔ RowSymEquiv x.1 y.1 := by
  unfold rowSymSetoid; rfl

/-- The `Setoid.r` relation of `rowSymSetoid m V` coincides with `RowSymEquiv` on the underlying
matrices. -/
theorem rowSymSetoid_r {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    (rowSymSetoid m V).r x y ↔ RowSymEquiv x.1 y.1 := by
  unfold rowSymSetoid; rfl

/-- Equivalence under `rowSymSetoid m V` coincides with `RowSymEquiv` on the underlying
matrices. -/
theorem equiv_rowSymSetoid_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    @HasEquiv.Equiv ↥(rowMatrixSet m V) (@instHasEquivOfSetoid _ (rowSymSetoid m V)) x y ↔
      RowSymEquiv x.1 y.1 := by
  unfold rowSymSetoid; rfl

/-- The `Setoid` on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ induced by combined
inversion-symmetric row-and-column equivalence `RowSymColEquiv`. -/
def rowSymColSetoid (m : ℕ) (V : Set (Fin n → K)) : Setoid ↥(rowMatrixSet m V) where
  r x y := RowSymColEquiv x.1 y.1
  iseqv := (equivalence_rowSymColEquiv m n K).comap Subtype.val

@[simp]
theorem rowSymColSetoid_rel_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    rowSymColSetoid m V x y ↔ RowSymColEquiv x.1 y.1 := by
  unfold rowSymColSetoid; rfl

/-- The `Setoid.r` relation of `rowSymColSetoid m V` coincides with `RowSymColEquiv` on the
underlying matrices. -/
theorem rowSymColSetoid_r {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    (rowSymColSetoid m V).r x y ↔ RowSymColEquiv x.1 y.1 := by
  unfold rowSymColSetoid; rfl

/-- Equivalence under `rowSymColSetoid m V` coincides with `RowSymColEquiv` on the underlying
matrices. -/
theorem equiv_rowSymColSetoid_iff {V : Set (Fin n → K)} {x y : ↥(rowMatrixSet m V)} :
    @HasEquiv.Equiv ↥(rowMatrixSet m V) (@instHasEquivOfSetoid _ (rowSymColSetoid m V)) x y ↔
      RowSymColEquiv x.1 y.1 := by
  unfold rowSymColSetoid; rfl

/-- On the matrix space $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$, combined row-and-column
equivalence implies combined inversion-symmetric row-and-column equivalence. -/
theorem rowSymColSetoid_of_rowColSetoid {V : Set (Fin n → K)} {a b : ↥(rowMatrixSet m V)}
    (h : rowColSetoid m V a b) : rowSymColSetoid m V a b :=
  rowSymColSetoid_rel_iff.mpr (rowSymColEquiv_of_rowColEquiv (rowColSetoid_rel_iff.mp h))

end InvolutiveInv
end GroupSymmEquiv
end Papers.arxiv_2603_17332
