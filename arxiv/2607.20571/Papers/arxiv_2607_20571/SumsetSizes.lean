module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A problem on sumset
   sizes of sets of lattice points", arXiv:2607.20571, https://arxiv.org/abs/2607.20571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranges of Sumset Sizes of Integers and Lattice Points

This module formalizes the first part of Melvyn B. Nathanson,
*"A problem on sumset sizes of sets of lattice points"* (`arXiv:2607.20571`), establishing that the
range of $h$-fold sumset sizes and the range of restricted $h$-fold sumset sizes coincide for finite
subsets of the integers $\mathbb{Z}$ and for finite subsets of the $n$-dimensional integer lattice
$\mathbb{Z}^n$ ($n \ge 1$).

## Main declarations

* `Papers.arxiv_2607_20571.tupleSum`: left-associated sum of a nonempty tuple `Fin (m + 1) → X`
  requiring only `[Add X]`.
* `Papers.arxiv_2607_20571.hFoldSumset` and `Papers.arxiv_2607_20571.restrictedSumset`:
  unrestricted and pairwise-distinct $h$-fold sumsets of a subset `A : Set X`, together with the
  computable `Finset` restricted sumset `Papers.arxiv_2607_20571.finsetRestrictedSumset` and
  bridges to Mathlib's pointwise `h • A`.
* `Papers.arxiv_2607_20571.sumsetSizeRange` and
  `Papers.arxiv_2607_20571.restrictedSumsetSizeRange`: the sets $\mathcal{R}_X(h, k)$ and
  $\widehat{\mathcal{R}}_X(h, k)$ of $h$-fold (and restricted $h$-fold) sumset cardinalities over
  all $k$-element subsets of an additive commutative semigroup $X$, with subsemigroup monotonicity
  and isomorphism invariance.
* `Papers.arxiv_2607_20571.gAdicLinearMap` and `Papers.arxiv_2607_20571.gAdicIntHom`: the
  $g$-adic linear projection $\varphi_g(x_1, \dots, x_n) = \sum_{i=0}^{n-1} x_i g^i$ on
  $\mathbb{R}^n$ and its integer homomorphism counterpart on $\mathbb{Z}^n$.
* `Papers.arxiv_2607_20571.latticeCubeFinset` and `Papers.arxiv_2607_20571.realLatticeCube`:
  discrete lattice cubes $\{0, \dots, m\}^n \subseteq \mathbb{Z}^n$ and
  $[0, m]^n \cap \mathbb{Z}^n \subseteq \mathbb{R}^n$, with $g$-adic injectivity for $g > m$ and
  sharpness counterexamples at $g = m$.
* `Papers.arxiv_2607_20571.isAddFreimanIso_gAdicIntHom` and
  `Papers.arxiv_2607_20571.isAddFreimanIso_gAdicLinearMap`: $\varphi_g$ is an additive Freiman
  isomorphism of order $h$ on any subset of $[0, \ell]^n \cap \mathbb{Z}^n$ when $g > h\ell$.
* `Papers.arxiv_2607_20571.sumsetSizeRange_int_eq_lattice` and
  `Papers.arxiv_2607_20571.restrictedSumsetSizeRange_int_eq_lattice`: equality
  $\mathcal{R}_{\mathbb{Z}}(h, k) = \mathcal{R}_{\mathbb{Z}^n}(h, k)$ and
  $\widehat{\mathcal{R}}_{\mathbb{Z}}(h, k) = \widehat{\mathcal{R}}_{\mathbb{Z}^n}(h, k)$ for
  $n \ge 1$.

## Source correspondence

* Lines 73–79 ($h$-fold and restricted $h$-fold sumsets): `hFoldSumset`, `restrictedSumset`,
  `finsetRestrictedSumset`.
* Lines 80–112 ($\mathcal{R}_X(h, k)$, $\widehat{\mathcal{R}}_X(h, k)$, subsemigroup embeddings,
  and $\mathbb{Z} \hookrightarrow \mathbb{Z}^n$): `sumsetSizeRange`,
  `restrictedSumsetSizeRange`, `sumsetSizeRange_subset_of_injective`,
  `restrictedSumsetSizeRange_subset_of_injective`,
  `sumsetSizeRange_subset_of_addSubsemigroup_equiv`,
  `restrictedSumsetSizeRange_subset_of_addSubsemigroup_equiv`,
  `sumsetSizeRange_int_subset_lattice`, `restrictedSumsetSizeRange_int_subset_lattice`.
* Theorem 1 (`\label{lattice:theorem:Z}`, lines 114–180): `sumsetSizeRange_int_eq_lattice`,
  `restrictedSumsetSizeRange_int_eq_lattice`.
* Equations (1)–(2) (`\label{lattice:sumset-1}`, lines 130–155):
  `gAdicLinearMap`, `gAdicIntHom`, `injOn_gAdicIntHom_latticeCube`,
  `injOn_gAdicLinearMap_realLatticeCube`, `image_gAdicLinearMap_hFoldSumset`,
  `image_gAdicLinearMap_restrictedSumset`, `image_gAdicIntHom_nsmul`,
  `image_gAdicIntHom_finsetRestrictedSumset`.
* Remark on Freiman isomorphisms (lines 182–184): `isAddFreimanIso_gAdicIntHom`,
  `isAddFreimanIso_gAdicLinearMap`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2607_20571

/-! ### Iterated and restricted sumsets on additive structures -/

section Add

variable {X : Type*} [Add X]

/-- Left-associated sum of a nonempty finite tuple `(x₀, …, xₘ)` in a type with addition, defined
without requiring a zero element. -/
def tupleSum : ∀ {m : ℕ}, (Fin (m + 1) → X) → X
  | 0, f => f 0
  | m + 1, f => tupleSum (f ∘ Fin.castSucc) + f (Fin.last (m + 1))

/-- Explicit recursive unfolding equation for `tupleSum`. -/
theorem tupleSum_def :
    ∀ {m : ℕ} (f : Fin (m + 1) → X),
      tupleSum f =
        match m, f with
        | 0, f => f 0
        | m + 1, f => tupleSum (f ∘ Fin.castSucc) + f (Fin.last (m + 1))
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Sum of a `1`-tuple is its sole entry. -/
@[simp, grind =]
theorem tupleSum_zero (f : Fin 1 → X) : tupleSum f = f 0 := rfl

/-- Recursive step for `tupleSum` peeling off the last entry. -/
@[simp, grind =]
theorem tupleSum_succ {m : ℕ} (f : Fin (m + 2) → X) :
    tupleSum f = tupleSum (f ∘ Fin.castSucc) + f (Fin.last (m + 1)) := rfl

/-- The `h`-fold sumset `hA` of a subset `A` of an additive structure `X`, equal to `∅` for
`h = 0`, `A` for `h = 1`, and `hFoldSumset (h + 1) A + A` inductively for `h + 2`. -/
def hFoldSumset : ℕ → Set X → Set X
  | 0, _ => ∅
  | 1, A => A
  | h + 2, A => hFoldSumset (h + 1) A + A

/-- Explicit match unfolding equation for `hFoldSumset`. -/
theorem hFoldSumset_def (h : ℕ) (A : Set X) :
    hFoldSumset h A =
      match h with
      | 0 => ∅
      | 1 => A
      | m + 2 => hFoldSumset (m + 1) A + A := by
  cases h with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- The `0`-fold sumset is empty by convention. -/
@[simp, grind =]
theorem hFoldSumset_zero (A : Set X) : hFoldSumset 0 A = ∅ := rfl

/-- The `1`-fold sumset of `A` is `A` itself. -/
@[simp, grind =]
theorem hFoldSumset_one (A : Set X) : hFoldSumset 1 A = A := rfl

/-- The `(h + 2)`-fold sumset splits as `hFoldSumset (h + 1) A + A`. -/
@[simp, grind =]
theorem hFoldSumset_succ_succ (h : ℕ) (A : Set X) :
    hFoldSumset (h + 2) A = hFoldSumset (h + 1) A + A := rfl

/-- Every `h`-fold sumset of the empty set is empty. -/
@[simp, grind =]
theorem hFoldSumset_empty : ∀ h : ℕ, hFoldSumset h (∅ : Set X) = ∅
  | 0 => rfl
  | 1 => rfl
  | h + 2 => by simp [hFoldSumset_succ_succ, hFoldSumset_empty (h + 1)]

/-- Monotonicity of `hFoldSumset` with respect to set inclusion. -/
theorem hFoldSumset_mono {A B : Set X} (hAB : A ⊆ B) :
    ∀ h : ℕ, hFoldSumset h A ⊆ hFoldSumset h B
  | 0 => Set.Subset.rfl
  | 1 => hAB
  | h + 2 => Set.add_subset_add (hFoldSumset_mono hAB (h + 1)) hAB

/-- Characterization of `(m + 1)`-fold sumset membership via `(m + 1)`-tuples in `A`. -/
theorem mem_hFoldSumset_iff {m : ℕ} {A : Set X} {x : X} :
    x ∈ hFoldSumset (m + 1) A ↔ ∃ f : Fin (m + 1) → X, (∀ i, f i ∈ A) ∧ tupleSum f = x := by
  induction m generalizing x with
  | zero =>
    simp only [tupleSum_zero]
    exact ⟨fun hx => ⟨fun _ => x, fun _ => hx, rfl⟩, fun ⟨f, hf, hfx⟩ => hfx ▸ hf 0⟩
  | succ m ih =>
    rw [hFoldSumset_succ_succ, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rcases ih.mp hy with ⟨g, hgA, rfl⟩
      refine ⟨Fin.snoc g z, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hz
        | cast j => simpa using hgA j
      · rw [tupleSum_succ, Fin.snoc_last]
        have hcast : Fin.snoc g z ∘ Fin.castSucc = g := by
          ext j
          exact @Fin.snoc_castSucc _ (fun _ => X) z g j
        rw [hcast]
    · rintro ⟨f, hfA, rfl⟩
      exact ⟨tupleSum (f ∘ Fin.castSucc),
        ih.mpr ⟨f ∘ Fin.castSucc, fun j => hfA j.castSucc, rfl⟩,
        f (Fin.last (m + 1)), hfA (Fin.last (m + 1)), rfl⟩

/-- The `h`-fold sumset is nonempty if and only if `1 ≤ h` and `A` is nonempty. -/
@[simp]
theorem hFoldSumset_nonempty_iff {h : ℕ} {A : Set X} :
    (hFoldSumset h A).Nonempty ↔ 1 ≤ h ∧ A.Nonempty := by
  cases h with
  | zero => simp
  | succ m =>
    simp only [Nat.le_add_left, true_and]
    constructor
    · rintro ⟨x, hx⟩
      rcases mem_hFoldSumset_iff.mp hx with ⟨f, hfA, _⟩
      exact ⟨f 0, hfA 0⟩
    · rintro ⟨a, ha⟩
      exact ⟨tupleSum (fun _ : Fin (m + 1) => a),
        mem_hFoldSumset_iff.mpr ⟨fun _ => a, fun _ => ha, rfl⟩⟩

/-- Finiteness of `A` implies finiteness of `hFoldSumset h A`. -/
theorem Set.Finite.hFoldSumset {A : Set X} (hA : A.Finite) :
    ∀ h : ℕ, (Papers.arxiv_2607_20571.hFoldSumset h A).Finite
  | 0 => Set.finite_empty
  | 1 => hA
  | h + 2 => (Set.Finite.hFoldSumset hA (h + 1)).add hA

/-- Alias of `Set.Finite.hFoldSumset`. -/
alias hFoldSumset_finite := Set.Finite.hFoldSumset

/-- Trivial upper bound `|hA| ≤ |A|^h` for finite sets `A` and `1 ≤ h`. -/
theorem ncard_hFoldSumset_le {A : Set X} (hA : A.Finite) :
    ∀ {h : ℕ}, 1 ≤ h → (hFoldSumset h A).ncard ≤ A.ncard ^ h
  | 0, hh => absurd hh (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    rw [hFoldSumset_succ_succ, pow_succ]
    have hfin : (hFoldSumset (m + 1) A).Finite := hFoldSumset_finite hA (m + 1)
    have himg : hFoldSumset (m + 1) A + A =
        (fun p : X × X => p.1 + p.2) '' (hFoldSumset (m + 1) A ×ˢ A) := by
      ext x
      simp [Set.mem_add]
    rw [himg]
    calc
      ((fun p : X × X => p.1 + p.2) '' (hFoldSumset (m + 1) A ×ˢ A)).ncard
          ≤ (hFoldSumset (m + 1) A ×ˢ A).ncard := Set.ncard_image_le (hfin.prod hA)
      _ = (hFoldSumset (m + 1) A).ncard * A.ncard := Set.ncard_prod
      _ ≤ A.ncard ^ (m + 1) * A.ncard :=
          Nat.mul_le_mul_right _ (ncard_hFoldSumset_le hA (Nat.succ_pos m))

/-- The restricted `h`-fold sumset of `A`, consisting of all sums of `h` pairwise distinct
elements of `A` (and `∅` for `h = 0`). -/
def restrictedSumset : ℕ → Set X → Set X
  | 0, _ => ∅
  | m + 1, A =>
    { x : X | ∃ f : Fin (m + 1) → X,
        Function.Injective f ∧ (∀ i, f i ∈ A) ∧ tupleSum f = x }

/-- Explicit match unfolding equation for `restrictedSumset`. -/
theorem restrictedSumset_def (h : ℕ) (A : Set X) :
    restrictedSumset h A =
      match h with
      | 0 => ∅
      | m + 1 =>
        { x : X | ∃ f : Fin (m + 1) → X,
            Function.Injective f ∧ (∀ i, f i ∈ A) ∧ tupleSum f = x } := by
  cases h <;> rfl

/-- The `0`-fold restricted sumset is empty by convention. -/
@[simp, grind =]
theorem restrictedSumset_zero (A : Set X) : restrictedSumset 0 A = ∅ := rfl

/-- Membership in `restrictedSumset (m + 1) A` via injective `(m + 1)`-tuples in `A`. -/
@[simp, grind =]
theorem mem_restrictedSumset_iff {m : ℕ} {A : Set X} {x : X} :
    x ∈ restrictedSumset (m + 1) A ↔
      ∃ f : Fin (m + 1) → X, Function.Injective f ∧ (∀ i, f i ∈ A) ∧ tupleSum f = x :=
  Iff.rfl

/-- The `1`-fold restricted sumset of `A` is `A` itself. -/
@[simp, grind =]
theorem restrictedSumset_one (A : Set X) : restrictedSumset 1 A = A := by
  ext x
  simp only [mem_restrictedSumset_iff, tupleSum_zero]
  refine ⟨fun ⟨f, _, hfA, hfx⟩ => hfx ▸ hfA 0, fun hx => ⟨fun _ => x, ?_, fun _ => hx, rfl⟩⟩
  intro i j _
  exact Fin.ext (by omega)

/-- Every restricted sumset of the empty set is empty. -/
@[simp, grind =]
theorem restrictedSumset_empty : ∀ h : ℕ, restrictedSumset h (∅ : Set X) = ∅
  | 0 => rfl
  | _ + 1 => by
    ext x
    simp

/-- The restricted `h`-fold sumset is always contained in the unrestricted `h`-fold sumset. -/
theorem restrictedSumset_subset_hFoldSumset :
    ∀ (h : ℕ) (A : Set X), restrictedSumset h A ⊆ hFoldSumset h A
  | 0, _ => Set.Subset.rfl
  | _ + 1, _ => fun _ ⟨f, _, hfA, hfx⟩ => mem_hFoldSumset_iff.mpr ⟨f, hfA, hfx⟩

/-- Monotonicity of `restrictedSumset` with respect to set inclusion. -/
theorem restrictedSumset_mono {A B : Set X} (hAB : A ⊆ B) :
    ∀ h : ℕ, restrictedSumset h A ⊆ restrictedSumset h B
  | 0 => Set.Subset.rfl
  | _ + 1 => fun _ ⟨f, hinj, hfA, hfx⟩ => ⟨f, hinj, fun i => hAB (hfA i), hfx⟩

/-- Finiteness of `A` implies finiteness of `restrictedSumset h A`. -/
theorem Set.Finite.restrictedSumset {A : Set X} (hA : A.Finite) (h : ℕ) :
    (Papers.arxiv_2607_20571.restrictedSumset h A).Finite :=
  (Set.Finite.hFoldSumset hA h).subset (restrictedSumset_subset_hFoldSumset h A)

/-- Alias of `Set.Finite.restrictedSumset`. -/
alias restrictedSumset_finite := Set.Finite.restrictedSumset

/-- When a finite set `A` has strictly fewer than `h` elements, its restricted `h`-fold sumset is
empty. -/
theorem restrictedSumset_eq_empty_of_ncard_lt {A : Set X} (hA : A.Finite) {h : ℕ}
    (hlt : A.ncard < h) : restrictedSumset h A = ∅ := by
  cases h with
  | zero => omega
  | succ m =>
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨f, hinj, hfA, _⟩
    have hsub : Set.range f ⊆ A := by
      rintro _ ⟨i, rfl⟩
      exact hfA i
    have hcard : m + 1 ≤ A.ncard := by
      calc
        m + 1 = (Set.range f).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
        _ ≤ A.ncard := Set.ncard_le_ncard hsub hA
    omega

end Add

section AddHom

variable {X Y F : Type*} [Add X] [Add Y] [FunLike F X Y] [AddHomClass F X Y]

/-- Additive homomorphisms commute with `tupleSum`. -/
theorem map_tupleSum (φ : F) :
    ∀ {m : ℕ} (f : Fin (m + 1) → X), φ (tupleSum f) = tupleSum (φ ∘ f)
  | 0, _ => rfl
  | m + 1, f => by
    rw [tupleSum_succ, map_add, map_tupleSum φ (f ∘ Fin.castSucc), tupleSum_succ]
    rfl

/-- Additive homomorphisms commute with `hFoldSumset` under set images. -/
theorem image_hFoldSumset (φ : F) :
    ∀ (h : ℕ) (A : Set X), φ '' hFoldSumset h A = hFoldSumset h (φ '' A)
  | 0, _ => by simp
  | 1, _ => by simp
  | h + 2, A => by
    ext y
    simp only [hFoldSumset_succ_succ, ← image_hFoldSumset φ (h + 1) A, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, (map_add φ u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add φ u v⟩

/-- Additive homomorphisms that are injective on `A` commute with `restrictedSumset` under set
images. -/
theorem image_restrictedSumset_of_injOn (φ : F) (h : ℕ) {A : Set X} (hinj : Set.InjOn φ A) :
    φ '' restrictedSumset h A = restrictedSumset h (φ '' A) := by
  cases h with
  | zero => simp
  | succ m =>
    ext y
    simp only [Set.mem_image, mem_restrictedSumset_iff]
    constructor
    · rintro ⟨x, ⟨f, hfinj, hfA, rfl⟩, rfl⟩
      refine ⟨φ ∘ f, ?_, fun i => ⟨f i, hfA i, rfl⟩, (map_tupleSum φ f).symm⟩
      intro i j hij
      exact hfinj (hinj (hfA i) (hfA j) hij)
    · rintro ⟨g, hginj, hgA, rfl⟩
      choose f hfA hφf using hgA
      refine ⟨tupleSum f, ⟨f, ?_, hfA, rfl⟩, ?_⟩
      · intro i j hij
        exact hginj (by rw [← hφf i, ← hφf j, hij])
      · rw [map_tupleSum]
        congr 1
        ext i
        exact hφf i

end AddHom

section FinsetPointwise

variable {X : Type*} [AddCommMonoid X] [DecidableEq X]

/-- Computable `Finset` counterpart of the restricted `h`-fold sumset, formed by summing each
`h`-element subset of `A`. -/
def finsetRestrictedSumset (h : ℕ) (A : Finset X) : Finset X :=
  (A.powersetCard h).image (fun B => ∑ x ∈ B, x)

/-- Unfolding equation for `finsetRestrictedSumset`. -/
theorem finsetRestrictedSumset_def (h : ℕ) (A : Finset X) :
    finsetRestrictedSumset h A = (A.powersetCard h).image (fun B => ∑ x ∈ B, x) := rfl

/-- Membership in `finsetRestrictedSumset h A` via `h`-element subsets of `A`. -/
@[simp, grind =]
theorem mem_finsetRestrictedSumset_iff {h : ℕ} {A : Finset X} {x : X} :
    x ∈ finsetRestrictedSumset h A ↔ ∃ B ⊆ A, #B = h ∧ ∑ y ∈ B, y = x := by
  simp only [finsetRestrictedSumset, Finset.mem_image, Finset.mem_powersetCard]
  exact ⟨fun ⟨B, ⟨hBA, hB⟩, hx⟩ => ⟨B, hBA, hB, hx⟩,
    fun ⟨B, hBA, hB, hx⟩ => ⟨B, ⟨hBA, hB⟩, hx⟩⟩

/-- At `h = 0`, `finsetRestrictedSumset 0 A` is `{0}`. -/
@[simp]
theorem finsetRestrictedSumset_zero (A : Finset X) :
    finsetRestrictedSumset 0 A = {0} := by
  simp [finsetRestrictedSumset]

/-- Cardinality of `finsetRestrictedSumset h A` is at most `(#A).choose h`. -/
theorem card_finsetRestrictedSumset_le (h : ℕ) (A : Finset X) :
    #(finsetRestrictedSumset h A) ≤ (#A).choose h :=
  Finset.card_image_le.trans (by rw [Finset.card_powersetCard])

end FinsetPointwise

section AddCommMonoid

variable {X : Type*} [AddCommMonoid X]

/-- In an additive commutative monoid, `tupleSum` agrees with `Finset.univ.sum`. -/
@[simp, grind =]
theorem tupleSum_eq_sum :
    ∀ {m : ℕ} (f : Fin (m + 1) → X), tupleSum f = ∑ i : Fin (m + 1), f i
  | 0, f => by simp [tupleSum_zero]
  | m + 1, f => by
    rw [tupleSum_succ, tupleSum_eq_sum (f ∘ Fin.castSucc), Fin.sum_univ_castSucc f]
    rfl

/-- For `1 ≤ h`, Mathlib's pointwise scalar `h • S` on `Set X` agrees with `hFoldSumset h S`. -/
@[simp, grind =]
theorem nsmul_set_eq_hFoldSumset {h : ℕ} (hh : 1 ≤ h) (S : Set X) :
    h • S = hFoldSumset h S := by
  induction h with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [succ_nsmul, ih (Nat.succ_pos m), hFoldSumset_succ_succ]

/-- Translation equivariance of `(m + 1)`-fold sumsets in an additive commutative monoid. -/
theorem hFoldSumset_vadd (c : X) (m : ℕ) (A : Set X) :
    hFoldSumset (m + 1) (c +ᵥ A) = ((m + 1) • c) +ᵥ hFoldSumset (m + 1) A := by
  ext x
  simp only [mem_hFoldSumset_iff, Set.mem_vadd_set, vadd_eq_add, tupleSum_eq_sum]
  constructor
  · rintro ⟨f, hfA, rfl⟩
    choose g hgA hcg using hfA
    refine ⟨∑ i : Fin (m + 1), g i, ⟨g, hgA, rfl⟩, ?_⟩
    calc
      (m + 1) • c + ∑ i : Fin (m + 1), g i
          = (∑ _i : Fin (m + 1), c) + ∑ i : Fin (m + 1), g i := by simp
      _ = ∑ i : Fin (m + 1), (c + g i) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin (m + 1), f i := by simp_rw [hcg]
  · rintro ⟨y, ⟨g, hgA, rfl⟩, rfl⟩
    refine ⟨fun i => c + g i, fun i => ⟨g i, hgA i, rfl⟩, ?_⟩
    rw [Finset.sum_add_distrib]
    simp

end AddCommMonoid

section FinsetBridge

variable {X : Type*} [AddCommMonoid X] [DecidableEq X]

/-- Coercion of `Finset` pointwise `h • A` equals `hFoldSumset h (A : Set X)` for `1 ≤ h`. -/
@[grind =]
theorem coe_nsmul_eq_hFoldSumset {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    ((h • A : Finset X) : Set X) = hFoldSumset h (A : Set X) := by
  rw [Finset.coe_nsmul, nsmul_set_eq_hFoldSumset hh]

/-- Cardinality of `hFoldSumset h (A : Set X)` equals `#(h • A)` for `1 ≤ h`. -/
@[simp, grind =]
theorem ncard_hFoldSumset_coe {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    (hFoldSumset h (A : Set X)).ncard = #(h • A) := by
  rw [← coe_nsmul_eq_hFoldSumset hh, Set.ncard_coe_finset]

/-- Coercion of `finsetRestrictedSumset h A` equals `restrictedSumset h (A : Set X)` for `1 ≤ h`. -/
@[simp, grind =]
theorem coe_finsetRestrictedSumset {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    ((finsetRestrictedSumset h A : Finset X) : Set X) = restrictedSumset h (A : Set X) := by
  cases h with
  | zero => omega
  | succ m =>
    ext x
    simp only [Finset.mem_coe, mem_finsetRestrictedSumset_iff, mem_restrictedSumset_iff,
      tupleSum_eq_sum]
    constructor
    · rintro ⟨B, hBA, hcard, rfl⟩
      have hcard' : Fintype.card B = m + 1 := by
        rw [Fintype.card_coe, hcard]
      let e : Fin (m + 1) ≃ B := (Fintype.equivFinOfCardEq hcard').symm
      refine ⟨fun i => (e i : X), Subtype.val_injective.comp e.injective,
        fun i => hBA (e i).2, ?_⟩
      calc
        ∑ i : Fin (m + 1), (e i : X) = ∑ b : B, (b : X) := e.sum_comp Subtype.val
        _ = ∑ y ∈ B, y := Finset.sum_coe_sort B id
    · rintro ⟨f, hinj, hfA, rfl⟩
      refine ⟨Finset.univ.map ⟨f, hinj⟩, ?_, by simp, by simp⟩
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
      exact hfA i

/-- Cardinality of `restrictedSumset h (A : Set X)` equals `#(finsetRestrictedSumset h A)` for
`1 ≤ h`. -/
@[simp, grind =]
theorem ncard_restrictedSumset_coe {h : ℕ} (hh : 1 ≤ h) (A : Finset X) :
    (restrictedSumset h (A : Set X)).ncard = #(finsetRestrictedSumset h A) := by
  rw [← coe_finsetRestrictedSumset hh, Set.ncard_coe_finset]

end FinsetBridge

section RestrictedUpperBound

variable {X : Type*} [AddCommMonoid X]

/-- Binomial upper bound `|ĥA| ≤ (|A|).choose h` for finite subsets `S` of an additive commutative
monoid. -/
theorem ncard_restrictedSumset_le {S : Set X} (hS : S.Finite) (h : ℕ) :
    (restrictedSumset h S).ncard ≤ S.ncard.choose h := by
  classical
  cases h with
  | zero => simp
  | succ m =>
    let A : Finset X := hS.toFinset
    have hA : (A : Set X) = S := hS.coe_toFinset
    rw [← hA, ncard_restrictedSumset_coe (Nat.succ_pos m), Set.ncard_coe_finset]
    exact card_finsetRestrictedSumset_le (m + 1) A

end RestrictedUpperBound

section AddCommGroup

variable {X : Type*} [AddCommGroup X]

/-- Cardinality of `hFoldSumset` is invariant under translation in an additive commutative group. -/
@[simp]
theorem ncard_hFoldSumset_vadd (c : X) (h : ℕ) (A : Set X) :
    (hFoldSumset h (c +ᵥ A)).ncard = (hFoldSumset h A).ncard := by
  cases h with
  | zero => simp
  | succ m =>
    rw [hFoldSumset_vadd, ← Set.image_vadd]
    exact Set.ncard_image_of_injective _ (add_right_injective _)

/-- Translation equivariance of `(m + 1)`-fold restricted sumsets in an additive commutative
group. -/
theorem restrictedSumset_vadd (c : X) (m : ℕ) (A : Set X) :
    restrictedSumset (m + 1) (c +ᵥ A) = ((m + 1) • c) +ᵥ restrictedSumset (m + 1) A := by
  ext x
  simp only [mem_restrictedSumset_iff, Set.mem_vadd_set, vadd_eq_add, tupleSum_eq_sum]
  constructor
  · rintro ⟨f, hfinj, hfA, rfl⟩
    refine ⟨∑ i : Fin (m + 1), (-c + f i), ⟨fun i => -c + f i, ?_, ?_, rfl⟩, ?_⟩
    · intro i j hij
      exact hfinj (add_left_cancel hij)
    · intro i
      rcases hfA i with ⟨a, ha, hca⟩
      simpa [← hca] using ha
    · calc
        (m + 1) • c + ∑ i : Fin (m + 1), (-c + f i)
            = (∑ _i : Fin (m + 1), c) + ∑ i : Fin (m + 1), (-c + f i) := by simp
        _ = ∑ i : Fin (m + 1), (c + (-c + f i)) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin (m + 1), f i := by simp
  · rintro ⟨y, ⟨g, hginj, hgA, rfl⟩, rfl⟩
    refine ⟨fun i => c + g i, ?_, fun i => ⟨g i, hgA i, rfl⟩, ?_⟩
    · intro i j hij
      exact hginj (add_left_cancel hij)
    · rw [Finset.sum_add_distrib]
      simp

/-- Cardinality of `restrictedSumset` is invariant under translation in an additive commutative
group. -/
@[simp]
theorem ncard_restrictedSumset_vadd (c : X) (h : ℕ) (A : Set X) :
    (restrictedSumset h (c +ᵥ A)).ncard = (restrictedSumset h A).ncard := by
  cases h with
  | zero => simp
  | succ m =>
    rw [restrictedSumset_vadd, ← Set.image_vadd]
    exact Set.ncard_image_of_injective _ (add_right_injective _)

end AddCommGroup

/-! ### Ranges of sumset sizes and subsemigroup embeddings -/

section SumsetSizeRange

/-- The range of `h`-fold sumset sizes `ℛ_X(h, k)` of finite `k`-element subsets of an additive
commutative semigroup `X`. -/
def sumsetSizeRange (X : Type*) [AddCommSemigroup X] (h k : ℕ) : Set ℕ :=
  { t : ℕ | ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (hFoldSumset h A).ncard = t }

/-- Unfolding equation for `sumsetSizeRange`. -/
theorem sumsetSizeRange_def (X : Type*) [AddCommSemigroup X] (h k : ℕ) :
    sumsetSizeRange X h k =
      { t : ℕ | ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (hFoldSumset h A).ncard = t } := rfl

/-- Membership characterization for `sumsetSizeRange`. -/
@[simp, grind =]
theorem mem_sumsetSizeRange_iff {X : Type*} [AddCommSemigroup X] {h k t : ℕ} :
    t ∈ sumsetSizeRange X h k ↔
      ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (hFoldSumset h A).ncard = t :=
  Iff.rfl

/-- The range of restricted `h`-fold sumset sizes `ℛ̂_X(h, k)` of finite `k`-element subsets of an
additive commutative semigroup `X`. -/
def restrictedSumsetSizeRange (X : Type*) [AddCommSemigroup X] (h k : ℕ) : Set ℕ :=
  { t : ℕ | ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (restrictedSumset h A).ncard = t }

/-- Unfolding equation for `restrictedSumsetSizeRange`. -/
theorem restrictedSumsetSizeRange_def (X : Type*) [AddCommSemigroup X] (h k : ℕ) :
    restrictedSumsetSizeRange X h k =
      { t : ℕ | ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (restrictedSumset h A).ncard = t } := rfl

/-- Membership characterization for `restrictedSumsetSizeRange`. -/
@[simp, grind =]
theorem mem_restrictedSumsetSizeRange_iff {X : Type*} [AddCommSemigroup X] {h k t : ℕ} :
    t ∈ restrictedSumsetSizeRange X h k ↔
      ∃ A : Set X, A.Finite ∧ A.ncard = k ∧ (restrictedSumset h A).ncard = t :=
  Iff.rfl

/-- For `k = 0`, the only `0`-element subset is `∅`, so `sumsetSizeRange X h 0 = {0}`. -/
@[simp]
theorem sumsetSizeRange_zero_right (X : Type*) [AddCommSemigroup X] (h : ℕ) :
    sumsetSizeRange X h 0 = {0} := by
  ext t
  simp only [mem_sumsetSizeRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, hcard, rfl⟩
    rw [Set.ncard_eq_zero hA |>.mp hcard, hFoldSumset_empty, Set.ncard_empty]
  · rintro rfl
    exact ⟨∅, Set.finite_empty, Set.ncard_empty X, by simp⟩

/-- For `k = 0`, `restrictedSumsetSizeRange X h 0 = {0}`. -/
@[simp]
theorem restrictedSumsetSizeRange_zero_right (X : Type*) [AddCommSemigroup X] (h : ℕ) :
    restrictedSumsetSizeRange X h 0 = {0} := by
  ext t
  simp only [mem_restrictedSumsetSizeRange_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, hcard, rfl⟩
    rw [Set.ncard_eq_zero hA |>.mp hcard, restrictedSumset_empty, Set.ncard_empty]
  · rintro rfl
    exact ⟨∅, Set.finite_empty, Set.ncard_empty X, by simp⟩

/-- In an infinite additive commutative semigroup, `sumsetSizeRange X h k` is nonempty for all
`h` and `k`. -/
theorem sumsetSizeRange_nonempty (X : Type*) [AddCommSemigroup X] [Infinite X] (h k : ℕ) :
    (sumsetSizeRange X h k).Nonempty := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X k
  exact ⟨(hFoldSumset h (s : Set X)).ncard, (s : Set X), s.finite_toSet,
    by rw [Set.ncard_coe_finset, hs], rfl⟩

/-- In an infinite additive commutative semigroup, `restrictedSumsetSizeRange X h k` is nonempty
for all `h` and `k`. -/
theorem restrictedSumsetSizeRange_nonempty (X : Type*) [AddCommSemigroup X] [Infinite X]
    (h k : ℕ) : (restrictedSumsetSizeRange X h k).Nonempty := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X k
  exact ⟨(restrictedSumset h (s : Set X)).ncard, (s : Set X), s.finite_toSet,
    by rw [Set.ncard_coe_finset, hs], rfl⟩

/-- `Finset` characterization of `sumsetSizeRange` for `1 ≤ h`. -/
theorem mem_sumsetSizeRange_iff_finset {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {h : ℕ} (hh : 1 ≤ h) {k t : ℕ} :
    t ∈ sumsetSizeRange X h k ↔ ∃ A : Finset X, #A = k ∧ #(h • A) = t := by
  simp only [mem_sumsetSizeRange_iff]
  constructor
  · rintro ⟨S, hS, hcard, rfl⟩
    refine ⟨hS.toFinset, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, hS.coe_toFinset, hcard]
    · rw [← ncard_hFoldSumset_coe hh, hS.coe_toFinset]
  · rintro ⟨A, hcard, rfl⟩
    exact ⟨(A : Set X), A.finite_toSet, by rw [Set.ncard_coe_finset, hcard],
      ncard_hFoldSumset_coe hh A⟩

/-- `Finset` characterization of `restrictedSumsetSizeRange` for `1 ≤ h`. -/
theorem mem_restrictedSumsetSizeRange_iff_finset {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {h : ℕ} (hh : 1 ≤ h) {k t : ℕ} :
    t ∈ restrictedSumsetSizeRange X h k ↔
      ∃ A : Finset X, #A = k ∧ #(finsetRestrictedSumset h A) = t := by
  simp only [mem_restrictedSumsetSizeRange_iff]
  constructor
  · rintro ⟨S, hS, hcard, rfl⟩
    refine ⟨hS.toFinset, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, hS.coe_toFinset, hcard]
    · rw [← ncard_restrictedSumset_coe hh, hS.coe_toFinset]
  · rintro ⟨A, hcard, rfl⟩
    exact ⟨(A : Set X), A.finite_toSet, by rw [Set.ncard_coe_finset, hcard],
      ncard_restrictedSumset_coe hh A⟩

/-- An injective additive homomorphism `X →ₙ+ Y` induces `ℛ_X(h, k) ⊆ ℛ_Y(h, k)`. -/
theorem sumsetSizeRange_subset_of_injective {X Y : Type*} [AddCommSemigroup X]
    [AddCommSemigroup Y] (f : X →ₙ+ Y) (hf : Function.Injective f) (h k : ℕ) :
    sumsetSizeRange X h k ⊆ sumsetSizeRange Y h k := by
  rintro t ⟨A, hA, hcard, rfl⟩
  refine ⟨f '' A, hA.image f, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective A hf, hcard]
  · rw [← image_hFoldSumset f h A, Set.ncard_image_of_injective _ hf]

/-- An injective additive homomorphism `X →ₙ+ Y` induces `ℛ̂_X(h, k) ⊆ ℛ̂_Y(h, k)`. -/
theorem restrictedSumsetSizeRange_subset_of_injective {X Y : Type*} [AddCommSemigroup X]
    [AddCommSemigroup Y] (f : X →ₙ+ Y) (hf : Function.Injective f) (h k : ℕ) :
    restrictedSumsetSizeRange X h k ⊆ restrictedSumsetSizeRange Y h k := by
  rintro t ⟨A, hA, hcard, rfl⟩
  refine ⟨f '' A, hA.image f, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective A hf, hcard]
  · rw [← image_restrictedSumset_of_injOn f h hf.injOn, Set.ncard_image_of_injective _ hf]

/-- If `X` is additively isomorphic to an additive subsemigroup of `Y`, then
`ℛ_X(h, k) ⊆ ℛ_Y(h, k)`. -/
theorem sumsetSizeRange_subset_of_addSubsemigroup_equiv {X Y : Type*} [AddCommSemigroup X]
    [AddCommSemigroup Y] (S : AddSubsemigroup Y) (e : X ≃+ S) (h k : ℕ) :
    sumsetSizeRange X h k ⊆ sumsetSizeRange Y h k := by
  let ι : S →ₙ+ Y :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl }
  exact sumsetSizeRange_subset_of_injective (ι.comp (e : X →ₙ+ S))
    (Subtype.val_injective.comp e.injective) h k

/-- If `X` is additively isomorphic to an additive subsemigroup of `Y`, then
`ℛ̂_X(h, k) ⊆ ℛ̂_Y(h, k)`. -/
theorem restrictedSumsetSizeRange_subset_of_addSubsemigroup_equiv {X Y : Type*}
    [AddCommSemigroup X] [AddCommSemigroup Y] (S : AddSubsemigroup Y) (e : X ≃+ S) (h k : ℕ) :
    restrictedSumsetSizeRange X h k ⊆ restrictedSumsetSizeRange Y h k := by
  let ι : S →ₙ+ Y :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl }
  exact restrictedSumsetSizeRange_subset_of_injective (ι.comp (e : X →ₙ+ S))
    (Subtype.val_injective.comp e.injective) h k

/-- Additive isomorphism invariance of `sumsetSizeRange`. -/
theorem sumsetSizeRange_congr {X Y : Type*} [AddCommSemigroup X] [AddCommSemigroup Y]
    (e : X ≃+ Y) (h k : ℕ) : sumsetSizeRange X h k = sumsetSizeRange Y h k :=
  Set.Subset.antisymm
    (sumsetSizeRange_subset_of_injective (e : X →ₙ+ Y) e.injective h k)
    (sumsetSizeRange_subset_of_injective (e.symm : Y →ₙ+ X) e.symm.injective h k)

/-- Additive isomorphism invariance of `restrictedSumsetSizeRange`. -/
theorem restrictedSumsetSizeRange_congr {X Y : Type*} [AddCommSemigroup X] [AddCommSemigroup Y]
    (e : X ≃+ Y) (h k : ℕ) :
    restrictedSumsetSizeRange X h k = restrictedSumsetSizeRange Y h k :=
  Set.Subset.antisymm
    (restrictedSumsetSizeRange_subset_of_injective (e : X →ₙ+ Y) e.injective h k)
    (restrictedSumsetSizeRange_subset_of_injective (e.symm : Y →ₙ+ X) e.symm.injective h k)

/-- Embedding `ℤ` along the first coordinate of `ℤⁿ` ($n \ge 1$) yields
`ℛ_ℤ(h, k) ⊆ ℛ_{ℤⁿ}(h, k)`. -/
theorem sumsetSizeRange_int_subset_lattice {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    sumsetSizeRange ℤ h k ⊆ sumsetSizeRange (Fin n → ℤ) h k := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ι : ℤ →ₙ+ (Fin n → ℤ) :=
    { toFun := fun z => Pi.single i₀ z
      map_add' := fun x y => Pi.single_add (f := fun _ : Fin n => ℤ) i₀ x y }
  exact sumsetSizeRange_subset_of_injective ι
    (Pi.single_injective (M := fun _ : Fin n => ℤ) i₀) h k

/-- Embedding `ℤ` along the first coordinate of `ℤⁿ` ($n \ge 1$) yields
`ℛ̂_ℤ(h, k) ⊆ ℛ̂_{ℤⁿ}(h, k)`. -/
theorem restrictedSumsetSizeRange_int_subset_lattice {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    restrictedSumsetSizeRange ℤ h k ⊆ restrictedSumsetSizeRange (Fin n → ℤ) h k := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ι : ℤ →ₙ+ (Fin n → ℤ) :=
    { toFun := fun z => Pi.single i₀ z
      map_add' := fun x y => Pi.single_add (f := fun _ : Fin n => ℤ) i₀ x y }
  exact restrictedSumsetSizeRange_subset_of_injective ι
    (Pi.single_injective (M := fun _ : Fin n => ℤ) i₀) h k

/-- Sharpness at `n = 0`: `Fin 0 → ℤ` has a single element, so `sumsetSizeRange (Fin 0 → ℤ) h k`
is empty whenever `2 ≤ k`. -/
theorem sumsetSizeRange_lattice_zero_eq_empty {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    sumsetSizeRange (Fin 0 → ℤ) h k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro t ⟨A, _, hcard, _⟩
  have hle : A.ncard ≤ 1 := by
    calc
      A.ncard ≤ (Set.univ : Set (Fin 0 → ℤ)).ncard := Set.ncard_le_ncard (Set.subset_univ A)
      _ = 1 := by simp
  omega

/-- Sharpness at `n = 0`: `restrictedSumsetSizeRange (Fin 0 → ℤ) h k` is empty whenever
`2 ≤ k`. -/
theorem restrictedSumsetSizeRange_lattice_zero_eq_empty {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    restrictedSumsetSizeRange (Fin 0 → ℤ) h k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro t ⟨A, _, hcard, _⟩
  have hle : A.ncard ≤ 1 := by
    calc
      A.ncard ≤ (Set.univ : Set (Fin 0 → ℤ)).ncard := Set.ncard_le_ncard (Set.subset_univ A)
      _ = 1 := by simp
  omega

/-- Sharpness witness showing the dimension hypothesis `1 ≤ n` cannot be dropped when `2 ≤ k`. -/
theorem sumsetSizeRange_int_ne_lattice_zero {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    sumsetSizeRange ℤ h k ≠ sumsetSizeRange (Fin 0 → ℤ) h k := by
  rw [sumsetSizeRange_lattice_zero_eq_empty hk h]
  exact (sumsetSizeRange_nonempty ℤ h k).ne_empty

end SumsetSizeRange

/-! ### $g$-adic linear projection, lattice cubes, Freiman isomorphism, and equality of ranges -/

section GAdic

/-- The real $g$-adic linear functional $\varphi_g(x_1, \dots, x_n) = \sum_{i=0}^{n-1} x_i g^i$
mapping `Fin n → ℝ` to `ℝ`. -/
def gAdicLinearMap (n : ℕ) (g : ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, x i * g ^ (i : ℕ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, Finset.mul_sum]

/-- Explicit definition of `gAdicLinearMap`. -/
theorem gAdicLinearMap_def (n : ℕ) (g : ℝ) :
    (gAdicLinearMap n g : (Fin n → ℝ) → ℝ) = fun x => ∑ i : Fin n, x i * g ^ (i : ℕ) := rfl

/-- Evaluation formula for `gAdicLinearMap`. -/
@[simp, grind =]
theorem gAdicLinearMap_apply (n : ℕ) (g : ℝ) (x : Fin n → ℝ) :
    gAdicLinearMap n g x = ∑ i : Fin n, x i * g ^ (i : ℕ) := rfl

/-- The integer $g$-adic additive group homomorphism $x \mapsto \sum_{i=0}^{n-1} x_i g^i$
mapping `Fin n → ℤ` to `ℤ`. -/
def gAdicIntHom (n : ℕ) (g : ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun x := ∑ i : Fin n, x i * g ^ (i : ℕ)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

/-- Explicit definition of `gAdicIntHom`. -/
theorem gAdicIntHom_def (n : ℕ) (g : ℤ) :
    (gAdicIntHom n g : (Fin n → ℤ) → ℤ) = fun x => ∑ i : Fin n, x i * g ^ (i : ℕ) := rfl

/-- Evaluation formula for `gAdicIntHom`. -/
@[simp, grind =]
theorem gAdicIntHom_apply (n : ℕ) (g : ℤ) (x : Fin n → ℤ) :
    gAdicIntHom n g x = ∑ i : Fin n, x i * g ^ (i : ℕ) := rfl

/-- Compatibility of `gAdicIntHom` with `gAdicLinearMap` under casting from `ℤ` to `ℝ`. -/
@[norm_cast]
theorem cast_gAdicIntHom (n : ℕ) (g : ℤ) (x : Fin n → ℤ) :
    ((gAdicIntHom n g x : ℤ) : ℝ) = gAdicLinearMap n (g : ℝ) (fun i => (x i : ℝ)) := by
  simp

/-- The finite integer lattice cube `{0, …, m}ⁿ ⊆ ℤⁿ`. -/
def latticeCubeFinset (n m : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (m : ℤ))

/-- Explicit definition of `latticeCubeFinset`. -/
theorem latticeCubeFinset_def (n m : ℕ) :
    latticeCubeFinset n m = Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (m : ℤ)) :=
  rfl

/-- Coordinatewise characterization of membership in `latticeCubeFinset n m`. -/
@[simp, grind =]
theorem mem_latticeCubeFinset_iff {n m : ℕ} {x : Fin n → ℤ} :
    x ∈ latticeCubeFinset n m ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ (m : ℤ) := by
  simp [latticeCubeFinset, Fintype.mem_piFinset]

/-- The origin belongs to every `latticeCubeFinset n m`. -/
theorem zero_mem_latticeCubeFinset (n m : ℕ) : (0 : Fin n → ℤ) ∈ latticeCubeFinset n m := by
  simp

/-- Every `latticeCubeFinset n m` is nonempty. -/
theorem latticeCubeFinset_nonempty (n m : ℕ) : (latticeCubeFinset n m).Nonempty :=
  ⟨0, zero_mem_latticeCubeFinset n m⟩

/-- Monotonicity of `latticeCubeFinset` in the side-length parameter `m`. -/
theorem latticeCubeFinset_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    latticeCubeFinset n m₁ ⊆ latticeCubeFinset n m₂ := by
  intro x hx
  rw [mem_latticeCubeFinset_iff] at hx ⊢
  intro i
  exact ⟨(hx i).1, (hx i).2.trans (by exact_mod_cast hm)⟩

/-- If `A ⊆ latticeCubeFinset n ℓ`, then `h • A ⊆ latticeCubeFinset n (h * ℓ)`. -/
theorem nsmul_subset_latticeCubeFinset {n ℓ : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ latticeCubeFinset n ℓ) :
    ∀ h : ℕ, h • A ⊆ latticeCubeFinset n (h * ℓ)
  | 0 => by
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    simp
  | h + 1 => by
    intro x hx
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    have hy' := mem_latticeCubeFinset_iff.mp (nsmul_subset_latticeCubeFinset hA h hy)
    have hz' := mem_latticeCubeFinset_iff.mp (hA hz)
    rw [mem_latticeCubeFinset_iff]
    intro i
    have h1 := hy' i
    have h2 := hz' i
    simp only [Pi.add_apply, Nat.add_mul, one_mul, Nat.cast_add]
    omega

private theorem finset_sum_apply_int {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → Fin n → ℤ) (i : Fin n) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- If `A ⊆ latticeCubeFinset n ℓ`, then
`finsetRestrictedSumset h A ⊆ latticeCubeFinset n (h * ℓ)`. -/
theorem finsetRestrictedSumset_subset_latticeCubeFinset {n ℓ : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ latticeCubeFinset n ℓ) (h : ℕ) :
    finsetRestrictedSumset h A ⊆ latticeCubeFinset n (h * ℓ) := by
  intro x hx
  rcases mem_finsetRestrictedSumset_iff.mp hx with ⟨B, hBA, hcard, rfl⟩
  rw [mem_latticeCubeFinset_iff]
  intro i
  rw [finset_sum_apply_int B (fun y => y) i]
  have hB : ∀ y ∈ B, 0 ≤ y i ∧ y i ≤ (ℓ : ℤ) := fun y hy =>
    mem_latticeCubeFinset_iff.mp (hA (hBA hy)) i
  refine ⟨Finset.sum_nonneg fun y hy => (hB y hy).1, ?_⟩
  calc
    ∑ y ∈ B, y i ≤ ∑ _y ∈ B, (ℓ : ℤ) := Finset.sum_le_sum fun y hy => (hB y hy).2
    _ = ((h * ℓ : ℕ) : ℤ) := by simp [hcard]

/-- Any finite set `A ⊆ ℤⁿ` whose coordinates vary by at most `ℓ` can be translated into
`latticeCubeFinset n ℓ`. -/
theorem exists_vadd_subset_latticeCubeFinset_of_sub_le {n ℓ : ℕ} {A : Finset (Fin n → ℤ)}
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin n, x i - y i ≤ (ℓ : ℤ)) :
    ∃ c : Fin n → ℤ, c +ᵥ A ⊆ latticeCubeFinset n ℓ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · let proj : Fin n → (Fin n → ℤ) → ℤ := fun i x => x i
    let m : Fin n → ℤ := fun i => (A.image (proj i)).min' (hne.image (proj i))
    refine ⟨-m, ?_⟩
    intro z hz
    rcases Finset.mem_vadd_finset.mp hz with ⟨x, hx, rfl⟩
    rw [mem_latticeCubeFinset_iff]
    intro i
    have hx_img : x i ∈ A.image (proj i) := Finset.mem_image_of_mem (proj i) hx
    have hle : m i ≤ x i := Finset.min'_le (A.image (proj i)) (x i) hx_img
    have hmem : m i ∈ A.image (proj i) := Finset.min'_mem (A.image (proj i)) (hne.image (proj i))
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyi⟩
    have hdiff : x i - y i ≤ (ℓ : ℤ) := hdiam x hx y hy i
    change y i = m i at hyi
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply]
    omega

/-- The embedded lattice cube `[0, m]ⁿ ∩ ℤⁿ` inside `ℝⁿ`. -/
def realLatticeCube (n m : ℕ) : Set (Fin n → ℝ) :=
  (fun (x : Fin n → ℤ) (i : Fin n) => (x i : ℝ)) ''
    (latticeCubeFinset n m : Set (Fin n → ℤ))

/-- Explicit definition of `realLatticeCube`. -/
theorem realLatticeCube_def (n m : ℕ) :
    realLatticeCube n m =
      (fun (x : Fin n → ℤ) (i : Fin n) => (x i : ℝ)) ''
        (latticeCubeFinset n m : Set (Fin n → ℤ)) := rfl

/-- Characterization of `realLatticeCube n m` as `[0, m]ⁿ ∩ ℤⁿ ⊆ ℝⁿ`. -/
@[simp, grind =]
theorem mem_realLatticeCube_iff {n m : ℕ} {y : Fin n → ℝ} :
    y ∈ realLatticeCube n m ↔
      (∀ i : Fin n, y i ∈ Set.Icc (0 : ℝ) (m : ℝ)) ∧
        ∃ x : Fin n → ℤ, ∀ i : Fin n, y i = (x i : ℝ) := by
  rw [realLatticeCube_def]
  simp only [Set.mem_image, Finset.mem_coe, mem_latticeCubeFinset_iff, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => ?_, ⟨x, fun _ => rfl⟩⟩
    dsimp only
    exact ⟨by exact_mod_cast (hx i).1, by exact_mod_cast (hx i).2⟩
  · rintro ⟨hIcc, ⟨x, hx⟩⟩
    refine ⟨x, fun i => ?_, funext fun i => (hx i).symm⟩
    have hxi := hIcc i
    rw [hx i] at hxi
    exact ⟨by exact_mod_cast hxi.1, by exact_mod_cast hxi.2⟩

/-- If `A ⊆ realLatticeCube n ℓ`, then `hFoldSumset h A ⊆ realLatticeCube n (h * ℓ)`. -/
theorem hFoldSumset_subset_realLatticeCube {n ℓ : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ realLatticeCube n ℓ) :
    ∀ h : ℕ, hFoldSumset h A ⊆ realLatticeCube n (h * ℓ)
  | 0 => by simp
  | 1 => by simpa using hA
  | h + 2 => by
    intro y hy
    rw [hFoldSumset_succ_succ, Set.mem_add] at hy
    rcases hy with ⟨u, hu, v, hv, rfl⟩
    rcases (mem_realLatticeCube_iff.mp
      (hFoldSumset_subset_realLatticeCube hA (h + 1) hu)) with ⟨huIcc, xu, hxu⟩
    rcases (mem_realLatticeCube_iff.mp (hA hv)) with ⟨hvIcc, xv, hxv⟩
    rw [mem_realLatticeCube_iff]
    refine ⟨fun i => ?_, ⟨xu + xv, fun i => by simp [hxu i, hxv i]⟩⟩
    have h1 := huIcc i
    have h2 := hvIcc i
    have hmul : ((((h + 2) * ℓ : ℕ) : ℝ)) = (((h + 1) * ℓ : ℕ) : ℝ) + (ℓ : ℝ) := by
      push_cast
      ring
    simp only [Set.mem_Icc, Pi.add_apply] at h1 h2 ⊢
    rw [hmul]
    exact ⟨by linarith, by linarith⟩

/-- If `A ⊆ realLatticeCube n ℓ`, then `restrictedSumset h A ⊆ realLatticeCube n (h * ℓ)`. -/
theorem restrictedSumset_subset_realLatticeCube {n ℓ : ℕ} {A : Set (Fin n → ℝ)}
    (hA : A ⊆ realLatticeCube n ℓ) (h : ℕ) :
    restrictedSumset h A ⊆ realLatticeCube n (h * ℓ) :=
  (restrictedSumset_subset_hFoldSumset h A).trans (hFoldSumset_subset_realLatticeCube hA h)

/-- Nonnegativity and upper bound for `gAdicIntHom n g` on `latticeCubeFinset n ℓ` when `0 ≤ g`. -/
theorem gAdicIntHom_nonneg_and_le {n ℓ : ℕ} {g : ℤ} (hg : 0 ≤ g) {x : Fin n → ℤ}
    (hx : x ∈ latticeCubeFinset n ℓ) :
    0 ≤ gAdicIntHom n g x ∧ gAdicIntHom n g x ≤ ∑ i : Fin n, (ℓ : ℤ) * g ^ (i : ℕ) := by
  have hx' := mem_latticeCubeFinset_iff.mp hx
  rw [gAdicIntHom_apply]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hx' i).1 (pow_nonneg hg _),
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hx' i).2 (pow_nonneg hg _)⟩

/-- Image-element bounds for `A.image (gAdicIntHom n g)` when `A ⊆ latticeCubeFinset n ℓ` and
`0 ≤ g`. -/
theorem mem_image_gAdicIntHom_bounds {n ℓ : ℕ} {g : ℤ} (hg : 0 ≤ g)
    {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n ℓ) :
    ∀ z ∈ A.image (gAdicIntHom n g), 0 ≤ z ∧ z ≤ ∑ i : Fin n, (ℓ : ℤ) * g ^ (i : ℕ) := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  exact gAdicIntHom_nonneg_and_le hg (hA hx)

private theorem gAdicIntHom_succ_apply (n : ℕ) (g : ℤ) (x : Fin (n + 1) → ℤ) :
    gAdicIntHom (n + 1) g x = x 0 + g * gAdicIntHom n g (x ∘ Fin.succ) := by
  rw [gAdicIntHom_apply, Fin.sum_univ_succ, gAdicIntHom_apply, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Uniqueness of $g$-adic representation: for `(m : ℤ) < g`, `gAdicIntHom n g` is injective on
`latticeCubeFinset n m`. -/
theorem injOn_gAdicIntHom_latticeCube {n m : ℕ} {g : ℤ} (hg : (m : ℤ) < g) :
    Set.InjOn (gAdicIntHom n g) (latticeCubeFinset n m : Set (Fin n → ℤ)) := by
  induction n with
  | zero =>
    intro x _ y _ _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x hx y hy hxy
    have hx' := mem_latticeCubeFinset_iff.mp hx
    have hy' := mem_latticeCubeFinset_iff.mp hy
    rw [gAdicIntHom_succ_apply, gAdicIntHom_succ_apply] at hxy
    let u : ℤ := gAdicIntHom n g (x ∘ Fin.succ)
    let v : ℤ := gAdicIntHom n g (y ∘ Fin.succ)
    change x 0 + g * u = y 0 + g * v at hxy
    have hg0 : 0 ≤ g := by
      have : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      omega
    have hx0 := hx' 0
    have hy0 := hy' 0
    have huv : u = v := by
      rcases lt_trichotomy u v with hlt | heq | hgt
      · have hle : u + 1 ≤ v := hlt
        have hmul : g * (u + 1) ≤ g * v := mul_le_mul_of_nonneg_left hle hg0
        linarith
      · exact heq
      · have hle : v + 1 ≤ u := hgt
        have hmul : g * (v + 1) ≤ g * u := mul_le_mul_of_nonneg_left hle hg0
        linarith
    have hx0y0 : x 0 = y 0 := by
      rw [huv] at hxy
      linarith
    have hsucc : x ∘ Fin.succ = y ∘ Fin.succ := by
      refine ih ?_ ?_ huv
      · rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
        exact fun i => hx' i.succ
      · rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
        exact fun i => hy' i.succ
    ext i
    refine Fin.cases hx0y0 (fun j => ?_) i
    exact congr_fun hsucc j

/-- For `(m : ℤ) < g`, the real $g$-adic linear functional `gAdicLinearMap n (g : ℝ)` is injective
on `realLatticeCube n m`. -/
theorem injOn_gAdicLinearMap_realLatticeCube {n m : ℕ} {g : ℤ} (hg : (m : ℤ) < g) :
    Set.InjOn (gAdicLinearMap n (g : ℝ)) (realLatticeCube n m) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  simp only [← cast_gAdicIntHom, Int.cast_inj] at hxy
  rw [injOn_gAdicIntHom_latticeCube hg hx hy hxy]

/-- Sharpness of `(m : ℤ) < g`: at `g = m` (for `2 ≤ n` and `1 ≤ m`), the distinct cube points
`m e₀` and `e₁` in `latticeCubeFinset n m` have equal `gAdicIntHom n m` image. -/
theorem not_injOn_gAdicIntHom_latticeCube_self {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ Set.InjOn (gAdicIntHom n (m : ℤ)) (latticeCubeFinset n m : Set (Fin n → ℤ)) := by
  intro hinj
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x : Fin n → ℤ := Pi.single i₀ (m : ℤ)
  let y : Fin n → ℤ := Pi.single i₁ 1
  have hx : x ∈ (latticeCubeFinset n m : Set (Fin n → ℤ)) := by
    rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [x]
    · simp [x, hi]
  have hy : y ∈ (latticeCubeFinset n m : Set (Fin n → ℤ)) := by
    rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
    intro i
    by_cases hi : i = i₁
    · subst hi; simp [y]; omega
    · simp [y, hi]
  have heq : gAdicIntHom n (m : ℤ) x = gAdicIntHom n (m : ℤ) y := by
    rw [gAdicIntHom_apply, gAdicIntHom_apply]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₁]
    · simp [x, y, i₀, i₁]
    · intro i _ hi; simp [y, hi]
    · intro h; exact absurd (Finset.mem_univ i₁) h
    · intro i _ hi; simp [x, hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hxy : x = y := hinj hx hy heq
  have h0 : x i₀ = y i₀ := congr_fun hxy i₀
  have hne : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  simp only [x, y, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
  omega

/-- Linearity yields `φ_g(hA) = h φ_g(A)` for every subset `A ⊆ ℝⁿ`. -/
theorem image_gAdicLinearMap_hFoldSumset (n : ℕ) (g : ℝ) (h : ℕ) (A : Set (Fin n → ℝ)) :
    gAdicLinearMap n g '' hFoldSumset h A = hFoldSumset h (gAdicLinearMap n g '' A) :=
  image_hFoldSumset (gAdicLinearMap n g) h A

/-- Linearity and $g$-adic injectivity yield `φ_g(ĥA) = ĥ φ_g(A)` for every subset
`A ⊆ realLatticeCube n m` when `(m : ℤ) < g`. -/
theorem image_gAdicLinearMap_restrictedSumset {n m : ℕ} {g : ℤ} (h : ℕ)
    {A : Set (Fin n → ℝ)} (hA : A ⊆ realLatticeCube n m) (hg : (m : ℤ) < g) :
    gAdicLinearMap n (g : ℝ) '' restrictedSumset h A =
      restrictedSumset h (gAdicLinearMap n (g : ℝ) '' A) :=
  image_restrictedSumset_of_injOn (gAdicLinearMap n (g : ℝ)) h
    ((injOn_gAdicLinearMap_realLatticeCube hg).mono hA)

/-- `Finset` form of `φ_g(hA) = h φ_g(A)` on `ℤⁿ`. -/
theorem image_gAdicIntHom_nsmul (n : ℕ) (g : ℤ) (h : ℕ) (A : Finset (Fin n → ℤ)) :
    (h • A).image (gAdicIntHom n g) = h • (A.image (gAdicIntHom n g)) :=
  Finset.image_nsmul (gAdicIntHom n g) A h

/-- `Finset` form of `φ_g(ĥA) = ĥ φ_g(A)` for `A ⊆ latticeCubeFinset n m` and `(m : ℤ) < g`. -/
theorem image_gAdicIntHom_finsetRestrictedSumset {n m : ℕ} {g : ℤ} (h : ℕ)
    {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n m) (hg : (m : ℤ) < g) :
    (finsetRestrictedSumset h A).image (gAdicIntHom n g) =
      finsetRestrictedSumset h (A.image (gAdicIntHom n g)) := by
  cases h with
  | zero => simp
  | succ k =>
    apply Finset.coe_injective
    rw [Finset.coe_image, coe_finsetRestrictedSumset (Nat.succ_pos k),
      coe_finsetRestrictedSumset (Nat.succ_pos k), Finset.coe_image]
    exact image_restrictedSumset_of_injOn (gAdicIntHom n g) (k + 1)
      ((injOn_gAdicIntHom_latticeCube hg).mono (Finset.coe_subset.mpr hA))

/-- For `A ⊆ latticeCubeFinset n m` and `(m : ℤ) < g`, `gAdicIntHom n g` preserves `#A`. -/
theorem card_image_gAdicIntHom_of_subset_latticeCube {n m : ℕ} {g : ℤ}
    {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n m) (hg : (m : ℤ) < g) :
    #(A.image (gAdicIntHom n g)) = #A :=
  Finset.card_image_of_injOn ((injOn_gAdicIntHom_latticeCube hg).mono (Finset.coe_subset.mpr hA))

/-- For `A ⊆ latticeCubeFinset n ℓ` and `((h * ℓ : ℕ) : ℤ) < g`, `gAdicIntHom n g` preserves the
`h`-fold sumset cardinality `#(h • A)`. -/
theorem card_nsmul_image_gAdicIntHom {n h ℓ : ℕ} {g : ℤ}
    {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n ℓ) (hg : ((h * ℓ : ℕ) : ℤ) < g) :
    #(h • (A.image (gAdicIntHom n g))) = #(h • A) := by
  rw [← image_gAdicIntHom_nsmul]
  exact card_image_gAdicIntHom_of_subset_latticeCube (nsmul_subset_latticeCubeFinset hA h) hg

/-- For `A ⊆ latticeCubeFinset n ℓ` and `((h * ℓ : ℕ) : ℤ) < g`, `gAdicIntHom n g` preserves the
restricted `h`-fold sumset cardinality `#(finsetRestrictedSumset h A)`. -/
theorem card_finsetRestrictedSumset_image_gAdicIntHom {n h ℓ : ℕ} {g : ℤ}
    {A : Finset (Fin n → ℤ)} (hA : A ⊆ latticeCubeFinset n ℓ) (hg : ((h * ℓ : ℕ) : ℤ) < g) :
    #(finsetRestrictedSumset h (A.image (gAdicIntHom n g))) =
      #(finsetRestrictedSumset h A) := by
  cases h with
  | zero => simp
  | succ k =>
    have hsub : A ⊆ latticeCubeFinset n ((k + 1) * ℓ) :=
      hA.trans (latticeCubeFinset_mono (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos k)))
    rw [← image_gAdicIntHom_finsetRestrictedSumset (k + 1) hsub hg]
    exact card_image_gAdicIntHom_of_subset_latticeCube
      (finsetRestrictedSumset_subset_latticeCubeFinset hA (k + 1)) hg

private theorem multiset_sum_apply {n : ℕ} (u : Multiset (Fin n → ℤ)) (i : Fin n) :
    u.sum i = (u.map (fun x => x i)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem multiset_sum_mem_latticeCubeFinset {n h ℓ : ℕ} {u : Multiset (Fin n → ℤ)}
    (hu : ∀ ⦃x⦄, x ∈ u → x ∈ (latticeCubeFinset n ℓ : Set (Fin n → ℤ)))
    (hcard : Multiset.card u = h) :
    u.sum ∈ (latticeCubeFinset n (h * ℓ) : Set (Fin n → ℤ)) := by
  rw [Finset.mem_coe, mem_latticeCubeFinset_iff]
  intro i
  rw [multiset_sum_apply u i]
  have hmem : ∀ z ∈ u.map (fun x => x i), 0 ≤ z ∧ z ≤ (ℓ : ℤ) := by
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact mem_latticeCubeFinset_iff.mp (hu hx) i
  refine ⟨Multiset.sum_nonneg fun z hz => (hmem z hz).1, ?_⟩
  calc
    (u.map (fun x => x i)).sum ≤ Multiset.card (u.map (fun x => x i)) • (ℓ : ℤ) :=
      Multiset.sum_le_card_nsmul _ _ fun z hz => (hmem z hz).2
    _ = ((h * ℓ : ℕ) : ℤ) := by simp [hcard]

/-- When `1 ≤ h`, `A ⊆ latticeCubeFinset n ℓ`, and `((h * ℓ : ℕ) : ℤ) < g`, `gAdicIntHom n g` is
an additive `h`-Freiman isomorphism from `A` onto its image in `ℤ`. -/
theorem isAddFreimanIso_gAdicIntHom {n h ℓ : ℕ} {g : ℤ} (hh : 1 ≤ h)
    {A : Set (Fin n → ℤ)} (hA : A ⊆ (latticeCubeFinset n ℓ : Set (Fin n → ℤ)))
    (hg : ((h * ℓ : ℕ) : ℤ) < g) :
    IsAddFreimanIso h A (gAdicIntHom n g '' A) (gAdicIntHom n g) where
  bijOn := by
    have hℓg : (ℓ : ℤ) < g := by
      have hle : ℓ ≤ h * ℓ := Nat.le_mul_of_pos_left ℓ hh
      exact lt_of_le_of_lt (by exact_mod_cast hle) hg
    exact ((injOn_gAdicIntHom_latticeCube hℓg).mono hA).bijOn_image
  map_sum_eq_map_sum s t hsA htA hs ht := by
    rw [← map_multiset_sum, ← map_multiset_sum]
    have hs_mem := multiset_sum_mem_latticeCubeFinset (fun _ hx => hA (hsA hx)) hs
    have ht_mem := multiset_sum_mem_latticeCubeFinset (fun _ hx => hA (htA hx)) ht
    exact ⟨fun heq => injOn_gAdicIntHom_latticeCube hg hs_mem ht_mem heq,
      congr_arg (gAdicIntHom n g)⟩

private theorem multiset_sum_mem_realLatticeCube {n h ℓ : ℕ} {u : Multiset (Fin n → ℝ)}
    (hu : ∀ ⦃x⦄, x ∈ u → x ∈ realLatticeCube n ℓ) (hcard : Multiset.card u = h) :
    u.sum ∈ realLatticeCube n (h * ℓ) := by
  induction u using Multiset.induction_on generalizing h with
  | empty =>
    simp only [Multiset.card_zero] at hcard
    subst hcard
    rw [Multiset.sum_zero, zero_mul, mem_realLatticeCube_iff]
    exact ⟨fun _ => by simp, ⟨0, fun _ => by simp⟩⟩
  | cons a u' ih =>
    cases h with
    | zero => simp at hcard
    | succ k =>
      simp only [Multiset.card_cons, Nat.add_right_cancel_iff] at hcard
      have ha := mem_realLatticeCube_iff.mp (hu (Multiset.mem_cons_self a u'))
      have hu' := mem_realLatticeCube_iff.mp
        (ih (fun _ hx => hu (Multiset.mem_cons_of_mem hx)) hcard)
      rcases ha with ⟨haIcc, xa, hxa⟩
      rcases hu' with ⟨huIcc, xu, hxu⟩
      rw [Multiset.sum_cons, mem_realLatticeCube_iff]
      refine ⟨fun i => ?_, ⟨xa + xu, fun i => by simp [hxa i, hxu i]⟩⟩
      have h1 := haIcc i
      have h2 := huIcc i
      have hmul : (((k + 1) * ℓ : ℕ) : ℝ) = ((k * ℓ : ℕ) : ℝ) + (ℓ : ℝ) := by
        push_cast
        ring
      simp only [Set.mem_Icc, Pi.add_apply] at h1 h2 ⊢
      rw [hmul]
      exact ⟨by linarith, by linarith⟩

/-- Real counterpart: when `1 ≤ h`, `A ⊆ realLatticeCube n ℓ`, and `((h * ℓ : ℕ) : ℤ) < g`,
`gAdicLinearMap n (g : ℝ)` is an additive `h`-Freiman isomorphism from `A` onto its image in `ℝ`. -/
theorem isAddFreimanIso_gAdicLinearMap {n h ℓ : ℕ} {g : ℤ} (hh : 1 ≤ h)
    {A : Set (Fin n → ℝ)} (hA : A ⊆ realLatticeCube n ℓ) (hg : ((h * ℓ : ℕ) : ℤ) < g) :
    IsAddFreimanIso h A (gAdicLinearMap n (g : ℝ) '' A) (gAdicLinearMap n (g : ℝ)) where
  bijOn := by
    have hℓg : (ℓ : ℤ) < g := by
      have hle : ℓ ≤ h * ℓ := Nat.le_mul_of_pos_left ℓ hh
      exact lt_of_le_of_lt (by exact_mod_cast hle) hg
    exact ((injOn_gAdicLinearMap_realLatticeCube hℓg).mono hA).bijOn_image
  map_sum_eq_map_sum s t hsA htA hs ht := by
    rw [← map_multiset_sum, ← map_multiset_sum]
    have hs_mem := multiset_sum_mem_realLatticeCube (fun _ hx => hA (hsA hx)) hs
    have ht_mem := multiset_sum_mem_realLatticeCube (fun _ hx => hA (htA hx)) ht
    exact ⟨fun heq => injOn_gAdicLinearMap_realLatticeCube hg hs_mem ht_mem heq,
      congr_arg (gAdicLinearMap n (g : ℝ))⟩

/-- Shifting any finite subset `A₀` of `ℤⁿ` by its supremum coordinate absolute value places it
inside `latticeCubeFinset n (2 * M)`. -/
private theorem exists_vadd_subset_latticeCubeFinset (n : ℕ) (A₀ : Finset (Fin n → ℤ)) :
    ∃ (c : Fin n → ℤ) (ℓ : ℕ), c +ᵥ A₀ ⊆ latticeCubeFinset n ℓ := by
  let M : ℕ := A₀.sup (fun x => Finset.univ.sup (fun i => (x i).natAbs))
  refine ⟨fun _ => (M : ℤ), 2 * M, ?_⟩
  intro y hy
  rcases Finset.mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
  rw [mem_latticeCubeFinset_iff]
  intro i
  have hle_M : (x i).natAbs ≤ M :=
    le_trans (Finset.le_sup (f := fun j : Fin n => (x j).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun z : Fin n → ℤ => Finset.univ.sup (fun j => (z j).natAbs)) hx)
  have habs : |(x i)| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle_M
  rcases abs_le.mp habs with ⟨hlow, hhigh⟩
  simp only [vadd_eq_add, Pi.add_apply, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- Equality of ranges of $h$-fold sumset sizes for integers and $n$-dimensional lattice points
($n \ge 1$): $\mathcal{R}_{\mathbb{Z}}(h, k) = \mathcal{R}_{\mathbb{Z}^n}(h, k)$. -/
theorem sumsetSizeRange_int_eq_lattice {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    sumsetSizeRange ℤ h k = sumsetSizeRange (Fin n → ℤ) h k := by
  refine Set.Subset.antisymm (sumsetSizeRange_int_subset_lattice hn h k) ?_
  cases h with
  | zero =>
    rintro t ⟨S, _, _, rfl⟩
    rw [hFoldSumset_zero, Set.ncard_empty]
    obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq ℤ k
    exact ⟨(B : Set ℤ), B.finite_toSet, by rw [Set.ncard_coe_finset, hB], by simp⟩
  | succ m =>
    have hh : 1 ≤ m + 1 := Nat.succ_pos m
    intro t ht
    rcases (mem_sumsetSizeRange_iff_finset hh).mp ht with ⟨A₀, hcard₀, hsum₀⟩
    obtain ⟨c, ℓ, hcube⟩ := exists_vadd_subset_latticeCubeFinset n A₀
    let A : Finset (Fin n → ℤ) := c +ᵥ A₀
    let g : ℤ := (((m + 1) * ℓ + 1 : ℕ) : ℤ)
    have hg : (((m + 1) * ℓ : ℕ) : ℤ) < g := by simp [g]
    have hℓg : (ℓ : ℤ) < g := by
      have hle : ℓ ≤ (m + 1) * ℓ := Nat.le_mul_of_pos_left ℓ hh
      exact lt_of_le_of_lt (by exact_mod_cast hle) hg
    have hcardA : #A = k := by
      have hinj : Function.Injective (fun x : Fin n → ℤ => c +ᵥ x) := add_right_injective c
      rw [← Set.ncard_coe_finset, Finset.coe_vadd_finset, ← Set.image_vadd,
        Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hcard₀]
    refine (mem_sumsetSizeRange_iff_finset hh).mpr ⟨A.image (gAdicIntHom n g), ?_, ?_⟩
    · rw [card_image_gAdicIntHom_of_subset_latticeCube hcube hℓg, hcardA]
    · rw [card_nsmul_image_gAdicIntHom hcube hg, ← ncard_hFoldSumset_coe hh A,
        Finset.coe_vadd_finset, ncard_hFoldSumset_vadd, ncard_hFoldSumset_coe hh A₀, hsum₀]

/-- Equality of ranges of restricted $h$-fold sumset sizes for integers and $n$-dimensional
lattice points ($n \ge 1$):
$\widehat{\mathcal{R}}_{\mathbb{Z}}(h, k) = \widehat{\mathcal{R}}_{\mathbb{Z}^n}(h, k)$. -/
theorem restrictedSumsetSizeRange_int_eq_lattice {n : ℕ} (hn : 1 ≤ n) (h k : ℕ) :
    restrictedSumsetSizeRange ℤ h k = restrictedSumsetSizeRange (Fin n → ℤ) h k := by
  refine Set.Subset.antisymm (restrictedSumsetSizeRange_int_subset_lattice hn h k) ?_
  cases h with
  | zero =>
    rintro t ⟨S, _, _, rfl⟩
    rw [restrictedSumset_zero, Set.ncard_empty]
    obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq ℤ k
    exact ⟨(B : Set ℤ), B.finite_toSet, by rw [Set.ncard_coe_finset, hB], by simp⟩
  | succ m =>
    have hh : 1 ≤ m + 1 := Nat.succ_pos m
    intro t ht
    rcases (mem_restrictedSumsetSizeRange_iff_finset hh).mp ht with ⟨A₀, hcard₀, hsum₀⟩
    obtain ⟨c, ℓ, hcube⟩ := exists_vadd_subset_latticeCubeFinset n A₀
    let A : Finset (Fin n → ℤ) := c +ᵥ A₀
    let g : ℤ := (((m + 1) * ℓ + 1 : ℕ) : ℤ)
    have hg : (((m + 1) * ℓ : ℕ) : ℤ) < g := by simp [g]
    have hℓg : (ℓ : ℤ) < g := by
      have hle : ℓ ≤ (m + 1) * ℓ := Nat.le_mul_of_pos_left ℓ hh
      exact lt_of_le_of_lt (by exact_mod_cast hle) hg
    have hcardA : #A = k := by
      have hinj : Function.Injective (fun x : Fin n → ℤ => c +ᵥ x) := add_right_injective c
      rw [← Set.ncard_coe_finset, Finset.coe_vadd_finset, ← Set.image_vadd,
        Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hcard₀]
    refine (mem_restrictedSumsetSizeRange_iff_finset hh).mpr
      ⟨A.image (gAdicIntHom n g), ?_, ?_⟩
    · rw [card_image_gAdicIntHom_of_subset_latticeCube hcube hℓg, hcardA]
    · rw [card_finsetRestrictedSumset_image_gAdicIntHom hcube hg,
        ← ncard_restrictedSumset_coe hh A, Finset.coe_vadd_finset,
        ncard_restrictedSumset_vadd, ncard_restrictedSumset_coe hh A₀, hsum₀]

end GAdic

end Papers.arxiv_2607_20571
