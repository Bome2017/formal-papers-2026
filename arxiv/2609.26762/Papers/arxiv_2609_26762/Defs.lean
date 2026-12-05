module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.Combinatorics.EnhancedHypercube.Basic
public import PaperLib.Combinatorics.SimpleGraph.TorusGraph
public import PaperLib.Combinatorics.SignedPermutation.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import PaperLib.Combinatorics.Design.MagicSquare.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Magic-Faced Hypercubes and Most-Perfect Order-4 Hypercubes

Core definitions, canonical graph constructions, coordinate parameterizations, symmetry groups,
and basic API lemmas for Manjul Bhargava's paper *The existence and uniqueness of magic-faced
hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
(`arXiv:2609.26762v2`), proved under standard Lean axioms.

## Main definitions

* `flipBit`, `antipode`, `vertexSupport`, `vertexOfSubset`: vertex operations on `Fin n → Bool`.
* `IsFaceMagicWith`, `IsFaceMagic`, `faceMagicSubmodule`, `faceMagicZeroSubmodule`,
  `IsMagicFaced`, `IsAssociativeWith`, `IsAssociative`: face-magic and associative hypercubes.
* `coordHypercube`: Bhargava's coordinate parameterization $A(a_\emptyset, b_0, \dots, b_n)$.
* `foldedHypercubeGraph`, `hierarchicalFoldedHypercubeGraph`: $FQ_n$ and $H_j FQ_n$.
* `IsFourCycle`, `IsGraphFaceMagicWith`, `IsGraphMagicFaced`, `GraphEmbedding`: graph-theoretic
  formulation.
* `FoldedAutGroup`, `HierarchicalAutGroup`: the symmetry groups $C_2^n \rtimes S_{n+1}$ and
  $(C_2^{n-1} \rtimes S_n) \times C_2$.
* `torusGridGraph`, `grayCode`, `torusToHypercubeIso`: the toroidal grid $C_4^m$ and the
  exceptional graph isomorphism $C_4^m \cong Q_{2m}$.
* `IsOrder4MagicWith`, `IsOrder4CompactWith`, `IsOrder4PanRAgonalWith`,
  `IsOrder4PandiagonalWith`, `IsOrder4CompleteWith`, `IsOrder4MostPerfectWith`,
  `IsOrder4Compact`, `IsOrder4MostPerfect`, `khajurahoSquare`, `khajurahoMatrix`:
  compact, pandiagonal, complete, and most-perfect magic hypercubes of order $4$.
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators

/-! ### Vertex operations on the $n$-dimensional hypercube `Fin n → Bool` -/

/-- Flip the `i`-th coordinate of a hypercube vertex `x : Fin n → Bool`. -/
def flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- The antipodal vertex of `x : Fin n → Bool`, obtained by flipping all `n` coordinates
(canonical `SimpleGraph.cubeAntipode`). -/
abbrev antipode {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  SimpleGraph.cubeAntipode x

/-- The subset of coordinates of `x : Fin n → Bool` that equal `true`. -/
def vertexSupport {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

/-- The indicator vertex in `Fin n → Bool` of a subset `S : Finset (Fin n)`. -/
def vertexOfSubset {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

@[simp]
theorem flipBit_apply_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipBit i x i = !x i := by
  simp [flipBit]

@[simp]
theorem flipBit_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Fin n → Bool) :
    flipBit i x j = x j := by
  simp [flipBit, h]

@[simp]
theorem flipBit_flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipBit i (flipBit i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem flipBit_comm {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; simp
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

theorem flipBit_ne_self {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipBit i x ≠ x := by
  intro h
  have := congrFun h i
  simp at this

theorem flipBit_injective {n : ℕ} (i : Fin n) :
    Function.Injective (flipBit i : (Fin n → Bool) → (Fin n → Bool)) :=
  Function.LeftInverse.injective (flipBit_flipBit i)

@[simp]
theorem antipode_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    antipode x i = !x i :=
  SimpleGraph.cubeAntipode_apply x i

theorem antipode_antipode {n : ℕ} (x : Fin n → Bool) :
    antipode (antipode x) = x :=
  SimpleGraph.cubeAntipode_cubeAntipode x

theorem antipode_flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    antipode (flipBit i x) = flipBit i (antipode x) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem antipode_ne_self {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    antipode x ≠ x :=
  SimpleGraph.cubeAntipode_ne hn x

@[simp]
theorem mem_vertexSupport {n : ℕ} {x : Fin n → Bool} {i : Fin n} :
    i ∈ vertexSupport x ↔ x i = true := by
  simp [vertexSupport]

@[simp]
theorem vertexOfSubset_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    vertexOfSubset S i = decide (i ∈ S) := by
  rfl

@[simp]
theorem vertexSupport_vertexOfSubset {n : ℕ} (S : Finset (Fin n)) :
    vertexSupport (vertexOfSubset S) = S := by
  ext i; simp

@[simp]
theorem vertexOfSubset_vertexSupport {n : ℕ} (x : Fin n → Bool) :
    vertexOfSubset (vertexSupport x) = x := by
  funext i; simp

/-- Equivalence between vertices `Fin n → Bool` and subsets `Finset (Fin n)`. -/
def vertexEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := vertexSupport
  invFun := vertexOfSubset
  left_inv := vertexOfSubset_vertexSupport
  right_inv := vertexSupport_vertexOfSubset

@[simp]
theorem vertexEquivFinset_apply {n : ℕ} (x : Fin n → Bool) :
    vertexEquivFinset n x = vertexSupport x := by
  rfl

@[simp]
theorem vertexEquivFinset_symm_apply {n : ℕ} (S : Finset (Fin n)) :
    (vertexEquivFinset n).symm S = vertexOfSubset S := by
  rfl

@[simp]
theorem vertexSupport_const_false {n : ℕ} :
    vertexSupport (fun _ : Fin n ↦ false) = ∅ := by
  ext i; simp

@[simp]
theorem vertexOfSubset_empty {n : ℕ} :
    vertexOfSubset (∅ : Finset (Fin n)) = fun _ ↦ false := by
  funext i; simp

theorem vertexSupport_flipBit_of_false {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = false) :
    vertexSupport (flipBit i x) = insert i (vertexSupport x) := by
  ext j
  by_cases h : j = i
  · subst h; simp [hx]
  · simp [h]

theorem vertexSupport_flipBit_of_true {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = true) :
    vertexSupport (flipBit i x) = (vertexSupport x).erase i := by
  ext j
  by_cases h : j = i
  · subst h; simp [hx]
  · simp [h]

theorem vertexOfSubset_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    vertexOfSubset (insert i S) = flipBit i (vertexOfSubset S) := by
  apply (vertexEquivFinset n).injective
  simp [vertexSupport_flipBit_of_false (show vertexOfSubset S i = false by simp [hi])]

theorem vertexSupport_antipode {n : ℕ} (x : Fin n → Bool) :
    vertexSupport (antipode x) = (vertexSupport x)ᶜ := by
  ext i; simp

theorem card_vertexSupport_antipode {n : ℕ} (x : Fin n → Bool) :
    (vertexSupport (antipode x)).card = n - (vertexSupport x).card := by
  rw [vertexSupport_antipode, Finset.card_compl, Fintype.card_fin]

theorem hypercubeGraph_adj_iff_flipBit {n : ℕ} {x y : Fin n → Bool} :
    (SimpleGraph.hypercubeGraph n).Adj x y ↔ ∃ i : Fin n, y = flipBit i x := by
  rw [SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨i, hne, hrest⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases h : j = i
    · subst h
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp [h, (hrest j h).symm]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hj ↦ (flipBit_apply_ne hj x).symm⟩
    cases hx : x i <;> simp [hx]

/-! ### Face-magic, magic-faced, and associative hypercubes -/

/-- A hypercube `A : (Fin n → Bool) → R` is *face-magic* with magic constant `C` if every
$2 \times 2$ square face sums to `C`. -/
def IsFaceMagicWith {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (C : R) : Prop :=
  ∀ (x : Fin n → Bool) (i j : Fin n), i ≠ j →
    A x + A (flipBit i x) + A (flipBit j x) + A (flipBit i (flipBit j x)) = C

theorem isFaceMagicWith_def {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (C : R) :
    IsFaceMagicWith A C =
      (∀ (x : Fin n → Bool) (i j : Fin n), i ≠ j →
        A x + A (flipBit i x) + A (flipBit j x) + A (flipBit i (flipBit j x)) = C) := by
  rfl

theorem isFaceMagicWith_iff {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (C : R) :
    IsFaceMagicWith A C ↔
      ∀ (x : Fin n → Bool) (i j : Fin n), i ≠ j →
        A x + A (flipBit i x) + A (flipBit j x) + A (flipBit i (flipBit j x)) = C := by
  rfl

/-- Equivalent subset formulation of the face-magic condition: every face
`{S, S ∪ {i}, S ∪ {j}, S ∪ {i, j}}` with `i ≠ j` and `i, j ∉ S` sums to `C`. -/
theorem isFaceMagicWith_iff_subset {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (C : R) :
    IsFaceMagicWith A C ↔
      ∀ (S : Finset (Fin n)) (i j : Fin n), i ≠ j → i ∉ S → j ∉ S →
        A (vertexOfSubset S) + A (vertexOfSubset (insert i S)) +
          A (vertexOfSubset (insert j S)) +
          A (vertexOfSubset (insert i (insert j S))) = C := by
  constructor
  · intro h S i j hij hi hj
    have h1 : vertexOfSubset (insert i S) = flipBit i (vertexOfSubset S) :=
      vertexOfSubset_insert hi
    have h2 : vertexOfSubset (insert j S) = flipBit j (vertexOfSubset S) :=
      vertexOfSubset_insert hj
    have h3 : vertexOfSubset (insert i (insert j S)) =
        flipBit i (flipBit j (vertexOfSubset S)) := by
      rw [vertexOfSubset_insert (by simp [hij, hi]), h2]
    rw [h1, h2, h3]
    exact h (vertexOfSubset S) i j hij
  · intro h x i j hij
    let S : Finset (Fin n) := ((vertexSupport x).erase i).erase j
    have hiS : i ∉ S := by simp [S, hij]
    have hjS : j ∉ S := by simp [S]
    have hS := h S i j hij hiS hjS
    let y := vertexOfSubset S
    have h1 : vertexOfSubset (insert i S) = flipBit i y := vertexOfSubset_insert hiS
    have h2 : vertexOfSubset (insert j S) = flipBit j y := vertexOfSubset_insert hjS
    have h3 : vertexOfSubset (insert i (insert j S)) = flipBit i (flipBit j y) := by
      rw [vertexOfSubset_insert (by simp [hij, hiS]), h2]
    rw [h1, h2, h3] at hS
    have hy_other : ∀ k, k ≠ i → k ≠ j → y k = x k := by
      intro k hki hkj
      change decide (k ∈ S) = x k
      simp [S, hki, hkj]
    cases hxi : x i <;> cases hxj : x j
    · have hxy : x = y := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [y, hiS, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [y, hjS, hxj]
          · exact (hy_other k hki hkj).symm
      simpa [hxy] using hS
    · have hxy : x = flipBit j y := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [y, hiS, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [y, hjS, hxj]
          · simp [hkj, (hy_other k hki hkj).symm]
      rw [hxy, flipBit_flipBit]
      have : A (flipBit j y) + A (flipBit i (flipBit j y)) + A y + A (flipBit i y) =
          A y + A (flipBit i y) + A (flipBit j y) + A (flipBit i (flipBit j y)) := by ac_rfl
      rw [this]; exact hS
    · have hxy : x = flipBit i y := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [y, hiS, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [y, hjS, hij.symm, hxj]
          · simp [hki, (hy_other k hki hkj).symm]
      rw [hxy, flipBit_flipBit, flipBit_comm j i, flipBit_flipBit]
      have : A (flipBit i y) + A y + A (flipBit i (flipBit j y)) + A (flipBit j y) =
          A y + A (flipBit i y) + A (flipBit j y) + A (flipBit i (flipBit j y)) := by ac_rfl
      rw [this]; exact hS
    · have hxy : x = flipBit i (flipBit j y) := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [y, hiS, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [y, hjS, hij.symm, hxj]
          · simp [hki, hkj, (hy_other k hki hkj).symm]
      rw [hxy, flipBit_flipBit]
      have hji : flipBit j (flipBit i (flipBit j y)) = flipBit i y := by
        rw [flipBit_comm j i, flipBit_flipBit]
      rw [hji, flipBit_flipBit]
      have : A (flipBit i (flipBit j y)) + A (flipBit j y) + A (flipBit i y) + A y =
          A y + A (flipBit i y) + A (flipBit j y) + A (flipBit i (flipBit j y)) := by ac_rfl
      rw [this]; exact hS

/-- A hypercube `A` is *face-magic* if there exists a constant `C` such that every $2 \times 2$
square face of `A` sums to `C`. -/
def IsFaceMagic {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) : Prop :=
  ∃ C, IsFaceMagicWith A C

theorem isFaceMagic_def {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) :
    IsFaceMagic A = (∃ C, IsFaceMagicWith A C) := by
  rfl

theorem isFaceMagic_iff {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) :
    IsFaceMagic A ↔ ∃ C, IsFaceMagicWith A C := by
  rfl

/-- The $F$-vector subspace $U_n(F) \subseteq V_n(F)$ of face-magic hypercubes over `F`. -/
def faceMagicSubmodule (n : ℕ) (F : Type*) [Semiring F] :
    Submodule F ((Fin n → Bool) → F) where
  carrier := {A | IsFaceMagic A}
  zero_mem' := ⟨0, fun _ _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro A B ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨C₁ + C₂, fun x i j hij ↦ ?_⟩
    simp only [Pi.add_apply]
    have hsum :
        (A x + B x) + (A (flipBit i x) + B (flipBit i x)) +
            (A (flipBit j x) + B (flipBit j x)) +
            (A (flipBit i (flipBit j x)) + B (flipBit i (flipBit j x))) =
          (A x + A (flipBit i x) + A (flipBit j x) + A (flipBit i (flipBit j x))) +
            (B x + B (flipBit i x) + B (flipBit j x) + B (flipBit i (flipBit j x))) := by
      ac_rfl
    rw [hsum, h₁ x i j hij, h₂ x i j hij]
  smul_mem' := by
    rintro c A ⟨C, h⟩
    refine ⟨c * C, fun x i j hij ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← h x i j hij, mul_add, mul_add, mul_add]

@[simp]
theorem mem_faceMagicSubmodule {n : ℕ} {F : Type*} [Semiring F]
    {A : (Fin n → Bool) → F} :
    A ∈ faceMagicSubmodule n F ↔ IsFaceMagic A := by
  rfl

/-- The subspace $U_n^0(F) \subseteq U_n(F)$ of face-magic hypercubes with $a_\emptyset = 0$. -/
def faceMagicZeroSubmodule (n : ℕ) (F : Type*) [Semiring F] :
    Submodule F ((Fin n → Bool) → F) where
  carrier := {A | IsFaceMagic A ∧ A (fun _ ↦ false) = 0}
  zero_mem' := ⟨⟨0, fun _ _ _ _ ↦ by simp⟩, rfl⟩
  add_mem' := by
    rintro A B ⟨hA, hA0⟩ ⟨hB, hB0⟩
    exact ⟨(faceMagicSubmodule n F).add_mem hA hB, by simp [hA0, hB0]⟩
  smul_mem' := by
    rintro c A ⟨hA, hA0⟩
    exact ⟨(faceMagicSubmodule n F).smul_mem c hA, by simp [hA0]⟩

@[simp]
theorem mem_faceMagicZeroSubmodule {n : ℕ} {F : Type*} [Semiring F]
    {A : (Fin n → Bool) → F} :
    A ∈ faceMagicZeroSubmodule n F ↔ IsFaceMagic A ∧ A (fun _ ↦ false) = 0 := by
  rfl

/-- A *magic-faced hypercube* of dimension `n` is an arrangement of the consecutive integers
`1, ..., 2^n` on `Fin n → Bool` such that every $2 \times 2$ face has the same magic sum. -/
def IsMagicFaced {n : ℕ} (A : (Fin n → Bool) → ℕ) : Prop :=
  IsFaceMagic A ∧ Set.BijOn A Set.univ (Set.Icc 1 (2 ^ n))

theorem isMagicFaced_def {n : ℕ} (A : (Fin n → Bool) → ℕ) :
    IsMagicFaced A = (IsFaceMagic A ∧ Set.BijOn A Set.univ (Set.Icc 1 (2 ^ n))) := by
  rfl

theorem isMagicFaced_iff {n : ℕ} (A : (Fin n → Bool) → ℕ) :
    IsMagicFaced A ↔ IsFaceMagic A ∧ Set.BijOn A Set.univ (Set.Icc 1 (2 ^ n)) := by
  rfl

/-- A hypercube `A` is *associative* with antipodal sum `D` if every antipodal pair sums to `D`. -/
def IsAssociativeWith {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (D : R) : Prop :=
  ∀ x : Fin n → Bool, A x + A (antipode x) = D

theorem isAssociativeWith_def {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (D : R) :
    IsAssociativeWith A D = (∀ x : Fin n → Bool, A x + A (antipode x) = D) := by
  rfl

theorem isAssociativeWith_iff {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin n → Bool) → R) (D : R) :
    IsAssociativeWith A D ↔ ∀ x : Fin n → Bool, A x + A (antipode x) = D := by
  rfl

/-- A hypercube `A` is *associative* if all antipodal pairs have the same sum. -/
def IsAssociative {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) : Prop :=
  ∃ D, IsAssociativeWith A D

theorem isAssociative_def {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) :
    IsAssociative A = (∃ D, IsAssociativeWith A D) := by
  rfl

theorem isAssociative_iff {n : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin n → Bool) → R) :
    IsAssociative A ↔ ∃ D, IsAssociativeWith A D := by
  rfl

/-! ### Bhargava's coordinate parameterization $A(a_\emptyset, b_0, \dots, b_n)$ -/

/-- Bhargava's coordinate hypercube $A(a_\emptyset, b_0, \dots, b_n)$ from Theorem
`thm:coordinates`: `a_S = a₀ + ∑_{i ∈ S} b_{i+1}` for `|S|` even, and
`a_S = a₀ + b_0 + ∑_{i ∉ S} b_{i+1}` for `|S|` odd. -/
def coordHypercube {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) : (Fin n → Bool) → R :=
  fun x ↦
    if Even (vertexSupport x).card then
      a₀ + ∑ i ∈ vertexSupport x, b i.succ
    else
      a₀ + b 0 + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ

theorem coordHypercube_apply_even {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) {x : Fin n → Bool} (hx : Even (vertexSupport x).card) :
    coordHypercube a₀ b x = a₀ + ∑ i ∈ vertexSupport x, b i.succ := by
  simp [coordHypercube, hx]

theorem coordHypercube_apply_odd {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) {x : Fin n → Bool} (hx : ¬ Even (vertexSupport x).card) :
    coordHypercube a₀ b x = a₀ + b 0 + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ := by
  simp [coordHypercube, hx]

@[simp]
theorem coordHypercube_const_false {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) :
    coordHypercube a₀ b (fun _ ↦ false) = a₀ := by
  simp [coordHypercube]

/-- For even `n`, the subset of `Fin (n + 1)` summed in `coordHypercube a₀ b x`. -/
def evenCoordSubset {n : ℕ} (x : Fin n → Bool) : Finset (Fin (n + 1)) :=
  if Even (vertexSupport x).card then
    (vertexSupport x).map (Fin.succEmb n)
  else
    insert 0 ((vertexSupport x)ᶜ.map (Fin.succEmb n))

theorem even_card_evenCoordSubset {n : ℕ} (hn : Even n) (x : Fin n → Bool) :
    Even (evenCoordSubset x).card := by
  unfold evenCoordSubset
  split_ifs with h
  · simpa using h
  · have h0 : (0 : Fin (n + 1)) ∉ (vertexSupport x)ᶜ.map (Fin.succEmb n) := by simp
    rw [Finset.card_insert_of_notMem h0, Finset.card_map, Finset.card_compl, Fintype.card_fin]
    have hle : (vertexSupport x).card ≤ n := by
      simpa using Finset.card_le_univ (vertexSupport x)
    have hodd : Odd (vertexSupport x).card := Nat.not_even_iff_odd.mp h
    rcases hn with ⟨m, rfl⟩
    rcases hodd with ⟨k, hk⟩
    refine ⟨m - k, ?_⟩
    omega

theorem coordHypercube_eq_evenCoordSubset {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b x = a₀ + ∑ k ∈ evenCoordSubset x, b k := by
  unfold coordHypercube evenCoordSubset
  split_ifs with h
  · simp
  · have h0 : (0 : Fin (n + 1)) ∉ (vertexSupport x)ᶜ.map (Fin.succEmb n) := by simp
    rw [Finset.sum_insert h0, Finset.sum_map]
    simp [add_assoc]

/-! ### Folded and hierarchical folded hypercube graphs -/

/-- The folded hypercube graph $FQ_n$ on `Fin n → Bool`: canonical
`SimpleGraph.enhancedHypercubeGraph n 1`, i.e., `hypercubeGraph n` augmented with antipodal edges
(when `n ≥ 1`). -/
abbrev foldedHypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.enhancedHypercubeGraph n 1

theorem foldedHypercubeGraph_adj {n : ℕ} {x y : Fin n → Bool} :
    (foldedHypercubeGraph n).Adj x y ↔
      (SimpleGraph.hypercubeGraph n).Adj x y ∨ (x ≠ y ∧ y = antipode x) := by
  rw [SimpleGraph.enhancedHypercubeGraph_adj, SimpleGraph.isKComplementaryEdge_iff,
    SimpleGraph.kComplementaryFlip_one_eq_cubeAntipode]

theorem hypercubeGraph_le_foldedHypercubeGraph (n : ℕ) :
    SimpleGraph.hypercubeGraph n ≤ foldedHypercubeGraph n :=
  SimpleGraph.hypercubeGraph_le_enhancedHypercubeGraph n 1

/-- The hierarchical folded hypercube graph $H_j FQ_n$ on `Fin n → Bool`, obtained from $Q_n$ by
joining pairs of antipodal vertices within each of the two $Q_{n-1}$ slices fixed by
coordinate `j`. -/
def hierarchicalFoldedHypercubeGraph (n : ℕ) (j : Fin n) : SimpleGraph (Fin n → Bool) where
  Adj x y :=
    (SimpleGraph.hypercubeGraph n).Adj x y ∨
      (x ≠ y ∧ x j = y j ∧ ∀ k, k ≠ j → y k = !x k)
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hne, hj, hrest⟩
    · exact Or.inl h.symm
    · refine Or.inr ⟨hne.symm, hj.symm, fun k hk ↦ ?_⟩
      rw [hrest k hk, Bool.not_not]⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, _⟩
    · exact (SimpleGraph.hypercubeGraph n).loopless.irrefl x h
    · exact hne rfl⟩

theorem hierarchicalFoldedHypercubeGraph_adj {n : ℕ} {j : Fin n} {x y : Fin n → Bool} :
    (hierarchicalFoldedHypercubeGraph n j).Adj x y ↔
      (SimpleGraph.hypercubeGraph n).Adj x y ∨
        (x ≠ y ∧ x j = y j ∧ ∀ k, k ≠ j → y k = !x k) := by
  rfl

theorem hypercubeGraph_le_hierarchicalFoldedHypercubeGraph (n : ℕ) (j : Fin n) :
    SimpleGraph.hypercubeGraph n ≤ hierarchicalFoldedHypercubeGraph n j :=
  fun _ _ h ↦ Or.inl h

/-! ### Graph 4-cycles, graph face-magic labelings, and graph embeddings -/

/-- A 4-tuple of pairwise distinct vertices forming a 4-cycle in a simple graph `G`. -/
def IsFourCycle {V : Type*} (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) : Prop :=
  v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀

theorem isFourCycle_def {V : Type*} (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) :
    IsFourCycle G v₀ v₁ v₂ v₃ =
      (v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀) := by
  rfl

theorem isFourCycle_iff {V : Type*} (G : SimpleGraph V) (v₀ v₁ v₂ v₃ : V) :
    IsFourCycle G v₀ v₁ v₂ v₃ ↔
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ := by
  rfl

/-- A vertex labeling `A : V → R` of a simple graph `G` is *face-magic with constant `C`* if the
labels of every 4-cycle in `G` sum to `C`. -/
def IsGraphFaceMagicWith {V R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (A : V → R) (C : R) : Prop :=
  ∀ v₀ v₁ v₂ v₃ : V, IsFourCycle G v₀ v₁ v₂ v₃ → A v₀ + A v₁ + A v₂ + A v₃ = C

theorem isGraphFaceMagicWith_iff {V R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (A : V → R) (C : R) :
    IsGraphFaceMagicWith G A C ↔
      ∀ v₀ v₁ v₂ v₃ : V, IsFourCycle G v₀ v₁ v₂ v₃ → A v₀ + A v₁ + A v₂ + A v₃ = C := by
  rfl

/-- A vertex labeling `A : V → R` of `G` is *face-magic* if all 4-cycles have the same sum. -/
def IsGraphFaceMagic {V R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (A : V → R) : Prop :=
  ∃ C, IsGraphFaceMagicWith G A C

theorem isGraphFaceMagic_iff {V R : Type*} [AddCommMonoid R]
    (G : SimpleGraph V) (A : V → R) :
    IsGraphFaceMagic G A ↔ ∃ C, IsGraphFaceMagicWith G A C := by
  rfl

/-- A *magic-faced* labeling of a finite simple graph `G` with `1, ..., |V|`. -/
def IsGraphMagicFaced {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : V → ℕ) : Prop :=
  IsGraphFaceMagic G A ∧ Set.BijOn A Set.univ (Set.Icc 1 (Fintype.card V))

theorem isGraphMagicFaced_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : V → ℕ) :
    IsGraphMagicFaced G A ↔
      IsGraphFaceMagic G A ∧ Set.BijOn A Set.univ (Set.Icc 1 (Fintype.card V)) := by
  rfl

/-- An injective graph homomorphism $\phi : G \hookrightarrow H$ (spanning/subgraph embedding,
not necessarily induced). -/
abbrev GraphEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :=
  { f : G →g H // Function.Injective f }

/-! ### Symmetry groups $C_2^n \rtimes S_{n+1}$ and $(C_2^{n-1} \rtimes S_n) \times C_2$ -/

/-- Lift a vector `u : Fin n → ZMod 2` to `Fin (n + 1) → ZMod 2` with `0`-th coordinate `0`. -/
def liftZMod2 {n : ℕ} (u : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Fin.cases 0 u

@[simp]
theorem liftZMod2_zero {n : ℕ} (u : Fin n → ZMod 2) :
    liftZMod2 u 0 = 0 := by
  rfl

@[simp]
theorem liftZMod2_succ {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) :
    liftZMod2 u i.succ = u i := by
  rfl

theorem liftZMod2_add {n : ℕ} (u v : Fin n → ZMod 2) (k : Fin (n + 1)) :
    liftZMod2 (u + v) k = liftZMod2 u k + liftZMod2 v k := by
  refine Fin.cases ?_ ?_ k <;> simp

/-- Action of a permutation `σ : Equiv.Perm (Fin (n + 1))` on `Fin n → ZMod 2` via the
identification `Fin n → ZMod 2 ≃ (Fin (n + 1) → ZMod 2) / ⟨1⟩`. -/
def permActZMod2 {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (u : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  fun i ↦ liftZMod2 u (σ.symm i.succ) - liftZMod2 u (σ.symm 0)

theorem permActZMod2_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (u : Fin n → ZMod 2)
    (i : Fin n) :
    permActZMod2 σ u i = liftZMod2 u (σ.symm i.succ) - liftZMod2 u (σ.symm 0) := by
  rfl

theorem permActZMod2_add {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (u v : Fin n → ZMod 2) :
    permActZMod2 σ (u + v) = permActZMod2 σ u + permActZMod2 σ v := by
  funext i
  simp only [permActZMod2, Pi.add_apply, liftZMod2_add]
  ring

theorem permActZMod2_one {n : ℕ} (u : Fin n → ZMod 2) :
    permActZMod2 (1 : Equiv.Perm (Fin (n + 1))) u = u := by
  funext i
  change liftZMod2 u i.succ - liftZMod2 u 0 = u i
  simp

theorem liftZMod2_permActZMod2 {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (u : Fin n → ZMod 2) (k : Fin (n + 1)) :
    liftZMod2 (permActZMod2 σ u) k = liftZMod2 u (σ.symm k) - liftZMod2 u (σ.symm 0) := by
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i; rfl

theorem permActZMod2_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) (u : Fin n → ZMod 2) :
    permActZMod2 (σ * τ) u = permActZMod2 σ (permActZMod2 τ u) := by
  funext i
  simp only [permActZMod2, liftZMod2_permActZMod2, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  change liftZMod2 u (τ.symm (σ.symm i.succ)) - liftZMod2 u (τ.symm (σ.symm 0)) =
    liftZMod2 u (τ.symm (σ.symm i.succ)) - liftZMod2 u (τ.symm 0) -
      (liftZMod2 u (τ.symm (σ.symm 0)) - liftZMod2 u (τ.symm 0))
  ring

/-- The group homomorphism $S_{n+1} \to \mathrm{Aut}(C_2^n)$ defining the semidirect product
$C_2^n \rtimes S_{n+1} \cong \mathrm{Aut}(FQ_n)$. -/
def foldedActHom (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) →* MulAut (Multiplicative (Fin n → ZMod 2)) where
  toFun σ :=
    { toFun := fun u ↦ Multiplicative.ofAdd (permActZMod2 σ (Multiplicative.toAdd u))
      invFun := fun u ↦ Multiplicative.ofAdd (permActZMod2 σ⁻¹ (Multiplicative.toAdd u))
      left_inv := fun u ↦ by
        simp [← permActZMod2_mul, permActZMod2_one]
      right_inv := fun u ↦ by
        simp [← permActZMod2_mul, permActZMod2_one]
      map_mul' := fun u v ↦ by
        change Multiplicative.ofAdd (permActZMod2 σ (Multiplicative.toAdd u +
          Multiplicative.toAdd v)) = _
        rw [permActZMod2_add]
        rfl }
  map_one' := by
    ext u
    simp [permActZMod2_one]
  map_mul' σ τ := by
    ext u
    simp [permActZMod2_mul]

@[simp]
theorem foldedActHom_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (u : Multiplicative (Fin n → ZMod 2)) :
    foldedActHom n σ u = Multiplicative.ofAdd (permActZMod2 σ (Multiplicative.toAdd u)) := by
  rfl

/-- The symmetry group $G_n = C_2^n \rtimes S_{n+1}$ of the folded hypercube $FQ_n$. -/
abbrev FoldedAutGroup (n : ℕ) : Type :=
  SemidirectProduct (Multiplicative (Fin n → ZMod 2)) (Equiv.Perm (Fin (n + 1))) (foldedActHom n)

/-- `Fintype` instance on `FoldedAutGroup n`. -/
noncomputable instance instFintypeFoldedAutGroup (n : ℕ) : Fintype (FoldedAutGroup n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The symmetry group $G_{n,j} = (C_2^{n-1} \rtimes S_n) \times C_2$ of $H_j FQ_n$. -/
abbrev HierarchicalAutGroup (n : ℕ) : Type :=
  FoldedAutGroup (n - 1) × Equiv.Perm Bool

theorem card_foldedAutGroup (n : ℕ) :
    Fintype.card (FoldedAutGroup n) = 2 ^ n * (n + 1).factorial := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

theorem card_hierarchicalAutGroup {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (HierarchicalAutGroup n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_prod, card_foldedAutGroup, Fintype.card_perm, Fintype.card_bool]
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [h1]
  have h2 : 2 ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ, h1]
  calc
    2 ^ (n - 1) * n.factorial * (2 : ℕ).factorial = (2 ^ (n - 1) * 2) * n.factorial := by
      simp [Nat.factorial]; ring
    _ = 2 ^ n * n.factorial := by rw [h2]

/-! ### Toroidal grid $C_4^m$, Gray code isomorphism $C_4^m \cong Q_{2m}$, and order-4 hypercubes -/

/-- The toroidal $4 \times \cdots \times 4$ ($m$-fold) grid graph $C_4^m$ on `Fin m → ZMod 4`
(canonical `SimpleGraph.torusGraph m 4`). -/
abbrev torusGridGraph (m : ℕ) : SimpleGraph (Fin m → ZMod 4) :=
  SimpleGraph.torusGraph m 4

theorem torusGridGraph_adj {m : ℕ} {p q : Fin m → ZMod 4} :
    (torusGridGraph m).Adj p q ↔
      ∃ k : Fin m, (p k - q k = 1 ∨ q k - p k = 1) ∧ ∀ j : Fin m, j ≠ k → p j = q j := by
  let p' : Fin m → Fin 4 := p
  let q' : Fin m → Fin 4 := q
  refine (SimpleGraph.torusGraph_adj (d := m) (L := 4) (x := p') (y := q')).trans ?_
  refine exists_congr fun k ↦ and_congr_left fun _ ↦ ?_
  exact SimpleGraph.cycleGraph_adj (n := 2) (u := p' k) (v := q' k)

/-- The Gray code bijection $C_4 \xrightarrow{\sim} Q_2$ sending `0, 1, 2, 3` to
`(0,0), (1,0), (1,1), (0,1)`. -/
def grayCode : ZMod 4 → (Fin 2 → Bool)
  | 0 => ![false, false]
  | 1 => ![true, false]
  | 2 => ![true, true]
  | 3 => ![false, true]

/-- Inverse of `grayCode`. -/
def grayCodeInv (b : Fin 2 → Bool) : ZMod 4 :=
  match b 0, b 1 with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

/-- The Gray code equivalence `ZMod 4 ≃ (Fin 2 → Bool)`. -/
def grayCodeEquiv : ZMod 4 ≃ (Fin 2 → Bool) where
  toFun := grayCode
  invFun := grayCodeInv
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by
    funext i
    cases h0 : b 0 <;> cases h1 : b 1 <;> fin_cases i <;>
      simp [grayCode, grayCodeInv, h0, h1]

@[simp]
theorem grayCodeEquiv_apply (z : ZMod 4) : grayCodeEquiv z = grayCode z := by
  rfl

@[simp]
theorem grayCodeEquiv_symm_apply (b : Fin 2 → Bool) : grayCodeEquiv.symm b = grayCodeInv b := by
  rfl

@[simp]
theorem grayCode_add_two (z : ZMod 4) (i : Fin 2) :
    grayCode (z + 2) i = !grayCode z i := by
  fin_cases z <;> fin_cases i <;> rfl

theorem grayCode_adj_iff {z w : ZMod 4} :
    (z - w = 1 ∨ w - z = 1) ↔
      (SimpleGraph.hypercubeGraph 2).Adj (grayCode z) (grayCode w) := by
  rw [SimpleGraph.hypercubeGraph_adj]
  fin_cases z <;> fin_cases w <;> decide

/-- Explicit bijection `(Fin m → ZMod 4) ≃ (Fin (2 * m) → Bool)` applying `grayCode`
coordinatewise. -/
def torusToHypercubeEquiv (m : ℕ) : (Fin m → ZMod 4) ≃ (Fin (2 * m) → Bool) where
  toFun p idx := grayCode (p ⟨idx.1 / 2, by omega⟩) ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩
  invFun x k := grayCodeInv fun b ↦ x ⟨2 * k.1 + b.1, by omega⟩
  left_inv p := by
    funext k
    have h : (fun b : Fin 2 ↦
        grayCode (p ⟨(2 * k.1 + b.1) / 2, by omega⟩)
          ⟨(2 * k.1 + b.1) % 2, Nat.mod_lt _ (by omega)⟩) = grayCode (p k) := by
      funext b
      have hb : b.1 < 2 := b.isLt
      have hd : (2 * k.1 + b.1) / 2 = k.1 := by omega
      have hm : (2 * k.1 + b.1) % 2 = b.1 := by omega
      congr 1
      · congr 1; exact Fin.ext hd
      · exact Fin.ext hm
    change grayCodeInv _ = p k
    rw [h]
    exact grayCodeEquiv.left_inv (p k)
  right_inv x := by
    funext idx
    have hfun := grayCodeEquiv.right_inv (fun b : Fin 2 ↦ x ⟨2 * (idx.1 / 2) + b.1, by omega⟩)
    change grayCode (grayCodeInv _) _ = x idx
    rw [show grayCode (grayCodeInv (fun b : Fin 2 ↦ x ⟨2 * (idx.1 / 2) + b.1, by omega⟩)) =
        (fun b : Fin 2 ↦ x ⟨2 * (idx.1 / 2) + b.1, by omega⟩) from hfun]
    dsimp only
    congr 1
    exact Fin.ext (by dsimp; omega)

@[simp]
theorem torusToHypercubeEquiv_apply (m : ℕ) (p : Fin m → ZMod 4) (idx : Fin (2 * m)) :
    torusToHypercubeEquiv m p idx =
      grayCode (p ⟨idx.1 / 2, by omega⟩) ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- The exceptional graph isomorphism $C_4^m \xrightarrow{\sim} Q_{2m}$. -/
def torusToHypercubeIso (m : ℕ) : torusGridGraph m ≃g SimpleGraph.hypercubeGraph (2 * m) where
  toEquiv := torusToHypercubeEquiv m
  map_rel_iff' := by
    intro p q
    rw [torusGridGraph_adj, SimpleGraph.hypercubeGraph_adj]
    constructor
    · rintro ⟨idx, hne, hrest⟩
      refine ⟨⟨idx.1 / 2, by omega⟩, ?_, ?_⟩
      · rw [grayCode_adj_iff, SimpleGraph.hypercubeGraph_adj]
        refine ⟨⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩, hne, ?_⟩
        intro b hb
        have hbLt : b.1 < 2 := b.isLt
        have hidx : (⟨2 * (idx.1 / 2) + b.1, by omega⟩ : Fin (2 * m)) ≠ idx := by
          intro heq
          apply hb
          have hv : 2 * (idx.1 / 2) + b.1 = idx.1 := congrArg Fin.val heq
          apply Fin.ext
          dsimp
          omega
        have := hrest ⟨2 * (idx.1 / 2) + b.1, by omega⟩ hidx
        simpa [torusToHypercubeEquiv, show (2 * (idx.1 / 2) + b.1) / 2 = idx.1 / 2 by omega,
          show (2 * (idx.1 / 2) + b.1) % 2 = b.1 by omega] using this
      · intro j hj
        apply grayCodeEquiv.injective
        funext b
        have hbLt : b.1 < 2 := b.isLt
        have hidx : (⟨2 * j.1 + b.1, by omega⟩ : Fin (2 * m)) ≠ idx := by
          intro heq
          apply hj
          have hv : 2 * j.1 + b.1 = idx.1 := congrArg Fin.val heq
          apply Fin.ext
          dsimp
          omega
        have := hrest ⟨2 * j.1 + b.1, by omega⟩ hidx
        simpa [torusToHypercubeEquiv, show (2 * j.1 + b.1) / 2 = j.1 by omega,
          show (2 * j.1 + b.1) % 2 = b.1 by omega] using this
    · rintro ⟨k, hstep, hrest⟩
      rw [grayCode_adj_iff, SimpleGraph.hypercubeGraph_adj] at hstep
      rcases hstep with ⟨b, hne, hbrest⟩
      have hbLt : b.1 < 2 := b.isLt
      refine ⟨⟨2 * k.1 + b.1, by omega⟩, ?_, ?_⟩
      · simpa [torusToHypercubeEquiv, show (2 * k.1 + b.1) / 2 = k.1 by omega,
          show (2 * k.1 + b.1) % 2 = b.1 by omega] using hne
      · intro idx hidx
        by_cases hk : (⟨idx.1 / 2, by omega⟩ : Fin m) = k
        · have hb : (⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠ b := by
            intro heq
            apply hidx
            have h1 : idx.1 / 2 = k.1 := congrArg Fin.val hk
            have h2 : idx.1 % 2 = b.1 := congrArg Fin.val heq
            apply Fin.ext
            dsimp
            omega
          simpa [torusToHypercubeEquiv, hk] using hbrest _ hb
        · simp [torusToHypercubeEquiv, hrest _ hk]

@[simp]
theorem torusToHypercubeIso_apply (m : ℕ) (p : Fin m → ZMod 4) (idx : Fin (2 * m)) :
    torusToHypercubeIso m p idx =
      grayCode (p ⟨idx.1 / 2, by omega⟩) ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
  rfl

theorem torusToHypercubeIso_add_two (m : ℕ) (p : Fin m → ZMod 4) :
    torusToHypercubeIso m (p + fun _ ↦ 2) = antipode (torusToHypercubeIso m p) := by
  funext idx
  simp [torusToHypercubeIso, torusToHypercubeEquiv]

/-! ### Order-4 magic hypercubes: compact, pandiagonal, pan-$r$-agonal, complete, most-perfect -/

/-- Every orthogonal line of an order-4, dimension-`m` hypercube `M` sums to `C`. -/
def IsOrder4MagicWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) : Prop :=
  ∀ (p : Fin m → ZMod 4) (k : Fin m), ∑ t : ZMod 4, M (Function.update p k t) = C

theorem isOrder4MagicWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4MagicWith M C ↔
      ∀ (p : Fin m → ZMod 4) (k : Fin m), ∑ t : ZMod 4, M (Function.update p k t) = C := by
  rfl

/-- Every wrap-around $2 \times 2$ subsquare of an order-4 hypercube `M` sums to `C`. -/
def IsOrder4SubsquareWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) : Prop :=
  ∀ (p : Fin m → ZMod 4) (k₁ k₂ : Fin m), k₁ ≠ k₂ →
    M p + M (Function.update p k₁ (p k₁ + 1)) +
      M (Function.update p k₂ (p k₂ + 1)) +
      M (Function.update (Function.update p k₁ (p k₁ + 1)) k₂ (p k₂ + 1)) = C

theorem isOrder4SubsquareWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4SubsquareWith M C ↔
      ∀ (p : Fin m → ZMod 4) (k₁ k₂ : Fin m), k₁ ≠ k₂ →
        M p + M (Function.update p k₁ (p k₁ + 1)) +
          M (Function.update p k₂ (p k₂ + 1)) +
          M (Function.update (Function.update p k₁ (p k₁ + 1)) k₂ (p k₂ + 1)) = C := by
  rfl

/-- An order-4 hypercube `M` is *compact* with magic constant `C` if every orthogonal line and
every (wrap-around) $2 \times 2$ subsquare sums to `C`. -/
def IsOrder4CompactWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) : Prop :=
  IsOrder4MagicWith M C ∧ IsOrder4SubsquareWith M C

theorem isOrder4CompactWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4CompactWith M C ↔ IsOrder4MagicWith M C ∧ IsOrder4SubsquareWith M C := by
  rfl

/-- Every pan-$r$-agonal of `M` sums to `C` (fixing $m - r$ coordinates and moving the remaining
$r$ coordinates by $\pm 1 \in \mathbb{Z}/4\mathbb{Z}$). -/
def IsOrder4PanRAgonalWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (r : ℕ) (C : R) : Prop :=
  ∀ (p : Fin m → ZMod 4) (I : Finset (Fin m)) (v : Fin m → ZMod 4),
    I.card = r → (∀ k ∈ I, v k = 1 ∨ v k = 3) → (∀ k ∉ I, v k = 0) →
    ∑ t : ZMod 4, M (p + t • v) = C

theorem isOrder4PanRAgonalWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (r : ℕ) (C : R) :
    IsOrder4PanRAgonalWith M r C ↔
      ∀ (p : Fin m → ZMod 4) (I : Finset (Fin m)) (v : Fin m → ZMod 4),
        I.card = r → (∀ k ∈ I, v k = 1 ∨ v k = 3) → (∀ k ∉ I, v k = 0) →
        ∑ t : ZMod 4, M (p + t • v) = C := by
  rfl

/-- Every great diagonal and great pandiagonal of `M` sums to `C`. -/
def IsOrder4PandiagonalWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) : Prop :=
  ∀ (p v : Fin m → ZMod 4), (∀ k : Fin m, v k = 1 ∨ v k = 3) →
    ∑ t : ZMod 4, M (p + t • v) = C

theorem isOrder4PandiagonalWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4PandiagonalWith M C ↔
      ∀ (p v : Fin m → ZMod 4), (∀ k : Fin m, v k = 1 ∨ v k = 3) →
        ∑ t : ZMod 4, M (p + t • v) = C := by
  rfl

theorem isOrder4PanRAgonalWith_self_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4PanRAgonalWith M m C ↔ IsOrder4PandiagonalWith M C := by
  constructor
  · intro h p v hv
    exact h p Finset.univ v (by simp) (fun k _ ↦ hv k) (fun k hk ↦ absurd (Finset.mem_univ k) hk)
  · intro h p I v hcard hv _
    have hI : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
    subst hI
    exact h p v (fun k ↦ hv k (Finset.mem_univ k))

/-- Every pair of entries two apart along any great pandiagonal (i.e., differing by
`(2, ..., 2) ∈ (ZMod 4)^m`) sums to `D`. -/
def IsOrder4CompleteWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (D : R) : Prop :=
  ∀ p : Fin m → ZMod 4, M p + M (p + fun _ ↦ 2) = D

theorem isOrder4CompleteWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (D : R) :
    IsOrder4CompleteWith M D ↔ ∀ p : Fin m → ZMod 4, M p + M (p + fun _ ↦ 2) = D := by
  rfl

/-- An order-4 hypercube `M` over `R` is *most-perfect* with magic constant `C` if it is compact,
pandiagonal, and complete with pair sum half of `C`. -/
def IsOrder4MostPerfectWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) : Prop :=
  IsOrder4CompactWith M C ∧ IsOrder4PandiagonalWith M C ∧
    ∃ D, D + D = C ∧ IsOrder4CompleteWith M D

theorem isOrder4MostPerfectWith_iff {m : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin m → ZMod 4) → R) (C : R) :
    IsOrder4MostPerfectWith M C ↔
      IsOrder4CompactWith M C ∧ IsOrder4PandiagonalWith M C ∧
        ∃ D, D + D = C ∧ IsOrder4CompleteWith M D := by
  rfl

/-- A normal *compact magic hypercube* of order 4 and dimension `m` (entries `1, ..., 4^m`). -/
def IsOrder4Compact {m : ℕ} (M : (Fin m → ZMod 4) → ℕ) : Prop :=
  (∃ C, IsOrder4CompactWith M C) ∧ Set.BijOn M Set.univ (Set.Icc 1 (4 ^ m))

theorem isOrder4Compact_iff {m : ℕ} (M : (Fin m → ZMod 4) → ℕ) :
    IsOrder4Compact M ↔ (∃ C, IsOrder4CompactWith M C) ∧ Set.BijOn M Set.univ (Set.Icc 1 (4 ^ m)) :=
  by rfl

/-- A normal *most-perfect magic hypercube* of order 4 and dimension `m` (entries `1, ..., 4^m`). -/
def IsOrder4MostPerfect {m : ℕ} (M : (Fin m → ZMod 4) → ℕ) : Prop :=
  (∃ C, IsOrder4MostPerfectWith M C) ∧ Set.BijOn M Set.univ (Set.Icc 1 (4 ^ m))

theorem isOrder4MostPerfect_iff {m : ℕ} (M : (Fin m → ZMod 4) → ℕ) :
    IsOrder4MostPerfect M ↔
      (∃ C, IsOrder4MostPerfectWith M C) ∧ Set.BijOn M Set.univ (Set.Icc 1 (4 ^ m)) := by
  rfl

/-! ### The Khajuraho Magic Square (Figure 2) -/

/-- The 10th-century $4 \times 4$ Khajuraho magic square as a `Matrix (Fin 4) (Fin 4) ℕ`. -/
def khajurahoMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![7, 12, 1, 14;
     2, 13, 8, 11;
     16, 3, 10, 5;
     9, 6, 15, 4]

/-- The Khajuraho magic square indexed by `(Fin 2 → ZMod 4)`. -/
def khajurahoSquare (p : Fin 2 → ZMod 4) : ℕ :=
  khajurahoMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩

theorem khajurahoSquare_apply (p : Fin 2 → ZMod 4) :
    khajurahoSquare p = khajurahoMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

/-! ### Hyperoctahedral group $W(B_n) = C_2 \wr S_n$ on canonical `TauCeti.WreathProduct` -/

/-- The hyperoctahedral group $W(B_n) = C_2 \wr S_n$ of signed permutations of `Fin n`,
modeled on the canonical `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)` carrier. -/
abbrev Hyperoctahedral (n : ℕ) : Type :=
  TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)

/-- Canonical `Fintype` instance on `Hyperoctahedral n`. -/
noncomputable scoped instance instFintypeHyperoctahedral (n : ℕ) : Fintype (Hyperoctahedral n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private lemma perm_bool_apply_apply_false (e₁ e₂ : Equiv.Perm Bool) :
    e₁ (e₂ false) = xor (e₁ false) (e₂ false) := by revert e₁ e₂; decide

private lemma perm_bool_ite_apply_false (e : Equiv.Perm Bool) :
    (if e false then Equiv.swap false true else (1 : Equiv.Perm Bool)) = e := by revert e; decide

/-- The cardinality of `Hyperoctahedral n` is `2 ^ n * n!`. -/
theorem card_hyperoctahedral (n : ℕ) :
    Fintype.card (Hyperoctahedral n) = 2 ^ n * n.factorial := by
  have hnat : Nat.card (Equiv.Perm Bool) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [← Nat.card_eq_fintype_card, TauCeti.WreathProduct.card, hnat, Nat.card_fin]

/-- Explicit multiplicative isomorphism `Hyperoctahedral n ≃* SignedPerm n`. -/
def hyperoctahedralEquivSignedPerm (n : ℕ) : Hyperoctahedral n ≃* SignedPerm n where
  toFun g := ⟨g.right, fun k ↦ g.left (g.right k) false⟩
  invFun a := ⟨fun i ↦ if a.sign (a.perm⁻¹ i) then Equiv.swap false true else 1, a.perm⟩
  left_inv g := SemidirectProduct.ext (funext fun i ↦ by
    have hi : g.right (g.right⁻¹ i) = i := g.right.apply_symm_apply i
    simpa only [hi] using perm_bool_ite_apply_false (g.left i)) rfl
  right_inv a := SignedPerm.ext rfl (funext fun k ↦ by
    have hk : a.perm⁻¹ (a.perm k) = k := a.perm.symm_apply_apply k
    simp only [hk]; cases a.sign k <;> rfl)
  map_mul' g h := SignedPerm.ext rfl (funext fun k ↦ by
    simp only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply,
      TauCeti.PermutationWreathProduct.mul_left, SignedPerm.mul_sign]
    have hk : g.right⁻¹ • g.right (h.right k) = h.right k := g.right.symm_apply_apply (h.right k)
    rw [hk, perm_bool_apply_apply_false])

/-! ### Normal magic squares -/

/-- Anti-diagonal trace of an `n × n` matrix: `∑ i : Fin n, M i i.rev`. -/
def antiDiagTrace {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, M i i.rev

theorem antiDiagTrace_def {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) :
    antiDiagTrace M = ∑ i : Fin n, M i i.rev := by
  rfl

/-- The magic constant of a normal `n × n` magic square: `n * (n ^ 2 + 1) / 2`. -/
def normalMagicConstant (n : ℕ) : ℕ :=
  n * (n ^ 2 + 1) / 2

/-- A normal `n × n` magic square: entries are a bijection onto `1..n^2`, and every row,
column, main diagonal, and anti-diagonal sums to `normalMagicConstant n`. -/
structure IsNormalMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop where
  row_sum : ∀ i : Fin n, ∑ j : Fin n, M i j = normalMagicConstant n
  col_sum : ∀ j : Fin n, ∑ i : Fin n, M i j = normalMagicConstant n
  diag_sum : ∑ i : Fin n, M i i = normalMagicConstant n
  antiDiag_sum : antiDiagTrace M = normalMagicConstant n
  bijOn : Set.BijOn (fun p : Fin n × Fin n ↦ M p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2))

end Papers.arxiv_2609_26762
