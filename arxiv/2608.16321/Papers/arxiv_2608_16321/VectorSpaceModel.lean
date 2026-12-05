module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zicheng Han, Xiande Zhang, and Yuhao Zhao,
   "Supersaturation for Eventown via Generator Switching", arXiv:2608.16321 (v1),
   https://arxiv.org/abs/2608.16321v1. Original paper copyright (c) 2026 Zicheng Han, Xiande Zhang,
   and Yuhao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.Dual

/-!
# The Vector-Space Model, Odd-Intersection Graph, and Eventown Subfamilies

Over the binary coordinate space `Fin n → ZMod 2`, characteristic vectors of subsets of `{1, …, n}`
pair modulo `2` via the standard dot-product bilinear form `stdBilin n`. Writing `allOnesVec n` for
the all-ones vector `(1, …, 1)`, the hyperplane `evenVecSubspace n = {x | x ⬝ᵥ 1 = 0}` parametrizes
subsets of even cardinality. Because `x ⬝ᵥ x = x ⬝ᵥ 1` over `ZMod 2`, the restriction of
`stdBilin n` to `evenVecSubspace n` is alternating.

This module develops the ambient `ZMod 2` vector-space model, the finite-set view `subspaceFinset`
of submodules inside finite modules, the odd-intersection simple graph `oddVecGraph n` (identifying
eventown families with independent sets), unordered induced odd-pair counts `oddVecEdges` and
cross-edge counts `oddVecCrossEdges`, and vector eventown and maximum eventown subfamilies.

## Main declarations

* `Papers.arxiv_2608_16321.subspaceFinset`: finite-set view of a submodule inside a finite
  ambient module, with membership, coercion, cardinality, inclusion, and injectivity lemmas.
* `Papers.arxiv_2608_16321.stdBilin`, `Papers.arxiv_2608_16321.allOnesVec`,
  `Papers.arxiv_2608_16321.evenVecSubspace`: standard dot-product bilinear form on
  `Fin n → ZMod 2`, all-ones vector, and even-weight subspace, together with symmetry,
  nondegeneracy, alternating restriction, dimension, cardinality, and parity membership of `1`.
* `Papers.arxiv_2608_16321.oddVecGraph`, `Papers.arxiv_2608_16321.isIndepSet_oddVecGraph_iff`,
  `Papers.arxiv_2608_16321.oddVecEdges`, `Papers.arxiv_2608_16321.oddVecCrossEdges`:
  odd-intersection simple graph on `evenVecSubspace n`, independent-set characterization, unordered
  induced odd-pair count `e(𝒜)`, and cross-edge count `e(𝒜, ℬ)`.
* `Papers.arxiv_2608_16321.IsVecEventown`,
  `Papers.arxiv_2608_16321.IsMaxVecEventownSubfamily`: vector eventown families and
  maximum-cardinality eventown subfamilies inside a finite family `ℛ`, with existence,
  nonemptiness, and odd-neighbor existence outside a maximum subfamily.

## Source correspondence

Corresponds to `eventown.tex` (`arXiv:2608.16321v1`), Introduction
(line 105) and Section `\label{sec:model}` ("The vector-space model and generators", lines
172–199):
* Odd-intersection graph & independent sets (line 105, lines 185–187): `oddVecGraph`,
  `isIndepSet_oddVecGraph_iff`.
* Ambient vector-space model (`\label{sec:model}`, lines 172–199): `stdBilin`, `isSymm_stdBilin`,
  `nondegenerate_stdBilin`, `allOnesVec`, `evenVecSubspace`,
  `dotProduct_self_eq_dotProduct_allOnesVec`, `dotProduct_self_eq_zero_of_mem_evenVecSubspace`,
  `isAlt_restrict_evenVecSubspace`, `orthogonal_span_allOnesVec`, `orthogonal_evenVecSubspace`,
  `finrank_evenVecSubspace`, `finrank_evenVecSubspace_zero`, `card_evenVecSubspace`,
  `allOnesVec_mem_evenVecSubspace_iff`, `oddVecEdges`, `oddVecCrossEdges`, `IsVecEventown`,
  `IsMaxVecEventownSubfamily`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16321

open Finset

/-! ### Part 1: Finite-set view of a submodule in a finite ambient module -/

section SubspaceFinset

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Finite M]

/-- The finite set of vectors belonging to a submodule `W` of a finite ambient module `M`. -/
noncomputable def subspaceFinset (W : Submodule R M) : Finset M :=
  (W : Set M).toFinite.toFinset

/-- Explicit unfolding of `subspaceFinset`. -/
theorem subspaceFinset_def (W : Submodule R M) :
    subspaceFinset W = (W : Set M).toFinite.toFinset := rfl

@[simp, grind =]
theorem mem_subspaceFinset (W : Submodule R M) {x : M} :
    x ∈ subspaceFinset W ↔ x ∈ W := by
  simp [subspaceFinset_def]

@[simp]
theorem coe_subspaceFinset (W : Submodule R M) :
    (subspaceFinset W : Set M) = W := by
  simp [subspaceFinset_def]

/-- The `Finset` cardinality of `subspaceFinset W` agrees with `Nat.card W`. -/
theorem card_subspaceFinset (W : Submodule R M) :
    #(subspaceFinset W) = Nat.card W := by
  rw [subspaceFinset_def, ← Set.ncard_eq_toFinset_card (W : Set M) (W : Set M).toFinite]
  rfl

/-- Inclusion of `subspaceFinset` characterizes submodule inclusion. -/
@[simp, grind =]
theorem subspaceFinset_le_iff (W W' : Submodule R M) :
    subspaceFinset W ⊆ subspaceFinset W' ↔ W ≤ W' := by
  rw [← Finset.coe_subset, coe_subspaceFinset, coe_subspaceFinset, SetLike.coe_subset_coe]

/-- Injectivity of `subspaceFinset`. -/
@[simp, grind =]
theorem subspaceFinset_inj (W W' : Submodule R M) :
    subspaceFinset W = subspaceFinset W' ↔ W = W' := by
  rw [← Finset.coe_inj, coe_subspaceFinset, coe_subspaceFinset, SetLike.coe_set_eq]

end SubspaceFinset

/-! ### Part 2: Ambient bilinear form, all-ones vector, and even-weight subspace -/

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a :=
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod_two_eq_zero_iff_ne_one {a : ZMod 2} : a = 0 ↔ a ≠ 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

/-- The standard dot-product bilinear form `(x, y) ↦ x ⬝ᵥ y` on `Fin n → ZMod 2`. -/
def stdBilin (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  dotProductBilin (ZMod 2) (ZMod 2)

/-- Explicit definition of `stdBilin`. -/
theorem stdBilin_def (n : ℕ) :
    stdBilin n = dotProductBilin (ZMod 2) (ZMod 2) := rfl

@[simp, grind =]
theorem stdBilin_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    stdBilin n x y = x ⬝ᵥ y := rfl

/-- The standard dot-product bilinear form on `Fin n → ZMod 2` is symmetric. -/
theorem isSymm_stdBilin (n : ℕ) : (stdBilin n).IsSymm :=
  TauCeti.isSymm_dotProductBilin

/-- The standard dot-product bilinear form on `Fin n → ZMod 2` is nondegenerate. -/
theorem nondegenerate_stdBilin (n : ℕ) : (stdBilin n).Nondegenerate :=
  (TauCeti.dotProductBilin_isPerfPair (ZMod 2) (Fin n)).nondegenerate

/-- Membership in the orthogonal complement of `W` with respect to `stdBilin n`. -/
@[grind =]
theorem mem_orthogonal_stdBilin_iff {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} :
    x ∈ (stdBilin n).orthogonal W ↔ ∀ w ∈ W, w ⬝ᵥ x = 0 := by
  simp [LinearMap.BilinForm.mem_orthogonal_iff]

/-- The all-ones vector `(1, …, 1)` in `Fin n → ZMod 2`. -/
def allOnesVec (n : ℕ) : Fin n → ZMod 2 := 1

/-- Explicit definition of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) : allOnesVec n = 1 := rfl

@[simp, grind =]
theorem allOnesVec_apply {n : ℕ} (i : Fin n) : allOnesVec n i = 1 := rfl

/-- For `1 ≤ n`, the all-ones vector in `Fin n → ZMod 2` is nonzero. -/
theorem allOnesVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : allOnesVec n ≠ 0 := by
  intro h
  have h0 : allOnesVec n ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
  simp at h0

/-- The even-weight subspace `{x : Fin n → ZMod 2 | x ⬝ᵥ 1 = 0}`, defined as the kernel of pairing
with `allOnesVec n`. -/
def evenVecSubspace (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (stdBilin n (allOnesVec n))

/-- Explicit definition of `evenVecSubspace`. -/
theorem evenVecSubspace_def (n : ℕ) :
    evenVecSubspace n = LinearMap.ker (stdBilin n (allOnesVec n)) := rfl

@[simp, grind =]
theorem mem_evenVecSubspace {n : ℕ} (x : Fin n → ZMod 2) :
    x ∈ evenVecSubspace n ↔ x ⬝ᵥ allOnesVec n = 0 := by
  rw [evenVecSubspace_def, LinearMap.mem_ker, stdBilin_apply, dotProduct_comm]

/-- Over `ZMod 2`, the self-dot-product `x ⬝ᵥ x` equals `x ⬝ᵥ allOnesVec n`. -/
theorem dotProduct_self_eq_dotProduct_allOnesVec {n : ℕ} (x : Fin n → ZMod 2) :
    x ⬝ᵥ x = x ⬝ᵥ allOnesVec n := by
  simp only [dotProduct, allOnesVec_apply, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ zmod_two_mul_self (x i)

/-- Every vector in `evenVecSubspace n` is isotropic (`x ⬝ᵥ x = 0`). -/
theorem dotProduct_self_eq_zero_of_mem_evenVecSubspace {n : ℕ} {x : Fin n → ZMod 2}
    (hx : x ∈ evenVecSubspace n) : x ⬝ᵥ x = 0 := by
  rw [dotProduct_self_eq_dotProduct_allOnesVec]
  exact (mem_evenVecSubspace x).mp hx

/-- The restriction of `stdBilin n` to `evenVecSubspace n` is alternating. -/
theorem isAlt_restrict_evenVecSubspace (n : ℕ) :
    ((stdBilin n).restrict (evenVecSubspace n)).IsAlt := by
  intro x
  simpa using dotProduct_self_eq_zero_of_mem_evenVecSubspace x.2

/-- The orthogonal complement of the line spanned by `allOnesVec n` is `evenVecSubspace n`. -/
theorem orthogonal_span_allOnesVec (n : ℕ) :
    (stdBilin n).orthogonal (Submodule.span (ZMod 2) {allOnesVec n}) = evenVecSubspace n := by
  ext x
  simp [LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span, dotProduct_comm]

/-- The ambient orthogonal complement of `evenVecSubspace n` in `Fin n → ZMod 2` is the line
spanned by `allOnesVec n`. -/
theorem orthogonal_evenVecSubspace (n : ℕ) :
    (stdBilin n).orthogonal (evenVecSubspace n) = Submodule.span (ZMod 2) {allOnesVec n} := by
  rw [← orthogonal_span_allOnesVec]
  exact LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_stdBilin n)
    (isSymm_stdBilin n).isRefl _

/-- For `1 ≤ n`, the even-weight subspace `evenVecSubspace n` has dimension `n - 1` over
`ZMod 2`. -/
theorem finrank_evenVecSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank (ZMod 2) (evenVecSubspace n) = n - 1 := by
  have horth := LinearMap.BilinForm.finrank_orthogonal (nondegenerate_stdBilin n)
    (Submodule.span (ZMod 2) {allOnesVec n})
  rw [orthogonal_span_allOnesVec, finrank_span_singleton (allOnesVec_ne_zero hn),
    Module.finrank_fin_fun] at horth
  omega

/-- For `n = 0`, `evenVecSubspace 0` has dimension `0` over `ZMod 2`. -/
theorem finrank_evenVecSubspace_zero :
    Module.finrank (ZMod 2) (evenVecSubspace 0) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- For `1 ≤ n`, the even-weight subspace `evenVecSubspace n` contains exactly `2 ^ (n - 1)`
vectors. -/
theorem card_evenVecSubspace {n : ℕ} (hn : 1 ≤ n) :
    #(subspaceFinset (evenVecSubspace n)) = 2 ^ (n - 1) := by
  classical
  rw [card_subspaceFinset, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := evenVecSubspace n), ZMod.card,
    finrank_evenVecSubspace hn]

/-- For `n = 0`, `evenVecSubspace 0` contains exactly `1` vector. -/
theorem card_evenVecSubspace_zero :
    #(subspaceFinset (evenVecSubspace 0)) = 1 := by
  classical
  rw [card_subspaceFinset, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := evenVecSubspace 0),
    finrank_evenVecSubspace_zero, pow_zero]

/-- The all-ones vector lies in `evenVecSubspace n` if and only if `n` is even. -/
theorem allOnesVec_mem_evenVecSubspace_iff (n : ℕ) :
    allOnesVec n ∈ evenVecSubspace n ↔ Even n := by
  rw [mem_evenVecSubspace]
  have hdot : allOnesVec n ⬝ᵥ allOnesVec n = (n : ZMod 2) := by
    simp [dotProduct]
  rw [hdot, ZMod.natCast_eq_zero_iff_even]

/-! ### Part 3: Odd-intersection graph, induced edges, cross-edges, and eventown subfamilies -/

/-- The odd-intersection graph on `evenVecSubspace n`, in which two even-weight vectors are
adjacent iff their dot product over `ZMod 2` equals `1`. -/
def oddVecGraph (n : ℕ) : SimpleGraph (evenVecSubspace n) where
  Adj x y := (x : Fin n → ZMod 2) ⬝ᵥ (y : Fin n → ZMod 2) = 1
  symm := ⟨fun _ _ h ↦ by rwa [dotProduct_comm]⟩
  loopless := ⟨fun x h ↦ by
    rw [dotProduct_self_eq_zero_of_mem_evenVecSubspace x.2] at h
    exact zero_ne_one h⟩

@[simp, grind =]
theorem oddVecGraph_adj {n : ℕ} (x y : evenVecSubspace n) :
    (oddVecGraph n).Adj x y ↔ (x : Fin n → ZMod 2) ⬝ᵥ (y : Fin n → ZMod 2) = 1 :=
  Iff.rfl

/-- Number `e(𝒜)` of unordered two-element subsets `{x, y} ⊆ 𝒜` whose dot product over `ZMod 2`
equals `1`. -/
def oddVecEdges {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) : ℕ :=
  #((𝒜.powersetCard 2).filter fun P ↦ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ⬝ᵥ y = 1)

/-- Explicit definition of `oddVecEdges`. -/
theorem oddVecEdges_def {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    oddVecEdges 𝒜 =
      #((𝒜.powersetCard 2).filter fun P ↦ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ⬝ᵥ y = 1) :=
  rfl

@[simp]
theorem oddVecEdges_empty {n : ℕ} : oddVecEdges (∅ : Finset (Fin n → ZMod 2)) = 0 := by
  simp [oddVecEdges_def]

@[simp]
theorem oddVecEdges_singleton {n : ℕ} (x : Fin n → ZMod 2) : oddVecEdges {x} = 0 := by
  simp [oddVecEdges_def]

/-- Twice `oddVecEdges 𝒜` equals the number of ordered off-diagonal pairs `(x, y)` in `𝒜` with
`x ⬝ᵥ y = 1`. -/
theorem two_mul_oddVecEdges_eq_card_offDiag {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    2 * oddVecEdges 𝒜 = #(𝒜.offDiag.filter fun p ↦ p.1 ⬝ᵥ p.2 = 1) := by
  let S := 𝒜.offDiag.filter fun p ↦ p.1 ⬝ᵥ p.2 = 1
  let E := (𝒜.powersetCard 2).filter fun P ↦ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ x ⬝ᵥ y = 1
  let pairSet : (Fin n → ZMod 2) × (Fin n → ZMod 2) → Finset (Fin n → ZMod 2) :=
    fun p ↦ {p.1, p.2}
  have himg : S.image pairSet = E := by
    ext P
    simp only [S, E, pairSet, mem_image, mem_filter, mem_offDiag, mem_powersetCard, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hdot⟩, rfl⟩
      refine ⟨⟨?_, card_pair hab⟩, a, by simp, b, by simp, hab, hdot⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact ha
      · exact (mem_singleton.mp hz') ▸ hb
    · rintro ⟨⟨hsub, hcard⟩, a, haP, b, hbP, hab, hdot⟩
      have hP : {a, b} = P := eq_of_subset_of_card_le
        (insert_subset haP (singleton_subset_iff.mpr hbP)) (by rw [hcard, card_pair hab])
      exact ⟨a, b, ⟨⟨hsub haP, hsub hbP, hab⟩, hdot⟩, hP⟩
  have hfib : ∀ P ∈ E, #{p ∈ S | pairSet p = P} = 2 := by
    intro P hP
    simp only [E, mem_filter, mem_powersetCard] at hP
    rcases hP with ⟨⟨hsub, hcard⟩, a, haP, b, hbP, hab, hdot⟩
    have hPeq : {a, b} = P := eq_of_subset_of_card_le
      (insert_subset haP (singleton_subset_iff.mpr hbP)) (by rw [hcard, card_pair hab])
    have hfilter : {p ∈ S | pairSet p = P} = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [S, pairSet, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq,
        ← hPeq]
      constructor
      · intro hmem
        have huv : u ≠ v := hmem.1.1.2.2
        have huv_eq : ({u, v} : Finset (Fin n → ZMod 2)) = {a, b} := hmem.2
        have hu : u ∈ ({a, b} : Finset (Fin n → ZMod 2)) := huv_eq ▸ mem_insert_self u {v}
        have hv : v ∈ ({a, b} : Finset (Fin n → ZMod 2)) :=
          huv_eq ▸ mem_insert_of_mem (mem_singleton_self v)
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact absurd (hu.trans hv.symm) huv
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · rw [hu, hv]
          exact ⟨⟨⟨hsub haP, hsub hbP, hab⟩, hdot⟩, rfl⟩
        · rw [hu, hv]
          exact ⟨⟨⟨hsub hbP, hsub haP, hab.symm⟩, by rwa [dotProduct_comm]⟩, pair_comm b a⟩
    rw [hfilter, card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
  have hsum := card_eq_sum_card_image pairSet S
  rw [himg] at hsum
  calc 2 * oddVecEdges 𝒜 = ∑ _P ∈ E, 2 := by rw [oddVecEdges_def, sum_const, smul_eq_mul, mul_comm]
    _ = ∑ P ∈ E, #{p ∈ S | pairSet p = P} := sum_congr rfl fun P hP ↦ (hfib P hP).symm
    _ = #S := hsum.symm

/-- Monotonicity of `oddVecEdges` under subset inclusion. -/
theorem oddVecEdges_mono {n : ℕ} {𝒜 ℬ : Finset (Fin n → ZMod 2)} (h : 𝒜 ⊆ ℬ) :
    oddVecEdges 𝒜 ≤ oddVecEdges ℬ :=
  card_le_card (filter_subset_filter _ (powersetCard_mono h))

/-- `oddVecEdges 𝒜` is at most `(#𝒜).choose 2`. -/
theorem oddVecEdges_le_choose_two {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    oddVecEdges 𝒜 ≤ (#𝒜).choose 2 :=
  (card_filter_le _ _).trans (by rw [card_powersetCard])

/-- Number `e(𝒜, ℬ)` of unordered pairs `s(x, y)` with `x ∈ 𝒜`, `y ∈ ℬ`, and `x ⬝ᵥ y = 1`. -/
def oddVecCrossEdges {n : ℕ} (𝒜 ℬ : Finset (Fin n → ZMod 2)) : ℕ :=
  #(((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⬝ᵥ p.2 = 1).image fun p ↦ s(p.1, p.2))

/-- Explicit definition of `oddVecCrossEdges`. -/
theorem oddVecCrossEdges_def {n : ℕ} (𝒜 ℬ : Finset (Fin n → ZMod 2)) :
    oddVecCrossEdges 𝒜 ℬ =
      #(((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⬝ᵥ p.2 = 1).image fun p ↦ s(p.1, p.2)) :=
  rfl

/-- Symmetry `e(𝒜, ℬ) = e(ℬ, 𝒜)` of `oddVecCrossEdges`. -/
theorem oddVecCrossEdges_comm {n : ℕ} (𝒜 ℬ : Finset (Fin n → ZMod 2)) :
    oddVecCrossEdges 𝒜 ℬ = oddVecCrossEdges ℬ 𝒜 := by
  rw [oddVecCrossEdges_def, oddVecCrossEdges_def]
  congr 1
  ext z
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hdot⟩, rfl⟩
    exact ⟨b, a, ⟨⟨hb, ha⟩, by rwa [dotProduct_comm]⟩, Sym2.eq_swap⟩
  · rintro ⟨b, a, ⟨⟨hb, ha⟩, hdot⟩, rfl⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, by rwa [dotProduct_comm]⟩, Sym2.eq_swap⟩

@[simp]
theorem oddVecCrossEdges_empty_left {n : ℕ} (ℬ : Finset (Fin n → ZMod 2)) :
    oddVecCrossEdges ∅ ℬ = 0 := by
  simp [oddVecCrossEdges_def]

@[simp]
theorem oddVecCrossEdges_empty_right {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    oddVecCrossEdges 𝒜 ∅ = 0 := by
  simp [oddVecCrossEdges_def]

/-- For disjoint `𝒜` and `ℬ`, `oddVecCrossEdges 𝒜 ℬ` equals the number of ordered pairs
`(x, y) ∈ 𝒜 ×ˢ ℬ` satisfying `x ⬝ᵥ y = 1`. -/
theorem oddVecCrossEdges_eq_card_filter_product {n : ℕ} {𝒜 ℬ : Finset (Fin n → ZMod 2)}
    (h : Disjoint 𝒜 ℬ) :
    oddVecCrossEdges 𝒜 ℬ = #((𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⬝ᵥ p.2 = 1) := by
  rw [oddVecCrossEdges_def]
  refine card_image_of_injOn ?_
  rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq
  rw [mem_coe, mem_filter, mem_product] at hp hq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact False.elim (Finset.disjoint_left.mp h hp.1.1 (h1 ▸ hq.1.2))

/-- For disjoint `𝒜` and `ℬ`, `oddVecCrossEdges 𝒜 ℬ` expands as the left degree sum
`∑ x ∈ 𝒜, #{y ∈ ℬ | x ⬝ᵥ y = 1}`. -/
theorem oddVecCrossEdges_eq_sum_left {n : ℕ} {𝒜 ℬ : Finset (Fin n → ZMod 2)}
    (h : Disjoint 𝒜 ℬ) :
    oddVecCrossEdges 𝒜 ℬ = ∑ x ∈ 𝒜, #{y ∈ ℬ | x ⬝ᵥ y = 1} := by
  rw [oddVecCrossEdges_eq_card_filter_product h, card_filter, sum_product]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [card_filter]

/-- For disjoint `𝒜` and `ℬ`, `oddVecCrossEdges 𝒜 ℬ` expands as the right degree sum
`∑ y ∈ ℬ, #{x ∈ 𝒜 | x ⬝ᵥ y = 1}`. -/
theorem oddVecCrossEdges_eq_sum_right {n : ℕ} {𝒜 ℬ : Finset (Fin n → ZMod 2)}
    (h : Disjoint 𝒜 ℬ) :
    oddVecCrossEdges 𝒜 ℬ = ∑ y ∈ ℬ, #{x ∈ 𝒜 | x ⬝ᵥ y = 1} := by
  rw [oddVecCrossEdges_eq_card_filter_product h, card_filter, sum_product_right]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [card_filter]

/-- Additivity of `oddVecCrossEdges 𝒜 ·` across a subset decomposition `(ℬ \ 𝒯) ∪ 𝒯` when
`Disjoint 𝒜 ℬ` and `𝒯 ⊆ ℬ`. -/
theorem oddVecCrossEdges_sdiff_right {n : ℕ} {𝒜 ℬ 𝒯 : Finset (Fin n → ZMod 2)}
    (h : Disjoint 𝒜 ℬ) (h𝒯 : 𝒯 ⊆ ℬ) :
    oddVecCrossEdges 𝒜 (ℬ \ 𝒯) + oddVecCrossEdges 𝒜 𝒯 = oddVecCrossEdges 𝒜 ℬ := by
  rw [oddVecCrossEdges_eq_sum_left (h.mono_right sdiff_subset),
    oddVecCrossEdges_eq_sum_left (h.mono_right h𝒯), oddVecCrossEdges_eq_sum_left h,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hsub : {y ∈ 𝒯 | x ⬝ᵥ y = 1} ⊆ {y ∈ ℬ | x ⬝ᵥ y = 1} := filter_subset_filter _ h𝒯
  have hsdiff : {y ∈ ℬ \ 𝒯 | x ⬝ᵥ y = 1} = {y ∈ ℬ | x ⬝ᵥ y = 1} \ {y ∈ 𝒯 | x ⬝ᵥ y = 1} := by
    ext y
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hsdiff, card_sdiff_add_card_eq_card hsub]

/-- Trivial upper bound `oddVecCrossEdges 𝒜 ℬ ≤ #𝒜 * #ℬ`. -/
theorem oddVecCrossEdges_le_card_mul_card {n : ℕ} (𝒜 ℬ : Finset (Fin n → ZMod 2)) :
    oddVecCrossEdges 𝒜 ℬ ≤ #𝒜 * #ℬ :=
  card_image_le.trans ((card_filter_le _ _).trans (by rw [card_product]))

/-- Decomposition `e(𝒜 ∪ ℬ) = e(𝒜) + e(𝒜, ℬ) + e(ℬ)` for disjoint finite families `𝒜` and `ℬ`. -/
theorem oddVecEdges_union_of_disjoint {n : ℕ} {𝒜 ℬ : Finset (Fin n → ZMod 2)}
    (h : Disjoint 𝒜 ℬ) :
    oddVecEdges (𝒜 ∪ ℬ) = oddVecEdges 𝒜 + oddVecCrossEdges 𝒜 ℬ + oddVecEdges ℬ := by
  suffices h2 : 2 * oddVecEdges (𝒜 ∪ ℬ) =
      2 * oddVecEdges 𝒜 + oddVecCrossEdges 𝒜 ℬ + oddVecCrossEdges ℬ 𝒜 + 2 * oddVecEdges ℬ by
    rw [oddVecCrossEdges_comm ℬ 𝒜] at h2
    omega
  rw [two_mul_oddVecEdges_eq_card_offDiag, two_mul_oddVecEdges_eq_card_offDiag,
    two_mul_oddVecEdges_eq_card_offDiag, oddVecCrossEdges_eq_card_filter_product h,
    oddVecCrossEdges_eq_card_filter_product h.symm]
  let P : (Fin n → ZMod 2) × (Fin n → ZMod 2) → Prop := fun p ↦ p.1 ⬝ᵥ p.2 = 1
  have hunion : ((𝒜 ∪ ℬ).offDiag.filter P) =
      ((𝒜.offDiag.filter P ∪ (𝒜 ×ˢ ℬ).filter P) ∪ (ℬ ×ˢ 𝒜).filter P) ∪ ℬ.offDiag.filter P := by
    ext ⟨x, y⟩
    simp only [P, mem_filter, mem_offDiag, mem_union, mem_product]
    constructor
    · rintro ⟨⟨hx | hx, hy | hy, hxy⟩, hdot⟩
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hx, hy, hxy⟩, hdot⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hx, hy⟩, hdot⟩))
      · exact Or.inl (Or.inr ⟨⟨hx, hy⟩, hdot⟩)
      · exact Or.inr ⟨⟨hx, hy, hxy⟩, hdot⟩
    · rintro (((⟨⟨hx, hy, hxy⟩, hdot⟩ | ⟨⟨hx, hy⟩, hdot⟩) | ⟨⟨hx, hy⟩, hdot⟩) |
        ⟨⟨hx, hy, hxy⟩, hdot⟩)
      · exact ⟨⟨Or.inl hx, Or.inl hy, hxy⟩, hdot⟩
      · exact ⟨⟨Or.inl hx, Or.inr hy, fun hxy ↦ Finset.disjoint_left.mp h hx (hxy ▸ hy)⟩, hdot⟩
      · exact ⟨⟨Or.inr hx, Or.inl hy, fun hxy ↦ Finset.disjoint_left.mp h (hxy ▸ hy) hx⟩, hdot⟩
      · exact ⟨⟨Or.inr hx, Or.inr hy, hxy⟩, hdot⟩
  have hd1 : Disjoint (𝒜.offDiag.filter P) ((𝒜 ×ˢ ℬ).filter P) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_filter, mem_offDiag, mem_product] at h1 h2
    exact Finset.disjoint_left.mp h h1.1.2.1 h2.1.2
  have hd2 : Disjoint (𝒜.offDiag.filter P ∪ (𝒜 ×ˢ ℬ).filter P) ((ℬ ×ˢ 𝒜).filter P) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_union, mem_filter, mem_offDiag, mem_product] at h1 h2
    rcases h1 with ⟨⟨hx, -, -⟩, -⟩ | ⟨⟨hx, -⟩, -⟩ <;>
      exact Finset.disjoint_left.mp h hx h2.1.1
  have hd3 : Disjoint ((𝒜.offDiag.filter P ∪ (𝒜 ×ˢ ℬ).filter P) ∪ (ℬ ×ˢ 𝒜).filter P)
      (ℬ.offDiag.filter P) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_union, mem_filter, mem_offDiag, mem_product] at h1 h2
    rcases h1 with (⟨⟨hx, -, -⟩, -⟩ | ⟨⟨hx, -⟩, -⟩) | ⟨⟨-, hy⟩, -⟩
    · exact Finset.disjoint_left.mp h hx h2.1.1
    · exact Finset.disjoint_left.mp h hx h2.1.1
    · exact Finset.disjoint_left.mp h hy h2.1.2.1
  rw [hunion, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]

/-- For disjoint subfamilies `𝒜, ℬ ⊆ ℱ`, the cross-edge count `e(𝒜, ℬ)` is at most `e(ℱ)`. -/
theorem oddVecCrossEdges_le_oddVecEdges {n : ℕ} {𝒜 ℬ ℱ : Finset (Fin n → ZMod 2)}
    (h𝒜 : 𝒜 ⊆ ℱ) (hℬ : ℬ ⊆ ℱ) (h : Disjoint 𝒜 ℬ) :
    oddVecCrossEdges 𝒜 ℬ ≤ oddVecEdges ℱ := by
  have hmono := oddVecEdges_mono (union_subset h𝒜 hℬ)
  rw [oddVecEdges_union_of_disjoint h] at hmono
  omega

/-- A finite vector family `ℰ ⊆ Fin n → ZMod 2` is *eventown* if every member lies in
`evenVecSubspace n` and every two distinct members have dot product `0`. -/
def IsVecEventown {n : ℕ} (ℰ : Finset (Fin n → ZMod 2)) : Prop :=
  (∀ x ∈ ℰ, x ∈ evenVecSubspace n) ∧ ∀ x ∈ ℰ, ∀ y ∈ ℰ, x ≠ y → x ⬝ᵥ y = 0

/-- Explicit definition of `IsVecEventown`. -/
theorem isVecEventown_def {n : ℕ} (ℰ : Finset (Fin n → ZMod 2)) :
    IsVecEventown ℰ ↔
      (∀ x ∈ ℰ, x ∈ evenVecSubspace n) ∧ ∀ x ∈ ℰ, ∀ y ∈ ℰ, x ≠ y → x ⬝ᵥ y = 0 :=
  Iff.rfl

/-- Over `ZMod 2`, `IsVecEventown ℰ` holds if and only if every pair of (not necessarily distinct)
members of `ℰ` has dot product `0`. -/
@[simp, grind =]
theorem isVecEventown_iff_forall_dotProduct_eq_zero {n : ℕ} (ℰ : Finset (Fin n → ZMod 2)) :
    IsVecEventown ℰ ↔ ∀ x ∈ ℰ, ∀ y ∈ ℰ, x ⬝ᵥ y = 0 := by
  rw [isVecEventown_def]
  constructor
  · rintro ⟨heven, horth⟩ x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · exact dotProduct_self_eq_zero_of_mem_evenVecSubspace (heven x hx)
    · exact horth x hx y hy hxy
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ h x hx y hy⟩
    rw [mem_evenVecSubspace, ← dotProduct_self_eq_dotProduct_allOnesVec]
    exact h x hx x hx

/-- A finite subset `S : Finset (evenVecSubspace n)` is an independent set of `oddVecGraph n` if
and only if its ambient image in `Fin n → ZMod 2` is an eventown family. -/
theorem isIndepSet_oddVecGraph_iff {n : ℕ} (S : Finset (evenVecSubspace n)) :
    (oddVecGraph n).IsIndepSet (S : Set (evenVecSubspace n)) ↔
      IsVecEventown (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.IsIndepSet, isVecEventown_def]
  simp only [Set.Pairwise, mem_coe, oddVecGraph_adj, mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, zmod_two_eq_zero_iff_ne_one]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, h⟩ x hx y hy hne ↦ ?_⟩
  · rintro _ ⟨x, hx, -, rfl⟩
    exact hx
  · rintro _ ⟨x, hxV, hxS, rfl⟩ _ ⟨y, hyV, hyS, rfl⟩ hne
    exact h hxS hyS fun heq ↦ hne (congrArg Subtype.val heq)
  · exact h x ⟨x.1, x.2, hx, rfl⟩ y ⟨y.1, y.2, hy, rfl⟩ (Subtype.coe_ne_coe.mpr hne)

/-- Every member of an eventown family lies in `evenVecSubspace n`. -/
theorem IsVecEventown.mem_evenVecSubspace {n : ℕ} {ℰ : Finset (Fin n → ZMod 2)}
    (hℰ : IsVecEventown ℰ) {x : Fin n → ZMod 2} (hx : x ∈ ℰ) :
    x ∈ evenVecSubspace n :=
  (isVecEventown_def ℰ).mp hℰ |>.1 x hx

/-- Any two members (equal or distinct) of an eventown family have dot product `0`. -/
theorem IsVecEventown.dotProduct_eq_zero {n : ℕ} {ℰ : Finset (Fin n → ZMod 2)}
    (hℰ : IsVecEventown ℰ) {x y : Fin n → ZMod 2} (hx : x ∈ ℰ) (hy : y ∈ ℰ) :
    x ⬝ᵥ y = 0 :=
  (isVecEventown_iff_forall_dotProduct_eq_zero ℰ).mp hℰ x hx y hy

/-- The empty vector family is eventown. -/
theorem isVecEventown_empty {n : ℕ} : IsVecEventown (∅ : Finset (Fin n → ZMod 2)) := by
  simp

/-- Hereditariness of `IsVecEventown` under subset inclusion. -/
theorem IsVecEventown.subset {n : ℕ} {ℰ ℰ' : Finset (Fin n → ZMod 2)}
    (hℰ : IsVecEventown ℰ) (hsub : ℰ' ⊆ ℰ) : IsVecEventown ℰ' := by
  rw [isVecEventown_iff_forall_dotProduct_eq_zero] at hℰ ⊢
  exact fun x hx y hy ↦ hℰ x (hsub hx) y (hsub hy)

/-- An eventown family induces zero odd-intersection edges. -/
theorem IsVecEventown.oddVecEdges_eq_zero {n : ℕ} {ℰ : Finset (Fin n → ZMod 2)}
    (hℰ : IsVecEventown ℰ) : oddVecEdges ℰ = 0 := by
  rw [oddVecEdges_def, card_eq_zero, filter_eq_empty_iff]
  rintro P hP ⟨x, hxP, y, hyP, -, hdot⟩
  have hsub := (mem_powersetCard.mp hP).1
  have hzero := hℰ.dotProduct_eq_zero (hsub hxP) (hsub hyP)
  exact zero_ne_one (hzero.symm.trans hdot)

/-- A family `ℰ` contained in `evenVecSubspace n` is eventown if and only if `oddVecEdges ℰ = 0`. -/
theorem isVecEventown_iff_oddVecEdges_eq_zero {n : ℕ} {ℰ : Finset (Fin n → ZMod 2)}
    (hℰ : ∀ x ∈ ℰ, x ∈ evenVecSubspace n) :
    IsVecEventown ℰ ↔ oddVecEdges ℰ = 0 := by
  refine ⟨IsVecEventown.oddVecEdges_eq_zero, fun hzero ↦ (isVecEventown_def ℰ).mpr ⟨hℰ, ?_⟩⟩
  intro x hx y hy hxy
  rw [zmod_two_eq_zero_iff_ne_one]
  intro hdot
  rw [oddVecEdges_def, card_eq_zero, filter_eq_empty_iff] at hzero
  refine hzero (mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),
    card_pair hxy⟩) ⟨x, by simp, y, by simp, hxy, hdot⟩

/-- `ℰ` is a *maximum eventown subfamily* of `ℛ` if `ℰ ⊆ ℛ`, `ℰ` is eventown, and `#ℰ' ≤ #ℰ` for
every eventown subfamily `ℰ' ⊆ ℛ`. -/
def IsMaxVecEventownSubfamily {n : ℕ} (ℰ ℛ : Finset (Fin n → ZMod 2)) : Prop :=
  ℰ ⊆ ℛ ∧ IsVecEventown ℰ ∧ ∀ ℰ', ℰ' ⊆ ℛ → IsVecEventown ℰ' → #ℰ' ≤ #ℰ

/-- Explicit definition of `IsMaxVecEventownSubfamily`. -/
theorem isMaxVecEventownSubfamily_def {n : ℕ} (ℰ ℛ : Finset (Fin n → ZMod 2)) :
    IsMaxVecEventownSubfamily ℰ ℛ ↔
      ℰ ⊆ ℛ ∧ IsVecEventown ℰ ∧ ∀ ℰ', ℰ' ⊆ ℛ → IsVecEventown ℰ' → #ℰ' ≤ #ℰ :=
  Iff.rfl

/-- Subset projection of `IsMaxVecEventownSubfamily`. -/
theorem IsMaxVecEventownSubfamily.subset {n : ℕ} {ℰ ℛ : Finset (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) : ℰ ⊆ ℛ :=
  hℰ.1

/-- Eventown projection of `IsMaxVecEventownSubfamily`. -/
theorem IsMaxVecEventownSubfamily.isVecEventown {n : ℕ} {ℰ ℛ : Finset (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) : IsVecEventown ℰ :=
  hℰ.2.1

/-- Cardinality-maximality projection of `IsMaxVecEventownSubfamily`. -/
theorem IsMaxVecEventownSubfamily.card_le {n : ℕ} {ℰ ℛ ℰ' : Finset (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) (hsub : ℰ' ⊆ ℛ) (hev : IsVecEventown ℰ') :
    #ℰ' ≤ #ℰ :=
  hℰ.2.2 ℰ' hsub hev

/-- Every finite family `ℛ ⊆ Fin n → ZMod 2` possesses a maximum eventown subfamily. -/
theorem exists_isMaxVecEventownSubfamily {n : ℕ} (ℛ : Finset (Fin n → ZMod 2)) :
    ∃ ℰ, IsMaxVecEventownSubfamily ℰ ℛ := by
  classical
  let candidates := ℛ.powerset.filter IsVecEventown
  have hne : candidates.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset ℛ, isVecEventown_empty⟩⟩
  obtain ⟨ℰ, hℰmem, hmax⟩ := exists_max_image candidates Finset.card hne
  rw [mem_filter, mem_powerset] at hℰmem
  exact ⟨ℰ, hℰmem.1, hℰmem.2, fun ℰ' hsub hev ↦ hmax ℰ' (mem_filter.mpr ⟨mem_powerset.mpr hsub,
    hev⟩)⟩

/-- If `ℛ` is a nonempty subset of `evenVecSubspace n`, every maximum eventown subfamily `ℰ` of `ℛ`
is nonempty. -/
theorem IsMaxVecEventownSubfamily.nonempty {n : ℕ} {ℰ ℛ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hne : ℛ.Nonempty)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) : ℰ.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hsing : IsVecEventown ({x} : Finset (Fin n → ZMod 2)) := by
    rw [isVecEventown_iff_forall_dotProduct_eq_zero]
    intro u hu v hv
    rw [mem_singleton.mp hu, mem_singleton.mp hv]
    exact dotProduct_self_eq_zero_of_mem_evenVecSubspace (hℛ x hx)
  have hle := hℰ.card_le (singleton_subset_iff.mpr hx) hsing
  rw [card_singleton] at hle
  exact card_pos.mp hle

/-- If `ℛ` is a nonempty subset of `evenVecSubspace n`, every maximum eventown subfamily `ℰ` of `ℛ`
satisfies `1 ≤ #ℰ`. -/
theorem IsMaxVecEventownSubfamily.one_le_card {n : ℕ} {ℰ ℛ : Finset (Fin n → ZMod 2)}
    (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n) (hne : ℛ.Nonempty)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) : 1 ≤ #ℰ :=
  card_pos.mpr (hℰ.nonempty hℛ hne)

/-- Every vector `y ∈ ℛ \ ℰ` outside a maximum eventown subfamily `ℰ` of `ℛ ⊆ 𝒱` has dot product
`1` with at least one member of `ℰ`. -/
theorem IsMaxVecEventownSubfamily.exists_dotProduct_eq_one_of_mem_sdiff {n : ℕ}
    {ℰ ℛ : Finset (Fin n → ZMod 2)} (hℛ : ∀ x ∈ ℛ, x ∈ evenVecSubspace n)
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) {y : Fin n → ZMod 2} (hy : y ∈ ℛ \ ℰ) :
    ∃ x ∈ ℰ, y ⬝ᵥ x = 1 := by
  rw [mem_sdiff] at hy
  by_contra! hall
  have hall0 : ∀ x ∈ ℰ, y ⬝ᵥ x = 0 := fun x hx ↦ zmod_two_eq_zero_iff_ne_one.mpr (hall x hx)
  have hyy : y ⬝ᵥ y = 0 := dotProduct_self_eq_zero_of_mem_evenVecSubspace (hℛ y hy.1)
  have hins : IsVecEventown (insert y ℰ) := by
    rw [isVecEventown_iff_forall_dotProduct_eq_zero]
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact hyy
    · exact hall0 v hv'
    · rw [dotProduct_comm]
      exact hall0 u hu'
    · exact hℰ.isVecEventown.dotProduct_eq_zero hu' hv'
  have hcard := hℰ.card_le (insert_subset hy.1 hℰ.subset) hins
  rw [card_insert_of_notMem hy.2] at hcard
  omega

end Papers.arxiv_2608_16321
