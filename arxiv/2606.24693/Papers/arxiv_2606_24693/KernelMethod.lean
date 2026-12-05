module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24693.PullbackNullity

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Kernel Method for Striped Wang Tile Sets

This module formalizes the linear-algebraic kernel method for finding planar quadrilaterals $ABDC$
and edge-label vector encodings $(\mathbf{v}, \mathbf{h})$ determined by a set of Wang tiles
with horizontal and vertical stripes.

For a finite striped Wang tile set $\mathcal{T}$ with non-empty stripe parts
$(\mathcal{T}_\square, \mathcal{T}_\boxminus, \mathcal{T}_\boxbar,
\mathcal{T}_\boxplus)$, we encode stripe classification and signed boundary color differences as
linear maps $\sigma$ and $\mu$ and integer matrices $S_\mathcal{T}$, $\mathcal{M}_\mathcal{T}$,
and $(-S_\mathcal{T} \mid \mathcal{M}_\mathcal{T})$, construct the four canonical
partition-indicator kernel vectors showing $\mathrm{nullity}(\mathcal{M}_\mathcal{T}) \ge 4$,
establish the five-way kernel-method equivalence linking real nullity/rank bounds to integer
rank-$2$ kernel matrices and non-collinear lattice quadrilaterals via rational rank descent,
formalize the nonnegative shift and extra-kernel color identification properties, and provide
row-indexed integer matrix criteria for concrete tile enumerations.

## Main declarations

* `StripedWangSet.stripeLinMap`, `StripedWangSet.incidenceLinMap`,
  `StripedWangSet.stripeIntMatrix`, `StripedWangSet.incidenceIntMatrix`,
  `StripedWangSet.augmentedIntMatrix`, `StripedWangSet.stripeLinMap_injective`:
  stripe and boundary-incidence linear maps, integer matrices, and injectivity of `stripeLinMap`.
* `StripedWangSet.kHZero`, `StripedWangSet.kHOne`, `StripedWangSet.kVZero`, `StripedWangSet.kVOne`,
  `StripedWangSet.linearIndependent_partitionIndicators`,
  `StripedWangSet.four_le_finrank_ker_incidenceLinMap`:
  partition-indicator kernel vectors in $\ker(\mu)$, linear independence, and
  $\dim \ker(\mu) \ge 4$.
* `StripedWangSet.indexedStripeIntMatrix`, `StripedWangSet.indexedAugmentedIntMatrix`,
  `StripedWangSet.determinesQuadWith_of_indexed_kernel`,
  `StripedWangSet.determinesQuadWith_of_indexed_kernel_maps`:
  row-indexed integer matrices and verification of `DeterminesQuadWith` from the kernel equation.
* `StripedWangSet.kernel_method_tfae` and pairwise `↔` theorems: five-way equivalence connecting
  $(-S_\mathcal{T} \mid \mathcal{M}_\mathcal{T})$ nullity/rank conditions over $\mathbb{R}$,
  integer kernel matrices $(M_{ABCD} \mid V \mid H)$ of rank $2$, and integer maps
  $\mathbf{v}, \mathbf{h}$ determining a non-collinear quadrilateral $ABDC$.
* `StripedWangSet.exists_nonneg_int_maps_of_determinesQuadWith`,
  `StripedWangSet.exists_ne_on_stripeClass_of_not_mem_span`,
  `StripedWangSet.exists_equalized_edge_of_mem_ker_not_mem_span`:
  nonnegative coordinate shifts and same-class edge color identification from extra kernel vectors.

## Source correspondence

* `main.tex`:
  - , :
    `StripedWangSet.stripeLinMap`, `StripedWangSet.incidenceLinMap`,
    `StripedWangSet.stripeIntMatrix`, `StripedWangSet.incidenceIntMatrix`,
    `StripedWangSet.augmentedIntMatrix`, `StripedWangSet.stripeLinMap_injective`,
    `StripedWangSet.mulVecLin_stripeIntMatrix`, `StripedWangSet.mulVecLin_incidenceIntMatrix`,
    `StripedWangSet.augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith`,
    `StripedWangSet.kernel_method_tfae`, `StripedWangSet.kernel_nullity_iff_rank_sub`,
    `StripedWangSet.kernel_rank_sub_iff_le_finrank_inf`,
    `StripedWangSet.kernel_le_finrank_inf_iff_exists_matrices`,
    `StripedWangSet.kernel_exists_matrices_iff_exists_quad`,
    `StripedWangSet.kernel_nullity_iff_le_finrank_inf`,
    `StripedWangSet.kernel_nullity_iff_exists_matrices`,
    `StripedWangSet.kernel_nullity_iff_exists_quad`,
    `StripedWangSet.kernel_rank_sub_iff_exists_matrices`,
    `StripedWangSet.kernel_rank_sub_iff_exists_quad`,
    `StripedWangSet.kernel_le_finrank_inf_iff_exists_quad`,
    `StripedWangSet.determinesQuadWith_of_indexed_kernel`.
  - Partition-indicator kernel basis and remarks (`main.tex` lines 2463–2541,
    ): `StripedWangSet.kHZero`, `StripedWangSet.kHOne`,
    `StripedWangSet.kVZero`, `StripedWangSet.kVOne`,
    `StripedWangSet.four_le_finrank_ker_incidenceLinMap`,
    `StripedWangSet.linearIndependent_partitionIndicators`,
    `StripedWangSet.four_le_finrank_ker_incidenceLinMap_of_part_nonempty`,
    `StripedWangSet.determinesQuadWith_shift_stripeClasses`,
    `StripedWangSet.augmentedIntMatrix_mul_add_partitionMatrix_transpose`,
    `StripedWangSet.exists_nonneg_int_maps_of_determinesQuadWith`,
    `StripedWangSet.mem_span_partitionIndicators_iff`,
    `StripedWangSet.exists_ne_on_stripeClass_of_not_mem_span`,
    `StripedWangSet.exists_equalized_edge_of_mem_ker_not_mem_span`,
    `StripedWangSet.exists_mem_ker_not_mem_span_of_four_lt_finrank`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Striped Wang tile linear transformations and integer matrices -/

namespace StripedWangSet

section LinearMapsAndMatrices

variable {I J : Type*} (S : StripedWangSet I J)

/-- The stripe-classification linear map `σ : (StripeType → R) →ₗ[R] (↥S.tiles → R)` sending
`f` to `fun t ↦ f (S.stripeTypeOf t.1)`. -/
noncomputable def stripeLinMap (R : Type*) [CommRing R] :
    (StripeType → R) →ₗ[R] (↥S.tiles → R) where
  toFun f t := f (S.stripeTypeOf t.1)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem stripeLinMap_def (R : Type*) [CommRing R] (f : StripeType → R) (t : ↥S.tiles) :
    S.stripeLinMap R f t = f (S.stripeTypeOf t.1) := rfl
@[simp, grind =] theorem stripeLinMap_apply (R : Type*) [CommRing R] (f : StripeType → R)
    (t : ↥S.tiles) : S.stripeLinMap R f t = f (S.stripeTypeOf t.1) := rfl

/-- The signed edge-incidence linear map `μ : (I ⊕ J → R) →ₗ[R] (↥S.tiles → R)` sending `g` to
`fun t ↦ g (Sum.inl t.1.east) + g (Sum.inr t.1.north) - g (Sum.inl t.1.west) -
g (Sum.inr t.1.south)`. -/
def incidenceLinMap (R : Type*) [CommRing R] : (I ⊕ J → R) →ₗ[R] (↥S.tiles → R) where
  toFun g t :=
    g (Sum.inl t.1.east) + g (Sum.inr t.1.north) - g (Sum.inl t.1.west) - g (Sum.inr t.1.south)
  map_add' _ _ := by ext; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem incidenceLinMap_def (R : Type*) [CommRing R] (g : I ⊕ J → R) (t : ↥S.tiles) :
    S.incidenceLinMap R g t = g (Sum.inl t.1.east) + g (Sum.inr t.1.north) -
      g (Sum.inl t.1.west) - g (Sum.inr t.1.south) := rfl
@[simp, grind =] theorem incidenceLinMap_apply (R : Type*) [CommRing R] (g : I ⊕ J → R)
    (t : ↥S.tiles) : S.incidenceLinMap R g t = g (Sum.inl t.1.east) + g (Sum.inr t.1.north) -
      g (Sum.inl t.1.west) - g (Sum.inr t.1.south) := rfl

/-- The `{0, 1}`-valued stripe indicator matrix `S_𝒯 : Matrix ↥S.tiles StripeType ℤ` with entry
`1` at `(t, s)` iff `S.stripeTypeOf t.1 = s`. -/
noncomputable def stripeIntMatrix : Matrix ↥S.tiles StripeType ℤ :=
  Matrix.of fun t s ↦ if S.stripeTypeOf t.1 = s then 1 else 0
theorem stripeIntMatrix_def :
    S.stripeIntMatrix = Matrix.of fun t s ↦ if S.stripeTypeOf t.1 = s then 1 else 0 := rfl
@[simp, grind =] theorem stripeIntMatrix_apply (t : ↥S.tiles) (s : StripeType) :
    S.stripeIntMatrix t s = if S.stripeTypeOf t.1 = s then 1 else 0 := rfl

/-- The `{-1, 0, 1}`-valued signed edge-incidence matrix `ℳ_𝒯 : Matrix ↥S.tiles (I ⊕ J) ℤ`. -/
noncomputable def incidenceIntMatrix : Matrix ↥S.tiles (I ⊕ J) ℤ :=
  indexedIncidenceIntMatrix (Subtype.val : ↥S.tiles → WangTile I J)
theorem incidenceIntMatrix_def [DecidableEq I] [DecidableEq J] :
    S.incidenceIntMatrix = Matrix.of fun t e ↦ match e with
      | Sum.inl i => (if t.1.east = i then 1 else 0) - (if t.1.west = i then 1 else 0)
      | Sum.inr j => (if t.1.north = j then 1 else 0) - (if t.1.south = j then 1 else 0) :=
  indexedIncidenceIntMatrix_eq Subtype.val
@[simp, grind =] theorem incidenceIntMatrix_inl [DecidableEq I] (t : ↥S.tiles) (i : I) :
    S.incidenceIntMatrix t (Sum.inl i) =
      (if t.1.east = i then 1 else 0) - (if t.1.west = i then 1 else 0) :=
  indexedIncidenceIntMatrix_inl Subtype.val t i
@[simp, grind =] theorem incidenceIntMatrix_inr [DecidableEq J] (t : ↥S.tiles) (j : J) :
    S.incidenceIntMatrix t (Sum.inr j) =
      (if t.1.north = j then 1 else 0) - (if t.1.south = j then 1 else 0) :=
  indexedIncidenceIntMatrix_inr Subtype.val t j

/-- The augmented integer matrix `(-S_𝒯 | ℳ_𝒯) : Matrix ↥S.tiles (StripeType ⊕ (I ⊕ J)) ℤ`
representing `μ ∘ π₂ - σ ∘ π₁`. -/
noncomputable def augmentedIntMatrix : Matrix ↥S.tiles (StripeType ⊕ (I ⊕ J)) ℤ :=
  Matrix.fromCols (-S.stripeIntMatrix) S.incidenceIntMatrix
theorem augmentedIntMatrix_def :
    S.augmentedIntMatrix = Matrix.fromCols (-S.stripeIntMatrix) S.incidenceIntMatrix := rfl
@[simp, grind =] theorem augmentedIntMatrix_inl (t : ↥S.tiles) (s : StripeType) :
    S.augmentedIntMatrix t (Sum.inl s) = -S.stripeIntMatrix t s := rfl
@[simp, grind =] theorem augmentedIntMatrix_inr (t : ↥S.tiles) (e : I ⊕ J) :
    S.augmentedIntMatrix t (Sum.inr e) = S.incidenceIntMatrix t e := rfl

/-- Over any commutative ring `R`, `S.stripeIntMatrix` mapped to `R` represents `S.stripeLinMap R`
via `Matrix.mulVecLin`. -/
theorem mulVecLin_stripeIntMatrix (R : Type*) [CommRing R] :
    (S.stripeIntMatrix.map (algebraMap ℤ R)).mulVecLin = S.stripeLinMap R :=
  LinearMap.ext fun f ↦ funext fun t ↦ by
    change (S.stripeIntMatrix.map (algebraMap ℤ R)).mulVec f t = f (S.stripeTypeOf t.1)
    simp [Matrix.mulVec, dotProduct]

/-- Over any commutative ring `R` and finite color sets `I, J`, `S.incidenceIntMatrix` mapped to
`R` represents `S.incidenceLinMap R` via `Matrix.mulVecLin`. -/
theorem mulVecLin_incidenceIntMatrix (R : Type*) [CommRing R] [Fintype I] [Fintype J] :
    (S.incidenceIntMatrix.map (algebraMap ℤ R)).mulVecLin = S.incidenceLinMap R := by
  classical
  refine LinearMap.ext fun g ↦ funext fun t ↦ ?_
  change (S.incidenceIntMatrix.map (algebraMap ℤ R)).mulVec g t = S.incidenceLinMap R g t
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    incidenceIntMatrix_inl, incidenceIntMatrix_inr, map_sub, sub_mul, Finset.sum_sub_distrib,
    apply_ite (algebraMap ℤ R), map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, incidenceLinMap_apply]
  ring

/-- Action of `(S.augmentedIntMatrix.map (algebraMap ℤ R)).mulVecLin` via `pullbackDiff`. -/
theorem mulVecLin_augmentedIntMatrix_apply (R : Type*) [CommRing R] [Fintype I] [Fintype J]
    (v : StripeType ⊕ (I ⊕ J) → R) :
    (S.augmentedIntMatrix.map (algebraMap ℤ R)).mulVecLin v =
      pullbackDiff (S.stripeLinMap R) (S.incidenceLinMap R) (v ∘ Sum.inl, v ∘ Sum.inr) := by
  have hneg : (-S.stripeIntMatrix).map (algebraMap ℤ R) =
      -(S.stripeIntMatrix.map (algebraMap ℤ R)) :=
    Matrix.ext fun i j ↦ map_neg (algebraMap ℤ R) (S.stripeIntMatrix i j)
  rw [augmentedIntMatrix_def, Matrix.fromCols_map, hneg, Matrix.mulVecLin_apply,
    Matrix.fromCols_mulVec, Matrix.neg_mulVec, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    S.mulVecLin_stripeIntMatrix R, S.mulVecLin_incidenceIntMatrix R, pullbackDiff_apply,
    sub_eq_neg_add]

/-- When all four stripe parts `S.part s` are non-empty, `S.stripeLinMap R` is injective over any
commutative ring `R`. -/
theorem stripeLinMap_injective (R : Type*) [CommRing R]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    Function.Injective (S.stripeLinMap R) := by
  intro g₁ g₂ hg; ext s
  obtain ⟨t, ht⟩ := hparts s
  have hmem : t ∈ S.tiles := S.part_subset_tiles s ht
  simpa [(S.mem_part_iff_stripeTypeOf hmem s).mp ht] using congrFun hg ⟨t, hmem⟩

end LinearMapsAndMatrices

/-! ### Canonical partition-indicator vectors in `ker(μ)` -/

section PartitionIndicators

variable {I J : Type*} (S : StripedWangSet I J)

/-- Indicator vector $k_{I_0} = \sum_{i \in I_0} e_i$ on `I ⊕ J`. -/
noncomputable def kHZero {R : Type*} [Zero R] [One R] : I ⊕ J → R := by
  classical exact Sum.elim (fun i ↦ if i ∈ S.hZeros then 1 else 0) (fun _ ↦ 0)

/-- Indicator vector $k_{I_1} = \sum_{i \in I_1} e_i$ on `I ⊕ J`. -/
noncomputable def kHOne {R : Type*} [Zero R] [One R] : I ⊕ J → R := by
  classical exact Sum.elim (fun i ↦ if i ∈ S.hOnes then 1 else 0) (fun _ ↦ 0)

/-- Indicator vector $k_{J_0} = \sum_{j \in J_0} e_j$ on `I ⊕ J`. -/
noncomputable def kVZero {R : Type*} [Zero R] [One R] : I ⊕ J → R := by
  classical exact Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ S.vZeros then 1 else 0)

/-- Indicator vector $k_{J_1} = \sum_{j \in J_1} e_j$ on `I ⊕ J`. -/
noncomputable def kVOne {R : Type*} [Zero R] [One R] : I ⊕ J → R := by
  classical exact Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ S.vOnes then 1 else 0)

theorem kHZero_def {R : Type*} [Zero R] [One R] [DecidablePred (· ∈ S.hZeros)] :
    (S.kHZero : I ⊕ J → R) = Sum.elim (fun i ↦ if i ∈ S.hZeros then 1 else 0) (fun _ ↦ 0) := by
  ext (i | j); · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rfl
theorem kHOne_def {R : Type*} [Zero R] [One R] [DecidablePred (· ∈ S.hOnes)] :
    (S.kHOne : I ⊕ J → R) = Sum.elim (fun i ↦ if i ∈ S.hOnes then 1 else 0) (fun _ ↦ 0) := by
  ext (i | j); · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rfl
theorem kVZero_def {R : Type*} [Zero R] [One R] [DecidablePred (· ∈ S.vZeros)] :
    (S.kVZero : I ⊕ J → R) = Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ S.vZeros then 1 else 0) := by
  ext (i | j); · rfl
  · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem kVOne_def {R : Type*} [Zero R] [One R] [DecidablePred (· ∈ S.vOnes)] :
    (S.kVOne : I ⊕ J → R) = Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ S.vOnes then 1 else 0) := by
  ext (i | j); · rfl
  · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] theorem kHZero_inl {R : Type*} [Zero R] [One R] (i : I)
    [Decidable (i ∈ S.hZeros)] :
    (S.kHZero : I ⊕ J → R) (Sum.inl i) = if i ∈ S.hZeros then 1 else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem kHZero_inr {R : Type*} [Zero R] [One R] (j : J) :
    (S.kHZero : I ⊕ J → R) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem kHOne_inl {R : Type*} [Zero R] [One R] (i : I) [Decidable (i ∈ S.hOnes)] :
    (S.kHOne : I ⊕ J → R) (Sum.inl i) = if i ∈ S.hOnes then 1 else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem kHOne_inr {R : Type*} [Zero R] [One R] (j : J) :
    (S.kHOne : I ⊕ J → R) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem kVZero_inl {R : Type*} [Zero R] [One R] (i : I) :
    (S.kVZero : I ⊕ J → R) (Sum.inl i) = 0 := rfl
@[simp, grind =] theorem kVZero_inr {R : Type*} [Zero R] [One R] (j : J)
    [Decidable (j ∈ S.vZeros)] :
    (S.kVZero : I ⊕ J → R) (Sum.inr j) = if j ∈ S.vZeros then 1 else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp, grind =] theorem kVOne_inl {R : Type*} [Zero R] [One R] (i : I) :
    (S.kVOne : I ⊕ J → R) (Sum.inl i) = 0 := rfl
@[simp, grind =] theorem kVOne_inr {R : Type*} [Zero R] [One R] (j : J) [Decidable (j ∈ S.vOnes)] :
    (S.kVOne : I ⊕ J → R) (Sum.inr j) = if j ∈ S.vOnes then 1 else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `S.kHZero` lies in `ker (S.incidenceLinMap R)`. -/
theorem kHZero_mem_ker_incidenceLinMap (R : Type*) [CommRing R] :
    (S.kHZero : I ⊕ J → R) ∈ LinearMap.ker (S.incidenceLinMap R) := by
  classical
  rw [LinearMap.mem_ker]; ext ⟨t, ht⟩
  rcases S.hasHorizStripes t ht with ⟨he0, hw0⟩ | ⟨he1, hw1⟩
  · simp [he0, hw0]
  · simp [S.mem_hZeros_iff_not_mem_hOnes.not.mpr (not_not.mpr he1),
      S.mem_hZeros_iff_not_mem_hOnes.not.mpr (not_not.mpr hw1)]

/-- `S.kHOne` lies in `ker (S.incidenceLinMap R)`. -/
theorem kHOne_mem_ker_incidenceLinMap (R : Type*) [CommRing R] :
    (S.kHOne : I ⊕ J → R) ∈ LinearMap.ker (S.incidenceLinMap R) := by
  classical
  rw [LinearMap.mem_ker]; ext ⟨t, ht⟩; simp [S.east_mem_hOnes_iff_west_mem_hOnes ht]

/-- `S.kVZero` lies in `ker (S.incidenceLinMap R)`. -/
theorem kVZero_mem_ker_incidenceLinMap (R : Type*) [CommRing R] :
    (S.kVZero : I ⊕ J → R) ∈ LinearMap.ker (S.incidenceLinMap R) := by
  classical
  rw [LinearMap.mem_ker]; ext ⟨t, ht⟩
  rcases S.hasVertStripes t ht with ⟨hn0, hs0⟩ | ⟨hn1, hs1⟩
  · simp [hn0, hs0]
  · simp [S.mem_vZeros_iff_not_mem_vOnes.not.mpr (not_not.mpr hn1),
      S.mem_vZeros_iff_not_mem_vOnes.not.mpr (not_not.mpr hs1)]

/-- `S.kVOne` lies in `ker (S.incidenceLinMap R)`. -/
theorem kVOne_mem_ker_incidenceLinMap (R : Type*) [CommRing R] :
    (S.kVOne : I ⊕ J → R) ∈ LinearMap.ker (S.incidenceLinMap R) := by
  classical
  rw [LinearMap.mem_ker]; ext ⟨t, ht⟩; simp [S.north_mem_vOnes_iff_south_mem_vOnes ht]

@[simp] theorem incidenceIntMatrix_mulVec_kHZero [Fintype I] [Fintype J] :
    S.incidenceIntMatrix.mulVec S.kHZero = 0 := by
  simpa using (LinearMap.congr_fun (S.mulVecLin_incidenceIntMatrix ℤ) S.kHZero).trans
    (LinearMap.mem_ker.mp (S.kHZero_mem_ker_incidenceLinMap ℤ))
@[simp] theorem incidenceIntMatrix_mulVec_kHOne [Fintype I] [Fintype J] :
    S.incidenceIntMatrix.mulVec S.kHOne = 0 := by
  simpa using (LinearMap.congr_fun (S.mulVecLin_incidenceIntMatrix ℤ) S.kHOne).trans
    (LinearMap.mem_ker.mp (S.kHOne_mem_ker_incidenceLinMap ℤ))
@[simp] theorem incidenceIntMatrix_mulVec_kVZero [Fintype I] [Fintype J] :
    S.incidenceIntMatrix.mulVec S.kVZero = 0 := by
  simpa using (LinearMap.congr_fun (S.mulVecLin_incidenceIntMatrix ℤ) S.kVZero).trans
    (LinearMap.mem_ker.mp (S.kVZero_mem_ker_incidenceLinMap ℤ))
@[simp] theorem incidenceIntMatrix_mulVec_kVOne [Fintype I] [Fintype J] :
    S.incidenceIntMatrix.mulVec S.kVOne = 0 := by
  simpa using (LinearMap.congr_fun (S.mulVecLin_incidenceIntMatrix ℤ) S.kVOne).trans
    (LinearMap.mem_ker.mp (S.kVOne_mem_ker_incidenceLinMap ℤ))

/-- When all four color classes `hZeros, hOnes, vZeros, vOnes` are non-empty, the four partition
indicator vectors `![S.kHZero, S.kHOne, S.kVZero, S.kVOne]` are linearly independent over any field
`K`. -/
theorem linearIndependent_partitionIndicators (K : Type*) [Field K]
    (hI₀ : S.hZeros.Nonempty) (hI₁ : S.hOnes.Nonempty)
    (hJ₀ : S.vZeros.Nonempty) (hJ₁ : S.vOnes.Nonempty) :
    LinearIndependent K ![(S.kHZero : I ⊕ J → K), S.kHOne, S.kVZero, S.kVOne] := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI₀; obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨j₀, hj₀⟩ := hJ₀; obtain ⟨j₁, hj₁⟩ := hJ₁
  have hi₀_not : i₀ ∉ S.hOnes := S.mem_hZeros_iff_not_mem_hOnes.mp hi₀
  have hi₁_not : i₁ ∉ S.hZeros := fun h ↦ S.mem_hZeros_iff_not_mem_hOnes.mp h hi₁
  have hj₀_not : j₀ ∉ S.vOnes := S.mem_vZeros_iff_not_mem_vOnes.mp hj₀
  have hj₁_not : j₁ ∉ S.vZeros := fun h ↦ S.mem_vZeros_iff_not_mem_vOnes.mp h hj₁
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h0 := congrFun hc (Sum.inl i₀); have h1 := congrFun hc (Sum.inl i₁)
  have h2 := congrFun hc (Sum.inr j₀); have h3 := congrFun hc (Sum.inr j₁)
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  fin_cases m
  · simpa [hi₀, hi₀_not] using h0
  · simpa [hi₁, hi₁_not] using h1
  · simpa [hj₀, hj₀_not] using h2
  · simpa [hj₁, hj₁_not] using h3

/-- Over finite color sets `I, J` with non-empty `hZeros, hOnes, vZeros, vOnes`, the kernel of
`S.incidenceLinMap K` has dimension at least `4` over any field `K`. -/
theorem four_le_finrank_ker_incidenceLinMap (K : Type*) [Field K] [Finite I] [Finite J]
    (hI₀ : S.hZeros.Nonempty) (hI₁ : S.hOnes.Nonempty)
    (hJ₀ : S.vZeros.Nonempty) (hJ₁ : S.vOnes.Nonempty) :
    4 ≤ Module.finrank K (LinearMap.ker (S.incidenceLinMap K)) := by
  let v : Fin 4 → LinearMap.ker (S.incidenceLinMap K) :=
    ![⟨S.kHZero, S.kHZero_mem_ker_incidenceLinMap K⟩,
      ⟨S.kHOne, S.kHOne_mem_ker_incidenceLinMap K⟩,
      ⟨S.kVZero, S.kVZero_mem_ker_incidenceLinMap K⟩,
      ⟨S.kVOne, S.kVOne_mem_ker_incidenceLinMap K⟩]
  have hcomp : (LinearMap.ker (S.incidenceLinMap K)).subtype ∘ v =
      ![(S.kHZero : I ⊕ J → K), S.kHOne, S.kVZero, S.kVOne] := by ext m; fin_cases m <;> rfl
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (LinearMap.ker (S.incidenceLinMap K)).subtype
      (hcomp.symm ▸ S.linearIndependent_partitionIndicators K hI₀ hI₁ hJ₀ hJ₁)
  simpa using hli.fintype_card_le_finrank

/-- When all four stripe parts `S.part s` are non-empty, `ker (S.incidenceLinMap K)` has dimension
at least `4` over any field `K`. -/
theorem four_le_finrank_ker_incidenceLinMap_of_part_nonempty (K : Type*) [Field K]
    [Finite I] [Finite J] (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    4 ≤ Module.finrank K (LinearMap.ker (S.incidenceLinMap K)) := by
  obtain ⟨t₀, ht₀⟩ := hparts .square; obtain ⟨t₁, ht₁⟩ := hparts .boxplus
  rw [S.part_square, S.square_def] at ht₀; rw [S.part_boxplus, S.boxplus_def] at ht₁
  exact S.four_le_finrank_ker_incidenceLinMap K
    ⟨t₀.east, ht₀.2.1⟩ ⟨t₁.east, ht₁.2.1⟩ ⟨t₀.north, ht₀.2.2.1⟩ ⟨t₁.north, ht₁.2.2.1⟩

end PartitionIndicators

/-! ### Row-indexed integer matrices for concrete Wang tile enumerations -/

section IndexedKernel

variable {I J ι : Type*} (S : StripedWangSet I J)

/-- Row-indexed `{0, 1}` stripe matrix `S_τ : Matrix ι (Fin 4) ℤ` associated to a tile family
`τ : ι → WangTile I J`, with columns ordered as `(square, boxminus, boxbar, boxplus)`. -/
noncomputable def indexedStripeIntMatrix (τ : ι → WangTile I J) : Matrix ι (Fin 4) ℤ :=
  Matrix.of fun k c ↦ if StripeType.equivFin4 (S.stripeTypeOf (τ k)) = c then 1 else 0

theorem indexedStripeIntMatrix_def (τ : ι → WangTile I J) :
    S.indexedStripeIntMatrix τ =
      Matrix.of fun k c ↦ if StripeType.equivFin4 (S.stripeTypeOf (τ k)) = c then 1 else 0 := rfl

@[simp, grind =] theorem indexedStripeIntMatrix_apply (τ : ι → WangTile I J) (k : ι) (c : Fin 4) :
    S.indexedStripeIntMatrix τ k c =
      if StripeType.equivFin4 (S.stripeTypeOf (τ k)) = c then 1 else 0 := rfl

/-- Computable matrix formula for `S.indexedStripeIntMatrix τ` when membership in `S.hOnes` and
`S.vOnes` is decidable. -/
theorem indexedStripeIntMatrix_eq (τ : ι → WangTile I J)
    [DecidablePred (· ∈ S.hOnes)] [DecidablePred (· ∈ S.vOnes)] :
    S.indexedStripeIntMatrix τ = Matrix.of fun k c ↦
      if (if (τ k).east ∈ S.hOnes then if (τ k).north ∈ S.vOnes then (3 : Fin 4) else 1
          else if (τ k).north ∈ S.vOnes then 2 else 0) = c then 1 else 0 := by
  ext k c; rw [indexedStripeIntMatrix_apply, S.stripeTypeOf_def]
  by_cases he : (τ k).east ∈ S.hOnes <;> by_cases hn : (τ k).north ∈ S.vOnes <;> simp [he, hn]

/-- Row-indexed augmented matrix `(-S_τ | ℳ_τ) : Matrix ι (Fin 4 ⊕ (I ⊕ J)) ℤ` associated to a
tile family `τ : ι → WangTile I J`. -/
noncomputable def indexedAugmentedIntMatrix (τ : ι → WangTile I J) :
    Matrix ι (Fin 4 ⊕ (I ⊕ J)) ℤ :=
  Matrix.fromCols (-S.indexedStripeIntMatrix τ) (indexedIncidenceIntMatrix τ)

theorem indexedAugmentedIntMatrix_def (τ : ι → WangTile I J) :
    S.indexedAugmentedIntMatrix τ =
      Matrix.fromCols (-S.indexedStripeIntMatrix τ) (indexedIncidenceIntMatrix τ) := rfl

/-- Computable matrix formula for `S.indexedAugmentedIntMatrix τ`. -/
theorem indexedAugmentedIntMatrix_eq (τ : ι → WangTile I J) [DecidableEq I] [DecidableEq J]
    [DecidablePred (· ∈ S.hOnes)] [DecidablePred (· ∈ S.vOnes)] :
    S.indexedAugmentedIntMatrix τ =
      Matrix.fromCols
        (-Matrix.of fun k c ↦
          if (if (τ k).east ∈ S.hOnes then if (τ k).north ∈ S.vOnes then (3 : Fin 4) else 1
              else if (τ k).north ∈ S.vOnes then 2 else 0) = c then 1 else 0)
        (Matrix.of fun k e ↦ match e with
          | Sum.inl i => (if (τ k).east = i then 1 else 0) - (if (τ k).west = i then 1 else 0)
          | Sum.inr j =>
              (if (τ k).north = j then 1 else 0) - (if (τ k).south = j then 1 else 0)) := by
  rw [S.indexedAugmentedIntMatrix_def, S.indexedStripeIntMatrix_eq]
  congr 1
  exact indexedIncidenceIntMatrix_eq τ

private lemma indexedAugmentedIntMatrix_mul_fromCols_transpose_apply [Fintype I] [Fintype J]
    (τ : ι → WangTile I J) (M_ABCD : Matrix (Fin 2) (Fin 4) ℤ)
    (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ) (k : ι) (r : Fin 2) :
    (S.indexedAugmentedIntMatrix τ *
        (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose) k r =
      V r (τ k).east + H r (τ k).north - V r (τ k).west - H r (τ k).south -
        M_ABCD r (StripeType.equivFin4 (S.stripeTypeOf (τ k))) := by
  classical
  simp only [indexedAugmentedIntMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply,
    indexedStripeIntMatrix_apply, indexedIncidenceIntMatrix_inl, indexedIncidenceIntMatrix_inr,
    neg_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- When `τ : ι → WangTile I J` enumerates `S.tiles` (`Set.range τ = S.tiles`), the row-indexed
kernel equation `(-S_τ | ℳ_τ) * (M_ABCD | V | H)ᵀ = 0` is equivalent to `S.DeterminesQuadWith`
for the integer columns of `V, H` and `M_ABCD`. -/
theorem determinesQuadWith_iff_indexed_kernel [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles)
    (M_ABCD : Matrix (Fin 2) (Fin 4) ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ) :
    S.indexedAugmentedIntMatrix τ * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 ↔
      S.DeterminesQuadWith (intPoint ∘ fun i ↦ (V 0 i, V 1 i))
        (intPoint ∘ fun j ↦ (H 0 j, H 1 j))
        (intPoint (M_ABCD 0 0, M_ABCD 1 0)) (intPoint (M_ABCD 0 1, M_ABCD 1 1))
        (intPoint (M_ABCD 0 2, M_ABCD 1 2)) (intPoint (M_ABCD 0 3, M_ABCD 1 3)) := by
  rw [S.determinesQuadWith_def]
  have hqv : ∀ s : StripeType,
      quadVertex (intPoint (M_ABCD 0 0, M_ABCD 1 0)) (intPoint (M_ABCD 0 1, M_ABCD 1 1))
        (intPoint (M_ABCD 0 2, M_ABCD 1 2)) (intPoint (M_ABCD 0 3, M_ABCD 1 3)) s =
        intPoint (M_ABCD 0 (StripeType.equivFin4 s), M_ABCD 1 (StripeType.equivFin4 s)) :=
    fun s ↦ by cases s <;> rfl
  constructor
  · intro hzero s t hts
    have ht : t ∈ S.tiles := S.part_subset_tiles s hts
    have htype : S.stripeTypeOf t = s := (S.mem_part_iff_stripeTypeOf ht s).mp hts
    obtain ⟨k, rfl⟩ : t ∈ Set.range τ := hτ.symm ▸ ht
    have h0 := congrFun (congrFun hzero k) 0; have h1 := congrFun (congrFun hzero k) 1
    rw [S.indexedAugmentedIntMatrix_mul_fromCols_transpose_apply, Matrix.zero_apply, htype,
      sub_eq_zero] at h0 h1
    rw [hqv s]; simp only [Function.comp_apply, ← map_add, ← map_sub, intPoint_inj]
    exact Prod.ext h0 h1
  · intro hd; ext k r
    rw [S.indexedAugmentedIntMatrix_mul_fromCols_transpose_apply, Matrix.zero_apply, sub_eq_zero]
    have ht : τ k ∈ S.tiles := hτ ▸ ⟨k, rfl⟩
    have heq := hd (S.stripeTypeOf (τ k)) (τ k) (S.mem_part_stripeTypeOf ht)
    rw [hqv (S.stripeTypeOf (τ k))] at heq
    simp only [Function.comp_apply, ← map_add, ← map_sub, intPoint_inj] at heq
    fin_cases r; · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq

/-- If `τ : ι → WangTile I J` enumerates `S.tiles` (`Set.range τ = S.tiles`) and an integer matrix
`(M_ABCD | V | H)` lies in the right kernel of `S.indexedAugmentedIntMatrix τ`, then `S` determines
the quadrilateral formed by the four columns of `M_ABCD` via the columns of `V` and `H`. -/
theorem determinesQuadWith_of_indexed_kernel [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles)
    {M_ABCD : Matrix (Fin 2) (Fin 4) ℤ} {V : Matrix (Fin 2) I ℤ} {H : Matrix (Fin 2) J ℤ}
    (hker : S.indexedAugmentedIntMatrix τ *
      (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0) :
    S.DeterminesQuadWith (intPoint ∘ fun i ↦ (V 0 i, V 1 i)) (intPoint ∘ fun j ↦ (H 0 j, H 1 j))
      (intPoint (M_ABCD 0 0, M_ABCD 1 0)) (intPoint (M_ABCD 0 1, M_ABCD 1 1))
      (intPoint (M_ABCD 0 2, M_ABCD 1 2)) (intPoint (M_ABCD 0 3, M_ABCD 1 3)) :=
  (S.determinesQuadWith_iff_indexed_kernel hτ M_ABCD V H).mp hker

/-- Map-based specialization of `determinesQuadWith_of_indexed_kernel` for explicit lattice maps
`vv : I → ℤ × ℤ`, `hh : J → ℤ × ℤ`, and vertices `A, B, C, D : ℤ × ℤ`. -/
theorem determinesQuadWith_of_indexed_kernel_maps [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles)
    {vv : I → ℤ × ℤ} {hh : J → ℤ × ℤ} {A B C D : ℤ × ℤ}
    (hker : S.indexedAugmentedIntMatrix τ *
      (Matrix.fromCols (quadFin4Matrix A B C D)
        (Matrix.fromCols (pairIntMatrix vv) (pairIntMatrix hh))).transpose = 0) :
    S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
      (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  S.determinesQuadWith_of_indexed_kernel hτ hker

end IndexedKernel

/-! ### The kernel method: five-way equivalence -/

section KernelMethod

variable {I J : Type*} (S : StripedWangSet I J)

private lemma exists_pos_nat_smul_eq_intCast {α : Type*} [Finite α] (u : α → ℚ) :
    ∃ (D : ℕ) (z : α → ℤ), 0 < D ∧ ∀ a : α, (z a : ℚ) = (D : ℚ) * u a := by
  cases nonempty_fintype α
  let D : ℕ := ∏ a : α, (u a).den
  refine ⟨D, fun a ↦ ((D / (u a).den : ℕ) : ℤ) * (u a).num,
    Finset.prod_pos fun a _ ↦ (u a).den_pos, fun a ↦ ?_⟩
  have hmul : (D / (u a).den) * (u a).den = D :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  have h1 : ((((D / (u a).den : ℕ) : ℤ) * (u a).num : ℤ) : ℚ) =
      ((D / (u a).den : ℕ) : ℚ) * ((u a).num : ℚ) := by push_cast; rfl
  rw [h1, ← Rat.mul_den_eq_num (u a)]
  calc ((D / (u a).den : ℕ) : ℚ) * (u a * ((u a).den : ℚ))
      = (((D / (u a).den) * (u a).den : ℕ) : ℚ) * u a := by push_cast; ring
    _ = (D : ℚ) * u a := by rw [hmul]

/-- Entrywise formula for `S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H))ᵀ`
at tile `t` and row `r`. -/
theorem augmentedIntMatrix_mul_fromCols_transpose_apply [Fintype I] [Fintype J]
    (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ)
    (t : ↥S.tiles) (r : Fin 2) :
    (S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose) t r =
      V r t.1.east + H r t.1.north - V r t.1.west - H r t.1.south -
        M_ABCD r (S.stripeTypeOf t.1) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    augmentedIntMatrix_inl, augmentedIntMatrix_inr, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, stripeIntMatrix_apply, incidenceIntMatrix_inl,
    incidenceIntMatrix_inr, neg_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The matrix kernel equation
`S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H))ᵀ = 0` holds if and only if
the integer column maps of `V` and `H` determine the quadrilateral formed by the four columns of
`M_ABCD`. -/
theorem augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith [Fintype I] [Fintype J]
    (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ) :
    S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 ↔
      S.DeterminesQuadWith (intPoint ∘ fun i ↦ (V 0 i, V 1 i))
        (intPoint ∘ fun j ↦ (H 0 j, H 1 j))
        (intPoint (M_ABCD 0 .square, M_ABCD 1 .square))
        (intPoint (M_ABCD 0 .boxminus, M_ABCD 1 .boxminus))
        (intPoint (M_ABCD 0 .boxbar, M_ABCD 1 .boxbar))
        (intPoint (M_ABCD 0 .boxplus, M_ABCD 1 .boxplus)) := by
  let e := StripeType.equivFin4.symm.sumCongr (Equiv.refl (I ⊕ J))
  let M4 := M_ABCD.submatrix id StripeType.equivFin4.symm
  have h1 : S.augmentedIntMatrix.submatrix id e =
      S.indexedAugmentedIntMatrix (Subtype.val : ↥S.tiles → WangTile I J) := by
    ext t (c | x)
    · simp [e, indexedAugmentedIntMatrix_def, StripeType.equivFin4.eq_symm_apply]
    · rfl
  have h2 : (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).submatrix id e =
      Matrix.fromCols M4 (Matrix.fromCols V H) := by ext r (c | x) <;> rfl
  have hmul : S.indexedAugmentedIntMatrix (Subtype.val : ↥S.tiles → WangTile I J) *
      (Matrix.fromCols M4 (Matrix.fromCols V H)).transpose =
      S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose := by
    rw [← h1, ← h2, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]; rfl
  rw [← hmul, S.determinesQuadWith_iff_indexed_kernel Subtype.range_val M4 V H]
  rfl

private lemma finrank_ker_augmented_eq_pullback (K : Type*) [Field K] [Fintype I] [Fintype J] :
    Module.finrank K (LinearMap.ker (S.augmentedIntMatrix.map (algebraMap ℤ K)).mulVecLin) =
      Module.finrank K (LinearMap.ker (pullbackDiff (S.stripeLinMap K) (S.incidenceLinMap K))) := by
  let e := LinearEquiv.sumArrowLequivProdArrow StripeType (I ⊕ J) K K
  have hcomp : (S.augmentedIntMatrix.map (algebraMap ℤ K)).mulVecLin =
      (pullbackDiff (S.stripeLinMap K) (S.incidenceLinMap K)).comp e.toLinearMap := by
    ext v t; exact congrFun (S.mulVecLin_augmentedIntMatrix_apply K v) t
  rw [hcomp]
  exact LinearEquiv.finrank_eq (e.ofSubmodules _ _ (by ext x; simp [LinearMap.mem_ker]))

private lemma finrank_range_augmented_eq_pullback (K : Type*) [Field K] [Fintype I] [Fintype J] :
    Module.finrank K (LinearMap.range (S.augmentedIntMatrix.map (algebraMap ℤ K)).mulVecLin) =
      Module.finrank K
        (LinearMap.range (pullbackDiff (S.stripeLinMap K) (S.incidenceLinMap K))) := by
  let e := LinearEquiv.sumArrowLequivProdArrow StripeType (I ⊕ J) K K
  have hcomp : (S.augmentedIntMatrix.map (algebraMap ℤ K)).mulVecLin =
      (pullbackDiff (S.stripeLinMap K) (S.incidenceLinMap K)).comp e.toLinearMap := by
    ext v t; exact congrFun (S.mulVecLin_augmentedIntMatrix_apply K v) t
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]

private lemma rank_intCast_real_eq_rat {m n : Type*} [Finite m] [Fintype n] (B : Matrix m n ℤ) :
    (B.map (Int.cast : ℤ → ℝ)).rank = (B.map (Int.cast : ℤ → ℚ)).rank := by
  have hmap : B.map (Int.cast : ℤ → ℝ) = (B.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) := by
    ext i j; simp
  rw [hmap, Matrix.rank_map]

/-- Equivalence `(i) ↔ (ii)` of the kernel method:
`nullity(-S_𝒯 | ℳ_𝒯) - nullity(ℳ_𝒯) ≥ 2` iff `rank(-S_𝒯 | ℳ_𝒯) - rank(ℳ_𝒯) ≤ 2`. -/
theorem kernel_nullity_iff_rank_sub [Fintype I] [Fintype J] :
    (2 : ℤ) ≤ (Module.finrank ℝ
        (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) : ℤ) ↔
      (Module.finrank ℝ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) : ℤ) ≤ 2 := by
  have hker := S.finrank_ker_augmented_eq_pullback ℝ
  have hrange := S.finrank_range_augmented_eq_pullback ℝ
  have hcast : (algebraMap ℤ ℝ : ℤ → ℝ) = (Int.cast : ℤ → ℝ) := rfl
  rw [hcast] at hker hrange
  have hdim : Module.finrank ℝ (StripeType → ℝ) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, StripeType.card]
  have hp := pullback_nullity_sub_iff_rank_sub (S.stripeLinMap ℝ) (S.incidenceLinMap ℝ) 2
  rw [hdim] at hp
  omega

/-- Equivalence `(ii) ↔ (iii)` of the kernel method when all four stripe parts are non-empty:
`rank(-S_𝒯 | ℳ_𝒯) - rank(ℳ_𝒯) ≤ 2` iff `2 ≤ dim(Im(μ) ∩ Im(σ))`. -/
theorem kernel_rank_sub_iff_le_finrank_inf [Fintype I] [Fintype J]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (Module.finrank ℝ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
      (Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) : ℤ) ≤ 2 ↔
      2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
        LinearMap.range (S.stripeLinMap ℝ)) := by
  have hrange := S.finrank_range_augmented_eq_pullback ℝ
  have hcast : (algebraMap ℤ ℝ : ℤ → ℝ) = (Int.cast : ℤ → ℝ) := rfl
  rw [hcast] at hrange
  have hdim : Module.finrank ℝ (StripeType → ℝ) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, StripeType.card]
  have hp := pullback_rank_sub_iff_le_finrank_inf (S.stripeLinMap_injective ℝ hparts)
    (S.incidenceLinMap ℝ) 2
  rw [hdim, inf_comm] at hp
  omega

/-- Equivalence `(ii) ↔ (iv)` of the kernel method via rational rank descent and denominator
clearing. -/
theorem kernel_rank_sub_iff_exists_matrices [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (Module.finrank ℝ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
      (Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) : ℤ) ≤ 2 ↔
      ∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ),
        (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
        S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 := by
  have haug_rk :
      Module.finrank ℝ (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Module.finrank ℚ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℚ)).mulVecLin) :=
    rank_intCast_real_eq_rat S.augmentedIntMatrix
  have hinc_rk :
      Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) =
      Module.finrank ℚ (LinearMap.range (S.incidenceLinMap ℚ)) := by
    rw [← S.mulVecLin_incidenceIntMatrix ℝ, ← S.mulVecLin_incidenceIntMatrix ℚ]
    exact rank_intCast_real_eq_rat S.incidenceIntMatrix
  have hrangeQ := S.finrank_range_augmented_eq_pullback ℚ
  have hcastQ : (algebraMap ℤ ℚ : ℤ → ℚ) = (Int.cast : ℤ → ℚ) := rfl
  rw [hcastQ] at hrangeQ
  have hdimQ : Module.finrank ℚ (StripeType → ℚ) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, StripeType.card]
  have hpQ := pullback_rank_sub_iff_exists_submodule (S.stripeLinMap_injective ℚ hparts)
    (S.incidenceLinMap ℚ) 2
  rw [hdimQ] at hpQ
  let π₁ := LinearMap.fst ℚ (StripeType → ℚ) (I ⊕ J → ℚ)
  constructor
  · intro hrk
    obtain ⟨X', hX'le, hX'dim, hX'fst⟩ := hpQ.mp (by omega)
    let b : Module.Basis (Fin 2) ℚ X' := (Module.finBasis ℚ X').reindex (finCongr hX'dim)
    let w : Fin 2 → StripeType ⊕ (I ⊕ J) → ℚ := fun r ↦ Sum.elim (b r).1.1 (b r).1.2
    obtain ⟨D₀, z₀, hD₀, hz₀⟩ := exists_pos_nat_smul_eq_intCast (w 0)
    obtain ⟨D₁, z₁, hD₁, hz₁⟩ := exists_pos_nat_smul_eq_intCast (w 1)
    let D : Fin 2 → ℕ := ![D₀, D₁]; let z : Fin 2 → StripeType ⊕ (I ⊕ J) → ℤ := ![z₀, z₁]
    have hDz : ∀ r : Fin 2, 0 < D r ∧ ∀ c, (z r c : ℚ) = (D r : ℚ) * w r c := fun r ↦ by
      fin_cases r; · exact ⟨hD₀, hz₀⟩
      · exact ⟨hD₁, hz₁⟩
    let M_ABCD : Matrix (Fin 2) StripeType ℤ := Matrix.of fun r s ↦ z r (Sum.inl s)
    let V : Matrix (Fin 2) I ℤ := Matrix.of fun r i ↦ z r (Sum.inr (Sum.inl i))
    let H : Matrix (Fin 2) J ℤ := Matrix.of fun r j ↦ z r (Sum.inr (Sum.inr j))
    let W : Matrix (Fin 2) (StripeType ⊕ (I ⊕ J)) ℤ :=
      Matrix.fromCols M_ABCD (Matrix.fromCols V H)
    have hW_apply : ∀ r c, W r c = z r c := by rintro r (s | (i | j)) <;> rfl
    refine ⟨M_ABCD, V, H, ?_, ?_⟩
    · rw [rank_intCast_real_eq_rat M_ABCD, Matrix.rank_eq_finrank_span_row]
      let x0 : Fin 2 → (StripeType → ℚ) × (I ⊕ J → ℚ) := fun r ↦ (b r).1
      have hb_span : X' = Submodule.span ℚ (Set.range x0) := by
        have hsub := congrArg (Submodule.map X'.subtype) b.span_eq
        rw [LinearMap.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
          at hsub
        exact hsub.symm
      have hfst_span : X'.map π₁ = Submodule.span ℚ (Set.range fun r : Fin 2 ↦ (x0 r).1) := by
        conv_lhs => rw [hb_span]
        rw [LinearMap.map_span, ← Set.range_comp]; rfl
      have hspan_eq : Submodule.span ℚ (Set.range (M_ABCD.map (Int.cast : ℤ → ℚ)).row) =
          X'.map π₁ := by
        rw [hfst_span]; apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
          rw [show (M_ABCD.map (Int.cast : ℤ → ℚ)).row r = (D r : ℚ) • (x0 r).1 from
            funext fun s ↦ (hDz r).2 (Sum.inl s)]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
          have hD_ne : (D r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hDz r).1.ne'
          have hrow : (x0 r).1 = (D r : ℚ)⁻¹ • (M_ABCD.map (Int.cast : ℤ → ℚ)).row r := by
            ext s; change w r (Sum.inl s) = (D r : ℚ)⁻¹ * (z r (Sum.inl s) : ℚ)
            rw [(hDz r).2 (Sum.inl s), inv_mul_cancel_left₀ hD_ne]
          dsimp only; rw [hrow]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      rw [hspan_eq, hX'fst]
    · ext t r; apply Int.cast_injective (α := ℚ); rw [Matrix.zero_apply, Int.cast_zero]
      have hpull : pullbackDiff (S.stripeLinMap ℚ) (S.incidenceLinMap ℚ) (b r).1 = 0 :=
        LinearMap.mem_ker.mp (hX'le (b r).2)
      have hmulQ := congrFun (S.mulVecLin_augmentedIntMatrix_apply ℚ (w r)) t
      change ((S.augmentedIntMatrix.map (algebraMap ℤ ℚ)).mulVecLin (w r)) t =
        pullbackDiff (S.stripeLinMap ℚ) (S.incidenceLinMap ℚ) (b r).1 t at hmulQ
      rw [hpull, Pi.zero_apply] at hmulQ
      have hcast_entry : (((S.augmentedIntMatrix * W.transpose) t r : ℤ) : ℚ) =
          (D r : ℚ) * ((S.augmentedIntMatrix.map (algebraMap ℤ ℚ)).mulVecLin (w r) t) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hW_apply, Int.cast_sum, Int.cast_mul,
          (hDz r).2, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
          Matrix.map_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        change (S.augmentedIntMatrix t c : ℚ) * ((D r : ℚ) * w r c) =
          (D r : ℚ) * ((S.augmentedIntMatrix t c : ℚ) * w r c); ring
      rw [hcast_entry, hmulQ, mul_zero]
  · rintro ⟨M_ABCD, V, H, hrank, hzero⟩
    let W : Matrix (Fin 2) (StripeType ⊕ (I ⊕ J)) ℤ :=
      Matrix.fromCols M_ABCD (Matrix.fromCols V H)
    let x : Fin 2 → (StripeType → ℚ) × (I ⊕ J → ℚ) := fun r ↦
      (fun s ↦ (M_ABCD r s : ℚ), fun e ↦ ((Matrix.fromCols V H) r e : ℚ))
    let X' : Submodule ℚ ((StripeType → ℚ) × (I ⊕ J → ℚ)) := Submodule.span ℚ (Set.range x)
    have hX'le : X' ≤ pullbackSubmodule (S.stripeLinMap ℚ) (S.incidenceLinMap ℚ) := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, pullbackSubmodule_def, LinearMap.mem_ker]; ext t
      have hmulQ := congrFun (S.mulVecLin_augmentedIntMatrix_apply ℚ (fun c ↦ (W r c : ℚ))) t
      change ((S.augmentedIntMatrix.map (algebraMap ℤ ℚ)).mulVecLin (fun c ↦ (W r c : ℚ))) t =
        pullbackDiff (S.stripeLinMap ℚ) (S.incidenceLinMap ℚ) (x r) t at hmulQ
      rw [← hmulQ]
      have ht0 := congrArg (Int.cast (R := ℚ)) (congrFun (congrFun hzero t) r)
      simpa [W, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using ht0
    have hfst_eq : X'.map π₁ =
        Submodule.span ℚ (Set.range (M_ABCD.map (Int.cast : ℤ → ℚ)).row) := by
      rw [LinearMap.map_span, ← Set.range_comp]; rfl
    have hX'fst : Module.finrank ℚ ↥(X'.map π₁) = 2 := by
      rw [hfst_eq, ← Matrix.rank_eq_finrank_span_row, ← rank_intCast_real_eq_rat M_ABCD, hrank]
    have hX'dim : Module.finrank ℚ X' = 2 := by
      classical
      have hsub : Set.range x = ↑(Finset.univ.image x) := by simp
      have hle_top : Module.finrank ℚ X' ≤ 2 := by
        rw [show X' = Submodule.span ℚ (↑(Finset.univ.image x) : Set _) by rw [← hsub]]
        exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
      have hge : 2 ≤ Module.finrank ℚ X' := hX'fst ▸ Submodule.finrank_map_le π₁ X'
      omega
    have hrkQ := hpQ.mpr ⟨X', hX'le, hX'dim, hX'fst⟩
    omega

/-- Equivalence `(iii) ↔ (iv)` of the kernel method. -/
theorem kernel_le_finrank_inf_iff_exists_matrices [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
        LinearMap.range (S.stripeLinMap ℝ)) ↔
      ∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ),
        (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
        S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 :=
  (S.kernel_rank_sub_iff_le_finrank_inf hparts).symm.trans
    (S.kernel_rank_sub_iff_exists_matrices hparts)

/-- Equivalence `(iv) ↔ (v)` of the kernel method: integer kernel matrices `(M_ABCD | V | H)` with
`rank(M_ABCD) = 2` correspond to integer maps `vv, hh` and non-collinear lattice points
`A, B, C, D` such that `S` determines `ABDC`. -/
theorem kernel_exists_matrices_iff_exists_quad [Fintype I] [Fintype J] :
    (∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ),
        (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
        S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0) ↔
      ∃ (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ),
        ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} :
          Set (ℝ × ℝ)) ∧
        S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
          (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  ⟨fun ⟨M_ABCD, V, H, hrank, hzero⟩ ↦ ⟨fun i ↦ (V 0 i, V 1 i), fun j ↦ (H 0 j, H 1 j),
      (M_ABCD 0 .square, M_ABCD 1 .square), (M_ABCD 0 .boxminus, M_ABCD 1 .boxminus),
      (M_ABCD 0 .boxbar, M_ABCD 1 .boxbar), (M_ABCD 0 .boxplus, M_ABCD 1 .boxplus),
      (rank_map_intCast_eq_two_iff_not_areCollinearSet M_ABCD).mp hrank,
      (S.augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith M_ABCD V H).mp hzero⟩,
    fun ⟨vv, hh, A, B, C, D, hncol, hd⟩ ↦ ⟨quadStripeMatrix A B C D, pairIntMatrix vv,
      pairIntMatrix hh, (rank_quadStripeMatrix_map_intCast_eq_two_iff A B C D).mpr hncol,
      (S.augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith
        (quadStripeMatrix A B C D) (pairIntMatrix vv) (pairIntMatrix hh)).mpr hd⟩⟩

/-- Equivalence `(i) ↔ (iii)` of the kernel method. -/
theorem kernel_nullity_iff_le_finrank_inf [Fintype I] [Fintype J]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (2 : ℤ) ≤ (Module.finrank ℝ
        (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) : ℤ) ↔
      2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
        LinearMap.range (S.stripeLinMap ℝ)) :=
  S.kernel_nullity_iff_rank_sub.trans (S.kernel_rank_sub_iff_le_finrank_inf hparts)

/-- Equivalence `(i) ↔ (iv)` of the kernel method. -/
theorem kernel_nullity_iff_exists_matrices [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (2 : ℤ) ≤ (Module.finrank ℝ
        (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) : ℤ) ↔
      ∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ),
        (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
        S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0 :=
  S.kernel_nullity_iff_rank_sub.trans (S.kernel_rank_sub_iff_exists_matrices hparts)

/-- Equivalence `(i) ↔ (v)` of the kernel method. -/
theorem kernel_nullity_iff_exists_quad [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (2 : ℤ) ≤ (Module.finrank ℝ
        (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) : ℤ) ↔
      ∃ (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ),
        ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} :
          Set (ℝ × ℝ)) ∧ S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
            (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  (S.kernel_nullity_iff_exists_matrices hparts).trans S.kernel_exists_matrices_iff_exists_quad

/-- Equivalence `(ii) ↔ (v)` of the kernel method. -/
theorem kernel_rank_sub_iff_exists_quad [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    (Module.finrank ℝ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
      (Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) : ℤ) ≤ 2 ↔
      ∃ (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ),
        ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} :
          Set (ℝ × ℝ)) ∧ S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
            (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
  (S.kernel_rank_sub_iff_exists_matrices hparts).trans S.kernel_exists_matrices_iff_exists_quad

/-- Equivalence `(iii) ↔ (v)` of the kernel method. -/
theorem kernel_le_finrank_inf_iff_exists_quad [Finite I] [Finite J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
        LinearMap.range (S.stripeLinMap ℝ)) ↔
      ∃ (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ),
        ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} :
          Set (ℝ × ℝ)) ∧ S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
            (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  exact (S.kernel_le_finrank_inf_iff_exists_matrices hparts).trans
    S.kernel_exists_matrices_iff_exists_quad

/-- Five-way `List.TFAE` equivalence of the kernel method for a finite striped Wang tile set `S`
whose four stripe parts `S.part s` are all non-empty. -/
theorem kernel_method_tfae [Fintype I] [Fintype J] [Finite ↥S.tiles]
    (hparts : ∀ s : StripeType, (S.part s).Nonempty) :
    [ (2 : ℤ) ≤ (Module.finrank ℝ
        (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) : ℤ),
      (Module.finrank ℝ
        (LinearMap.range (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.range (S.incidenceLinMap ℝ)) : ℤ) ≤ 2,
      2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
        LinearMap.range (S.stripeLinMap ℝ)),
      ∃ (M_ABCD : Matrix (Fin 2) StripeType ℤ) (V : Matrix (Fin 2) I ℤ) (H : Matrix (Fin 2) J ℤ),
        (M_ABCD.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
        S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (Matrix.fromCols V H)).transpose = 0,
      ∃ (vv : I → ℤ × ℤ) (hh : J → ℤ × ℤ) (A B C D : ℤ × ℤ),
        ¬ AreCollinearSet ({(0, 0), intPoint A, intPoint B, intPoint C, intPoint D} :
          Set (ℝ × ℝ)) ∧ S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
            (intPoint A) (intPoint B) (intPoint C) (intPoint D) ].TFAE := by
  refine List.tfae_of_forall
    (b := 2 ≤ Module.finrank ℝ ↥(LinearMap.range (S.incidenceLinMap ℝ) ⊓
      LinearMap.range (S.stripeLinMap ℝ))) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact S.kernel_nullity_iff_le_finrank_inf hparts
  · exact S.kernel_rank_sub_iff_le_finrank_inf hparts
  · exact Iff.rfl
  · exact (S.kernel_le_finrank_inf_iff_exists_matrices hparts).symm
  · exact (S.kernel_le_finrank_inf_iff_exists_quad hparts).symm

end KernelMethod

/-! ### Nonnegative shifts and extra-kernel edge identifications -/

section Remarks

variable {I J : Type*} (S : StripedWangSet I J)

/-- Shifting `vv` by constants on `S.hZeros` and `S.hOnes` and `hh` by constants on `S.vZeros` and
`S.vOnes` preserves `S.DeterminesQuadWith`. -/
theorem determinesQuadWith_shift_stripeClasses {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ}
    {A B C D : ℝ × ℝ} (hd : S.DeterminesQuadWith vv hh A B C D)
    (cI₀ cI₁ cJ₀ cJ₁ : ℝ × ℝ) [DecidablePred (· ∈ S.hOnes)] [DecidablePred (· ∈ S.vOnes)] :
    S.DeterminesQuadWith (fun x ↦ vv x + if x ∈ S.hOnes then cI₁ else cI₀)
      (fun y ↦ hh y + if y ∈ S.vOnes then cJ₁ else cJ₀) A B C D := by
  rw [S.determinesQuadWith_def] at hd ⊢; intro s t hts
  have ht : t ∈ S.tiles := S.part_subset_tiles s hts
  have hh_iff := S.east_mem_hOnes_iff_west_mem_hOnes ht
  have hv_iff := S.north_mem_vOnes_iff_south_mem_vOnes ht
  have hdiff : (vv t.east + if t.east ∈ S.hOnes then cI₁ else cI₀) +
      (hh t.north + if t.north ∈ S.vOnes then cJ₁ else cJ₀) -
      (vv t.west + if t.west ∈ S.hOnes then cI₁ else cI₀) -
      (hh t.south + if t.south ∈ S.vOnes then cJ₁ else cJ₀) =
      vv t.east + hh t.north - vv t.west - hh t.south := by
    by_cases he : t.east ∈ S.hOnes <;> by_cases hn : t.north ∈ S.vOnes
    · simp only [he, hn, hh_iff.mp he, hv_iff.mp hn, ↓reduceIte]; abel
    · simp only [he, hn, hh_iff.mp he, mt hv_iff.mpr hn, ↓reduceIte]; abel
    · simp only [he, hn, mt hh_iff.mpr he, hv_iff.mp hn, ↓reduceIte]; abel
    · simp only [he, hn, mt hh_iff.mpr he, mt hv_iff.mpr hn, ↓reduceIte]; abel
  rw [hdiff]; exact hd s t hts

/-- Adding `P * K₁` (where `K₁` has rows `kHZero, kHOne, kVZero, kVOne`) to the `(V | H)` block
preserves membership in the right kernel of `S.augmentedIntMatrix`. -/
theorem augmentedIntMatrix_mul_add_partitionMatrix_transpose [Fintype I] [Fintype J]
    {M_ABCD : Matrix (Fin 2) StripeType ℤ} {VH : Matrix (Fin 2) (I ⊕ J) ℤ}
    (hker : S.augmentedIntMatrix * (Matrix.fromCols M_ABCD VH).transpose = 0)
    (P : Matrix (Fin 2) (Fin 4) ℤ) :
    S.augmentedIntMatrix * (Matrix.fromCols M_ABCD
      (VH + P * Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne])).transpose =
      0 := by
  let K₁ : Matrix (Fin 4) (I ⊕ J) ℤ :=
    Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne]
  have hK₁ : S.incidenceIntMatrix * K₁.transpose = 0 := by
    ext t m; refine congrFun (?_ : S.incidenceIntMatrix.mulVec (K₁ m) = 0) t
    fin_cases m
    · exact S.incidenceIntMatrix_mulVec_kHZero
    · exact S.incidenceIntMatrix_mulVec_kHOne
    · exact S.incidenceIntMatrix_mulVec_kVZero
    · exact S.incidenceIntMatrix_mulVec_kVOne
  have hsplit : Matrix.fromCols M_ABCD (VH + P * K₁) =
      Matrix.fromCols M_ABCD VH + Matrix.fromCols 0 (P * K₁) := by ext r (s | e) <;> simp
  rw [hsplit, Matrix.transpose_add, Matrix.mul_add, hker, zero_add, S.augmentedIntMatrix_def,
    Matrix.transpose_fromCols, Matrix.transpose_zero, Matrix.transpose_mul,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, ← Matrix.mul_assoc, hK₁,
    Matrix.zero_mul]

private lemma exists_min_shift_on_set {α : Type*} [Finite α] (E : Set α) (f : α → ℤ) :
    ∃ c : ℤ, (∀ x ∈ E, 0 ≤ f x + c) ∧
      (E.Nonempty → (∃ x ∈ E, f x + c = 0) ∧
        ∀ d : ℤ, (∀ x ∈ E, 0 ≤ f x + d) → c ≤ d) := by
  cases nonempty_fintype α; classical
  let F : Finset α := Finset.univ.filter (· ∈ E)
  by_cases hE : E.Nonempty
  · have hF : F.Nonempty := by
      rcases hE with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let m : ℤ := (F.image f).min' (hF.image f)
    refine ⟨-m, fun x hx ↦ ?_, fun _ ↦ ⟨?_, fun d hd ↦ ?_⟩⟩
    · have hm : m ≤ f x := Finset.min'_le _ _ (Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
      omega
    · obtain ⟨x₀, hx₀F, hfx₀⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image f) (hF.image f))
      exact ⟨x₀, (Finset.mem_filter.mp hx₀F).2, by omega⟩
    · obtain ⟨x₀, hx₀F, hfx₀⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image f) (hF.image f))
      have hd₀ := hd x₀ (Finset.mem_filter.mp hx₀F).2
      omega
  · exact ⟨0, fun x hx ↦ (hE ⟨x, hx⟩).elim, fun h ↦ (hE h).elim⟩

private lemma mul_partitionMatrix_inl (P : Matrix (Fin 2) (Fin 4) ℤ) (r : Fin 2) (i : I)
    [Decidable (i ∈ S.hOnes)] :
    (P * Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne]) r (Sum.inl i) =
      if i ∈ S.hOnes then P r 1 else P r 0 := by
  classical
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  by_cases hi : i ∈ S.hOnes
  · have hnot : i ∉ S.hZeros := fun hz ↦ (S.mem_hZeros_iff_not_mem_hOnes.mp hz) hi
    simp [hi, hnot]
  · have hz : i ∈ S.hZeros := S.mem_hZeros_iff_not_mem_hOnes.mpr hi
    simp [hi, hz]

private lemma mul_partitionMatrix_inr (P : Matrix (Fin 2) (Fin 4) ℤ) (r : Fin 2) (j : J)
    [Decidable (j ∈ S.vOnes)] :
    (P * Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne]) r (Sum.inr j) =
      if j ∈ S.vOnes then P r 3 else P r 2 := by
  classical
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  by_cases hj : j ∈ S.vOnes
  · have hnot : j ∉ S.vZeros := fun hz ↦ (S.mem_vZeros_iff_not_mem_vOnes.mp hz) hj
    simp [hj, hnot]
  · have hz : j ∈ S.vZeros := S.mem_vZeros_iff_not_mem_vOnes.mpr hj
    simp [hj, hz]

/-- Given a kernel block `(M_ABCD | VH)` of `S.augmentedIntMatrix`, there exists an integer matrix
`P : Matrix (Fin 2) (Fin 4) ℤ` such that `VH' = VH + P * K₁` stays in the right kernel of
`S.augmentedIntMatrix`, has nonnegative entries, attains `0` in each row on each nonempty subset
among `S.hZeros`, `S.hOnes`, `S.vZeros`, and `S.vOnes`, and is entrywise minimal among all
nonnegative shifts `VH + Q * K₁`. -/
theorem exists_minimal_nonneg_partitionMatrix_shift [Fintype I] [Fintype J]
    {M_ABCD : Matrix (Fin 2) StripeType ℤ} {VH : Matrix (Fin 2) (I ⊕ J) ℤ}
    (hker : S.augmentedIntMatrix * (Matrix.fromCols M_ABCD VH).transpose = 0) :
    let K₁ : Matrix (Fin 4) (I ⊕ J) ℤ :=
      Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne]
    ∃ P : Matrix (Fin 2) (Fin 4) ℤ,
      S.augmentedIntMatrix * (Matrix.fromCols M_ABCD (VH + P * K₁)).transpose = 0 ∧
      (∀ (r : Fin 2) (e : I ⊕ J), 0 ≤ (VH + P * K₁) r e) ∧
      (S.hZeros.Nonempty → ∀ r : Fin 2, ∃ i ∈ S.hZeros, (VH + P * K₁) r (Sum.inl i) = 0) ∧
      (S.hOnes.Nonempty → ∀ r : Fin 2, ∃ i ∈ S.hOnes, (VH + P * K₁) r (Sum.inl i) = 0) ∧
      (S.vZeros.Nonempty → ∀ r : Fin 2, ∃ j ∈ S.vZeros, (VH + P * K₁) r (Sum.inr j) = 0) ∧
      (S.vOnes.Nonempty → ∀ r : Fin 2, ∃ j ∈ S.vOnes, (VH + P * K₁) r (Sum.inr j) = 0) ∧
      (∀ Q : Matrix (Fin 2) (Fin 4) ℤ, (∀ (r : Fin 2) (e : I ⊕ J), 0 ≤ (VH + Q * K₁) r e) →
        ∀ (r : Fin 2) (e : I ⊕ J), (VH + P * K₁) r e ≤ (VH + Q * K₁) r e) := by
  classical
  dsimp only
  choose cI₀ hcI₀_nn hcI₀_min using fun r : Fin 2 ↦
    exists_min_shift_on_set S.hZeros (fun i ↦ VH r (Sum.inl i))
  choose cI₁ hcI₁_nn hcI₁_min using fun r : Fin 2 ↦
    exists_min_shift_on_set S.hOnes (fun i ↦ VH r (Sum.inl i))
  choose cJ₀ hcJ₀_nn hcJ₀_min using fun r : Fin 2 ↦
    exists_min_shift_on_set S.vZeros (fun j ↦ VH r (Sum.inr j))
  choose cJ₁ hcJ₁_nn hcJ₁_min using fun r : Fin 2 ↦
    exists_min_shift_on_set S.vOnes (fun j ↦ VH r (Sum.inr j))
  let P : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of fun r ↦ ![cI₀ r, cI₁ r, cJ₀ r, cJ₁ r]
  have hP0 : ∀ r, P r 0 = cI₀ r := fun _ ↦ rfl
  have hP1 : ∀ r, P r 1 = cI₁ r := fun _ ↦ rfl
  have hP2 : ∀ r, P r 2 = cJ₀ r := fun _ ↦ rfl
  have hP3 : ∀ r, P r 3 = cJ₁ r := fun _ ↦ rfl
  refine ⟨P, S.augmentedIntMatrix_mul_add_partitionMatrix_transpose hker P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro r (i | j)
    · rw [Matrix.add_apply, S.mul_partitionMatrix_inl]; by_cases hi : i ∈ S.hOnes
      · simpa [hi, hP1] using hcI₁_nn r i hi
      · simpa [hi, hP0] using hcI₀_nn r i (S.mem_hZeros_iff_not_mem_hOnes.mpr hi)
    · rw [Matrix.add_apply, S.mul_partitionMatrix_inr]; by_cases hj : j ∈ S.vOnes
      · simpa [hj, hP3] using hcJ₁_nn r j hj
      · simpa [hj, hP2] using hcJ₀_nn r j (S.mem_vZeros_iff_not_mem_vOnes.mpr hj)
  · intro hne r; obtain ⟨i, hi, h0⟩ := (hcI₀_min r hne).1
    refine ⟨i, hi, ?_⟩
    rw [Matrix.add_apply, S.mul_partitionMatrix_inl,
      ite_eq_right (S.mem_hZeros_iff_not_mem_hOnes.mp hi), hP0, h0]
  · intro hne r; obtain ⟨i, hi, h0⟩ := (hcI₁_min r hne).1
    refine ⟨i, hi, ?_⟩
    rw [Matrix.add_apply, S.mul_partitionMatrix_inl, ite_eq_left hi, hP1, h0]
  · intro hne r; obtain ⟨j, hj, h0⟩ := (hcJ₀_min r hne).1
    refine ⟨j, hj, ?_⟩
    rw [Matrix.add_apply, S.mul_partitionMatrix_inr,
      ite_eq_right (S.mem_vZeros_iff_not_mem_vOnes.mp hj), hP2, h0]
  · intro hne r; obtain ⟨j, hj, h0⟩ := (hcJ₁_min r hne).1
    refine ⟨j, hj, ?_⟩
    rw [Matrix.add_apply, S.mul_partitionMatrix_inr, ite_eq_left hj, hP3, h0]
  · rintro Q hQ r (i | j)
    · rw [Matrix.add_apply, Matrix.add_apply, S.mul_partitionMatrix_inl, S.mul_partitionMatrix_inl]
      by_cases hi : i ∈ S.hOnes
      · have hle : cI₁ r ≤ Q r 1 := (hcI₁_min r ⟨i, hi⟩).2 (Q r 1) fun i' hi' ↦ by
          have h := hQ r (Sum.inl i')
          rwa [Matrix.add_apply, S.mul_partitionMatrix_inl, ite_eq_left hi'] at h
        rw [ite_eq_left hi, ite_eq_left hi, hP1]; omega
      · have hz : i ∈ S.hZeros := S.mem_hZeros_iff_not_mem_hOnes.mpr hi
        have hle : cI₀ r ≤ Q r 0 := (hcI₀_min r ⟨i, hz⟩).2 (Q r 0) fun i' hi' ↦ by
          have h := hQ r (Sum.inl i')
          rwa [Matrix.add_apply, S.mul_partitionMatrix_inl,
            ite_eq_right (S.mem_hZeros_iff_not_mem_hOnes.mp hi')] at h
        rw [ite_eq_right hi, ite_eq_right hi, hP0]; omega
    · rw [Matrix.add_apply, Matrix.add_apply, S.mul_partitionMatrix_inr, S.mul_partitionMatrix_inr]
      by_cases hj : j ∈ S.vOnes
      · have hle : cJ₁ r ≤ Q r 3 := (hcJ₁_min r ⟨j, hj⟩).2 (Q r 3) fun j' hj' ↦ by
          have h := hQ r (Sum.inr j')
          rwa [Matrix.add_apply, S.mul_partitionMatrix_inr, ite_eq_left hj'] at h
        rw [ite_eq_left hj, ite_eq_left hj, hP3]; omega
      · have hz : j ∈ S.vZeros := S.mem_vZeros_iff_not_mem_vOnes.mpr hj
        have hle : cJ₀ r ≤ Q r 2 := (hcJ₀_min r ⟨j, hz⟩).2 (Q r 2) fun j' hj' ↦ by
          have h := hQ r (Sum.inr j')
          rwa [Matrix.add_apply, S.mul_partitionMatrix_inr,
            ite_eq_right (S.mem_vZeros_iff_not_mem_vOnes.mp hj')] at h
        rw [ite_eq_right hj, ite_eq_right hj, hP2]; omega

/-- Given integer encodings `vv : I → ℤ × ℤ` and `hh : J → ℤ × ℤ` satisfying
`S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh) (intPoint A) (intPoint B) (intPoint C)
(intPoint D)`, subtracting the per-coordinate minimum on each stripe class produces nonnegative
integer maps `vv' : I → ℤ × ℤ` and `hh' : J → ℤ × ℤ` that still determine the same quadrilateral
and attain `0` in both coordinates on each nonempty subset among `S.hZeros`, `S.hOnes`,
`S.vZeros`, and `S.vOnes`. -/
theorem exists_nonneg_int_maps_of_determinesQuadWith [Finite I] [Finite J]
    {vv : I → ℤ × ℤ} {hh : J → ℤ × ℤ} {A B C D : ℤ × ℤ}
    (hd : S.DeterminesQuadWith (intPoint ∘ vv) (intPoint ∘ hh)
      (intPoint A) (intPoint B) (intPoint C) (intPoint D)) :
    ∃ (vv' : I → ℤ × ℤ) (hh' : J → ℤ × ℤ),
      (∀ x : I, 0 ≤ (vv' x).1 ∧ 0 ≤ (vv' x).2) ∧
      (∀ y : J, 0 ≤ (hh' y).1 ∧ 0 ≤ (hh' y).2) ∧
      (S.hZeros.Nonempty → (∃ x ∈ S.hZeros, (vv' x).1 = 0) ∧ (∃ x ∈ S.hZeros, (vv' x).2 = 0)) ∧
      (S.hOnes.Nonempty → (∃ x ∈ S.hOnes, (vv' x).1 = 0) ∧ (∃ x ∈ S.hOnes, (vv' x).2 = 0)) ∧
      (S.vZeros.Nonempty → (∃ y ∈ S.vZeros, (hh' y).1 = 0) ∧ (∃ y ∈ S.vZeros, (hh' y).2 = 0)) ∧
      (S.vOnes.Nonempty → (∃ y ∈ S.vOnes, (hh' y).1 = 0) ∧ (∃ y ∈ S.vOnes, (hh' y).2 = 0)) ∧
      S.DeterminesQuadWith (intPoint ∘ vv') (intPoint ∘ hh')
        (intPoint A) (intPoint B) (intPoint C) (intPoint D) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  have hker := (S.augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith
    (quadStripeMatrix A B C D) (pairIntMatrix vv) (pairIntMatrix hh)).mpr hd
  obtain ⟨P, hker', hnn, hzI₀, hzI₁, hzJ₀, hzJ₁, _⟩ :=
    S.exists_minimal_nonneg_partitionMatrix_shift hker
  let VH' := Matrix.fromCols (pairIntMatrix vv) (pairIntMatrix hh) +
    P * Matrix.of ![(S.kHZero : I ⊕ J → ℤ), S.kHOne, S.kVZero, S.kVOne]
  let V' : Matrix (Fin 2) I ℤ := fun r i ↦ VH' r (Sum.inl i)
  let H' : Matrix (Fin 2) J ℤ := fun r j ↦ VH' r (Sum.inr j)
  have hVH' : Matrix.fromCols V' H' = VH' := by ext r (i | j) <;> rfl
  refine ⟨fun i ↦ (V' 0 i, V' 1 i), fun j ↦ (H' 0 j, H' 1 j),
    fun i ↦ ⟨hnn 0 (Sum.inl i), hnn 1 (Sum.inl i)⟩,
    fun j ↦ ⟨hnn 0 (Sum.inr j), hnn 1 (Sum.inr j)⟩,
    fun hne ↦ ⟨hzI₀ hne 0, hzI₀ hne 1⟩, fun hne ↦ ⟨hzI₁ hne 0, hzI₁ hne 1⟩,
    fun hne ↦ ⟨hzJ₀ hne 0, hzJ₀ hne 1⟩, fun hne ↦ ⟨hzJ₁ hne 0, hzJ₁ hne 1⟩,
    (S.augmentedIntMatrix_mul_transpose_eq_zero_iff_determinesQuadWith
      (quadStripeMatrix A B C D) V' H').mp (by simpa [hVH'] using hker')⟩

/-- Over any commutative ring `R`, a vector `ℓ : I ⊕ J → R` lies in the `R`-span of
`{S.kHZero, S.kHOne, S.kVZero, S.kVOne}` if and only if `ℓ` is constant on each of the four stripe
classes `S.hZeros`, `S.hOnes`, `S.vZeros`, and `S.vOnes`. -/
theorem mem_span_partitionIndicators_iff {R : Type*} [CommRing R] (ℓ : I ⊕ J → R) :
    ℓ ∈ Submodule.span R ({S.kHZero, S.kHOne, S.kVZero, S.kVOne} : Set (I ⊕ J → R)) ↔
      (∀ i₁ ∈ S.hZeros, ∀ i₂ ∈ S.hZeros, ℓ (Sum.inl i₁) = ℓ (Sum.inl i₂)) ∧
      (∀ i₁ ∈ S.hOnes, ∀ i₂ ∈ S.hOnes, ℓ (Sum.inl i₁) = ℓ (Sum.inl i₂)) ∧
      (∀ j₁ ∈ S.vZeros, ∀ j₂ ∈ S.vZeros, ℓ (Sum.inr j₁) = ℓ (Sum.inr j₂)) ∧
      (∀ j₁ ∈ S.vOnes, ∀ j₂ ∈ S.vOnes, ℓ (Sum.inr j₁) = ℓ (Sum.inr j₂)) := by
  classical
  constructor
  · intro hmem; refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro v (rfl | rfl | rfl | rfl)
      · exact ⟨fun _ h₁ _ h₂ ↦ by simp [h₁, h₂],
          fun _ h₁ _ h₂ ↦ by simp [S.mem_hZeros_iff_not_mem_hOnes.not.mpr (not_not.mpr h₁),
            S.mem_hZeros_iff_not_mem_hOnes.not.mpr (not_not.mpr h₂)],
          fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
      · exact ⟨fun _ h₁ _ h₂ ↦ by simp [S.mem_hZeros_iff_not_mem_hOnes.mp h₁,
            S.mem_hZeros_iff_not_mem_hOnes.mp h₂],
          fun _ h₁ _ h₂ ↦ by simp [h₁, h₂], fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
      · exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ h₁ _ h₂ ↦ by simp [h₁, h₂],
          fun _ h₁ _ h₂ ↦ by simp [S.mem_vZeros_iff_not_mem_vOnes.not.mpr (not_not.mpr h₁),
            S.mem_vZeros_iff_not_mem_vOnes.not.mpr (not_not.mpr h₂)]⟩
      · exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
          fun _ h₁ _ h₂ ↦ by simp [S.mem_vZeros_iff_not_mem_vOnes.mp h₁,
            S.mem_vZeros_iff_not_mem_vOnes.mp h₂], fun _ h₁ _ h₂ ↦ by simp [h₁, h₂]⟩
    · exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    · rintro f g _ _ ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩
      exact ⟨fun i₁ h₁ i₂ h₂ ↦ by simp [hf1 i₁ h₁ i₂ h₂, hg1 i₁ h₁ i₂ h₂],
        fun i₁ h₁ i₂ h₂ ↦ by simp [hf2 i₁ h₁ i₂ h₂, hg2 i₁ h₁ i₂ h₂],
        fun j₁ h₁ j₂ h₂ ↦ by simp [hf3 j₁ h₁ j₂ h₂, hg3 j₁ h₁ j₂ h₂],
        fun j₁ h₁ j₂ h₂ ↦ by simp [hf4 j₁ h₁ j₂ h₂, hg4 j₁ h₁ j₂ h₂]⟩
    · rintro c f _ ⟨hf1, hf2, hf3, hf4⟩
      exact ⟨fun i₁ h₁ i₂ h₂ ↦ by simp [hf1 i₁ h₁ i₂ h₂],
        fun i₁ h₁ i₂ h₂ ↦ by simp [hf2 i₁ h₁ i₂ h₂],
        fun j₁ h₁ j₂ h₂ ↦ by simp [hf3 j₁ h₁ j₂ h₂], fun j₁ h₁ j₂ h₂ ↦ by simp [hf4 j₁ h₁ j₂ h₂]⟩
  · rintro ⟨hc1, hc2, hc3, hc4⟩
    let c₀ : R := if h : S.hZeros.Nonempty then ℓ (Sum.inl h.some) else 0
    let c₁ : R := if h : S.hOnes.Nonempty then ℓ (Sum.inl h.some) else 0
    let d₀ : R := if h : S.vZeros.Nonempty then ℓ (Sum.inr h.some) else 0
    let d₁ : R := if h : S.vOnes.Nonempty then ℓ (Sum.inr h.some) else 0
    have hℓ_eq : ℓ = c₀ • S.kHZero + c₁ • S.kHOne + d₀ • S.kVZero + d₁ • S.kVOne := by
      ext (i | j)
      · by_cases hi : i ∈ S.hOnes
        · have hi0 : i ∉ S.hZeros := fun h ↦ S.mem_hZeros_iff_not_mem_hOnes.mp h hi
          have hne : S.hOnes.Nonempty := ⟨i, hi⟩
          simp [hi, hi0, c₁, hne, hc2 i hi hne.some hne.some_mem]
        · have hi0 : i ∈ S.hZeros := S.mem_hZeros_iff_not_mem_hOnes.mpr hi
          have hne : S.hZeros.Nonempty := ⟨i, hi0⟩
          simp [hi, hi0, c₀, hne, hc1 i hi0 hne.some hne.some_mem]
      · by_cases hj : j ∈ S.vOnes
        · have hj0 : j ∉ S.vZeros := fun h ↦ S.mem_vZeros_iff_not_mem_vOnes.mp h hj
          have hne : S.vOnes.Nonempty := ⟨j, hj⟩
          simp [hj, hj0, d₁, hne, hc4 j hj hne.some hne.some_mem]
        · have hj0 : j ∈ S.vZeros := S.mem_vZeros_iff_not_mem_vOnes.mpr hj
          have hne : S.vZeros.Nonempty := ⟨j, hj0⟩
          simp [hj, hj0, d₀, hne, hc3 j hj0 hne.some hne.some_mem]
    rw [hℓ_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- If `ℓ : I ⊕ J → ℝ` is not in the real span of `{S.kHZero, S.kHOne, S.kVZero, S.kVOne}`, then
there exist two distinct edge labels in the same stripe class (`S.hZeros`, `S.hOnes`, `S.vZeros`,
or `S.vOnes`) on which `ℓ` takes distinct values. -/
theorem exists_ne_on_stripeClass_of_not_mem_span {ℓ : I ⊕ J → ℝ}
    (hspan : ℓ ∉ Submodule.span ℝ ({S.kHZero, S.kHOne, S.kVZero, S.kVOne} : Set (I ⊕ J → ℝ))) :
    (∃ i₁ ∈ S.hZeros, ∃ i₂ ∈ S.hZeros, i₁ ≠ i₂ ∧ ℓ (Sum.inl i₁) ≠ ℓ (Sum.inl i₂)) ∨
    (∃ i₁ ∈ S.hOnes, ∃ i₂ ∈ S.hOnes, i₁ ≠ i₂ ∧ ℓ (Sum.inl i₁) ≠ ℓ (Sum.inl i₂)) ∨
    (∃ j₁ ∈ S.vZeros, ∃ j₂ ∈ S.vZeros, j₁ ≠ j₂ ∧ ℓ (Sum.inr j₁) ≠ ℓ (Sum.inr j₂)) ∨
    (∃ j₁ ∈ S.vOnes, ∃ j₂ ∈ S.vOnes, j₁ ≠ j₂ ∧ ℓ (Sum.inr j₁) ≠ ℓ (Sum.inr j₂)) := by
  rw [S.mem_span_partitionIndicators_iff] at hspan; push Not at hspan
  by_cases h1 : ∀ i₁ ∈ S.hZeros, ∀ i₂ ∈ S.hZeros, ℓ (Sum.inl i₁) = ℓ (Sum.inl i₂)
  · by_cases h2 : ∀ i₁ ∈ S.hOnes, ∀ i₂ ∈ S.hOnes, ℓ (Sum.inl i₁) = ℓ (Sum.inl i₂)
    · by_cases h3 : ∀ j₁ ∈ S.vZeros, ∀ j₂ ∈ S.vZeros, ℓ (Sum.inr j₁) = ℓ (Sum.inr j₂)
      · obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hspan h1 h2 h3
        exact Or.inr <| Or.inr <| Or.inr ⟨j₁, hj₁, j₂, hj₂, fun h ↦ hne (h ▸ rfl), hne⟩
      · push Not at h3; obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := h3
        exact Or.inr <| Or.inr <| Or.inl ⟨j₁, hj₁, j₂, hj₂, fun h ↦ hne (h ▸ rfl), hne⟩
    · push Not at h2; obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := h2
      exact Or.inr <| Or.inl ⟨i₁, hi₁, i₂, hi₂, fun h ↦ hne (h ▸ rfl), hne⟩
  · push Not at h1; obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := h1
    exact Or.inl ⟨i₁, hi₁, i₂, hi₂, fun h ↦ hne (h ▸ rfl), hne⟩

/-- Adding multiples of any `ℓ ∈ ker (S.incidenceLinMap ℝ)` to the rows of `(vv, hh)` preserves
`S.DeterminesQuadWith`. -/
theorem determinesQuadWith_add_smul_ker_incidenceLinMap {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ}
    {A B C D : ℝ × ℝ} (hd : S.DeterminesQuadWith vv hh A B C D)
    {ℓ : I ⊕ J → ℝ} (hker : ℓ ∈ LinearMap.ker (S.incidenceLinMap ℝ)) (u : ℝ × ℝ) :
    S.DeterminesQuadWith (fun i ↦ vv i + ℓ (Sum.inl i) • u)
      (fun j ↦ hh j + ℓ (Sum.inr j) • u) A B C D := by
  rw [S.determinesQuadWith_def] at hd ⊢; intro s t hts
  have hℓ0 : ℓ (Sum.inl t.east) + ℓ (Sum.inr t.north) -
      ℓ (Sum.inl t.west) - ℓ (Sum.inr t.south) = 0 :=
    congrFun (LinearMap.mem_ker.mp hker) ⟨t, S.part_subset_tiles s hts⟩
  have hdiff : (vv t.east + ℓ (Sum.inl t.east) • u) + (hh t.north + ℓ (Sum.inr t.north) • u) -
      (vv t.west + ℓ (Sum.inl t.west) • u) - (hh t.south + ℓ (Sum.inr t.south) • u) =
      (vv t.east + hh t.north - vv t.west - hh t.south) + (ℓ (Sum.inl t.east) +
        ℓ (Sum.inr t.north) - ℓ (Sum.inl t.west) - ℓ (Sum.inr t.south)) • u := by
    ext <;> simp <;> ring
  rw [hdiff, hℓ0, zero_smul, add_zero]; exact hd s t hts

/-- If `ℓ ∈ ker (S.incidenceLinMap ℝ)` lies outside the span of
`{S.kHZero, S.kHOne, S.kVZero, S.kVOne}`, then `ℓ` separates at least one pair of distinct edge
labels in the same stripe class, and any quadrilateral-determining `(vv, hh)` can be modified along
`ℓ` so as to equalize the encoding on those two labels while preserving `S.DeterminesQuadWith`. -/
theorem exists_equalized_edge_of_mem_ker_not_mem_span {ℓ : I ⊕ J → ℝ}
    (hker : ℓ ∈ LinearMap.ker (S.incidenceLinMap ℝ))
    (hspan : ℓ ∉ Submodule.span ℝ ({S.kHZero, S.kHOne, S.kVZero, S.kVOne} : Set (I ⊕ J → ℝ))) :
    (∃ U ∈ ({S.hZeros, S.hOnes} : Set (Set I)), ∃ i₁ ∈ U, ∃ i₂ ∈ U,
      i₁ ≠ i₂ ∧ ℓ (Sum.inl i₁) ≠ ℓ (Sum.inl i₂) ∧
      ∀ {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}, S.DeterminesQuadWith vv hh A B C D →
        ∃ u : ℝ × ℝ, S.DeterminesQuadWith (fun i ↦ vv i + ℓ (Sum.inl i) • u)
          (fun j ↦ hh j + ℓ (Sum.inr j) • u) A B C D ∧
          vv i₁ + ℓ (Sum.inl i₁) • u = vv i₂ + ℓ (Sum.inl i₂) • u) ∨
    (∃ W ∈ ({S.vZeros, S.vOnes} : Set (Set J)), ∃ j₁ ∈ W, ∃ j₂ ∈ W,
      j₁ ≠ j₂ ∧ ℓ (Sum.inr j₁) ≠ ℓ (Sum.inr j₂) ∧
      ∀ {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}, S.DeterminesQuadWith vv hh A B C D →
        ∃ u : ℝ × ℝ, S.DeterminesQuadWith (fun i ↦ vv i + ℓ (Sum.inl i) • u)
          (fun j ↦ hh j + ℓ (Sum.inr j) • u) A B C D ∧
          hh j₁ + ℓ (Sum.inr j₁) • u = hh j₂ + ℓ (Sum.inr j₂) • u) := by
  have hequalize : ∀ {a b : ℝ} (hab : a ≠ b) (p q : ℝ × ℝ),
      p + a • ((a - b)⁻¹ • (q - p)) = q + b • ((a - b)⁻¹ • (q - p)) := by
    intro a b hab p q; have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> (field_simp; ring)
  rcases S.exists_ne_on_stripeClass_of_not_mem_span hspan with
    ⟨i₁, hi₁, i₂, hi₂, hij, hne⟩ | ⟨i₁, hi₁, i₂, hi₂, hij, hne⟩ |
    ⟨j₁, hj₁, j₂, hj₂, hjj, hne⟩ | ⟨j₁, hj₁, j₂, hj₂, hjj, hne⟩
  · exact Or.inl ⟨S.hZeros, by simp, i₁, hi₁, i₂, hi₂, hij, hne, fun {vv hh A B C D} hd ↦
      ⟨(ℓ (Sum.inl i₁) - ℓ (Sum.inl i₂))⁻¹ • (vv i₂ - vv i₁),
        S.determinesQuadWith_add_smul_ker_incidenceLinMap hd hker _, hequalize hne _ _⟩⟩
  · exact Or.inl ⟨S.hOnes, by simp, i₁, hi₁, i₂, hi₂, hij, hne, fun {vv hh A B C D} hd ↦
      ⟨(ℓ (Sum.inl i₁) - ℓ (Sum.inl i₂))⁻¹ • (vv i₂ - vv i₁),
        S.determinesQuadWith_add_smul_ker_incidenceLinMap hd hker _, hequalize hne _ _⟩⟩
  · exact Or.inr ⟨S.vZeros, by simp, j₁, hj₁, j₂, hj₂, hjj, hne, fun {vv hh A B C D} hd ↦
      ⟨(ℓ (Sum.inr j₁) - ℓ (Sum.inr j₂))⁻¹ • (hh j₂ - hh j₁),
        S.determinesQuadWith_add_smul_ker_incidenceLinMap hd hker _, hequalize hne _ _⟩⟩
  · exact Or.inr ⟨S.vOnes, by simp, j₁, hj₁, j₂, hj₂, hjj, hne, fun {vv hh A B C D} hd ↦
      ⟨(ℓ (Sum.inr j₁) - ℓ (Sum.inr j₂))⁻¹ • (hh j₂ - hh j₁),
        S.determinesQuadWith_add_smul_ker_incidenceLinMap hd hker _, hequalize hne _ _⟩⟩

/-- Whenever `nullity(ℳ_𝒯) > 4` over a field `K`, there exists a vector in
`ker (S.incidenceLinMap K)` outside `span {kHZero, kHOne, kVZero, kVOne}`. -/
theorem exists_mem_ker_not_mem_span_of_four_lt_finrank (K : Type*) [Field K]
    (hgt : 4 < Module.finrank K (LinearMap.ker (S.incidenceLinMap K))) :
    ∃ ℓ ∈ LinearMap.ker (S.incidenceLinMap K),
      ℓ ∉ Submodule.span K ({S.kHZero, S.kHOne, S.kVZero, S.kVOne} : Set (I ⊕ J → K)) := by
  classical
  by_contra hall; push Not at hall
  let s : Finset (I ⊕ J → K) := {S.kHZero, S.kHOne, S.kVZero, S.kVOne}
  have hs_set : (s : Set (I ⊕ J → K)) = {S.kHZero, S.kHOne, S.kVZero, S.kVOne} := by simp [s]
  have hle : LinearMap.ker (S.incidenceLinMap K) ≤ Submodule.span K (s : Set (I ⊕ J → K)) :=
    hs_set.symm ▸ hall
  have hs_card : s.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) _)) _)
  have hker_le := (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card s).trans hs_card)
  omega

end Remarks

/-! ### Nullity transfer from bijective tile enumerations -/

section IndexedNullityBridge

variable {I J ι : Type*} (S : StripedWangSet I J)

/-- When `τ : ι → WangTile I J` is injective with `Set.range τ = S.tiles`, the real kernel of
`indexedIncidenceIntMatrix τ` equals `ker (S.incidenceLinMap ℝ)` and has the same `finrank`. -/
theorem ker_indexedIncidenceIntMatrix_eq [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles) :
    LinearMap.ker ((indexedIncidenceIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin =
      LinearMap.ker (S.incidenceLinMap ℝ) := by
  classical
  ext g
  simp only [LinearMap.mem_ker, ← S.mulVecLin_incidenceIntMatrix ℝ, Matrix.mulVecLin_apply,
    funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    indexedIncidenceIntMatrix_inl, indexedIncidenceIntMatrix_inr, incidenceIntMatrix_inl,
    incidenceIntMatrix_inr, eq_intCast]
  constructor
  · intro h ⟨t, ht⟩
    obtain ⟨k, rfl⟩ : t ∈ Set.range τ := hτ.symm ▸ ht
    exact h k
  · intro h k
    exact h ⟨τ k, hτ ▸ ⟨k, rfl⟩⟩

/-- Equality of `finrank` between `ker ((indexedIncidenceIntMatrix τ).map Int.cast)` and
`ker (S.incidenceLinMap ℝ)` when `Set.range τ = S.tiles`. -/
theorem finrank_ker_incidenceLinMap_eq_indexed [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles) :
    Module.finrank ℝ (LinearMap.ker (S.incidenceLinMap ℝ)) =
      Module.finrank ℝ
        (LinearMap.ker ((indexedIncidenceIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin) := by
  rw [S.ker_indexedIncidenceIntMatrix_eq hτ]

/-- Equality of `finrank` between `ker (S.augmentedIntMatrix.map Int.cast)` and
`ker ((S.indexedAugmentedIntMatrix τ).map Int.cast)` when `Set.range τ = S.tiles`. -/
theorem finrank_ker_augmentedIntMatrix_eq_indexed [Fintype I] [Fintype J]
    {τ : ι → WangTile I J} (hτ : Set.range τ = S.tiles) :
    Module.finrank ℝ (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Module.finrank ℝ
        (LinearMap.ker ((S.indexedAugmentedIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin) := by
  classical
  let eCol : (Fin 4 ⊕ (I ⊕ J)) ≃ (StripeType ⊕ (I ⊕ J)) :=
    Equiv.sumCongr StripeType.equivFin4.symm (Equiv.refl (I ⊕ J))
  let eVec : (StripeType ⊕ (I ⊕ J) → ℝ) ≃ₗ[ℝ] (Fin 4 ⊕ (I ⊕ J) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ eCol
  have hmem : ∀ v : StripeType ⊕ (I ⊕ J) → ℝ,
      v ∈ LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin ↔
        eVec v ∈ LinearMap.ker
          ((S.indexedAugmentedIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin := by
    intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
    have hrow : ∀ k : ι,
        ((S.indexedAugmentedIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVec (eVec v) k =
          (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVec v ⟨τ k, hτ ▸ ⟨k, rfl⟩⟩ := by
      intro k
      simp only [Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv eCol _ _ fun x ↦ ?_
      rcases x with c | (i | j)
      · simp [eVec, eCol, indexedAugmentedIntMatrix_def, stripeIntMatrix_apply,
          ← StripeType.equivFin4.eq_symm_apply]
      · simp [eVec, eCol, indexedAugmentedIntMatrix_def]
      · simp [eVec, eCol, indexedAugmentedIntMatrix_def]
    constructor
    · intro hv k; rw [hrow k]; exact hv _
    · intro hv ⟨t, ht⟩
      obtain ⟨k, rfl⟩ : t ∈ Set.range τ := hτ.symm ▸ ht
      rw [← hrow k]; exact hv k
  have hmap : (LinearMap.ker (S.augmentedIntMatrix.map (Int.cast : ℤ → ℝ)).mulVecLin).map
      eVec.toLinearMap =
      LinearMap.ker ((S.indexedAugmentedIntMatrix τ).map (Int.cast : ℤ → ℝ)).mulVecLin := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hmem v).mp hv,
      fun hw ↦ ⟨eVec.symm w, (hmem (eVec.symm w)).mpr (by simpa using hw), by simp⟩⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective eVec.toLinearMap eVec.injective _).finrank_eq

end IndexedNullityBridge

end StripedWangSet

/-! ### Integer minor and kernel-basis certificates -/

section MatrixKernelCertificate

/-- Given an integer matrix `A : Matrix ι κ ℤ` and a candidate kernel-basis matrix
`K : Matrix (Fin d) κ ℤ` with `r + d = Fintype.card κ`, integer left/right inverse-scaled minors
`WA * A.submatrix ρ γ = qA • 1` (`qA ≠ 0`) and `K.submatrix id σK * WK = qK • 1` (`qK ≠ 0`)
together with `A * Kᵀ = 0` simultaneously certify over `ℝ` that `rank(A) = r`, `nullity(A) = d`,
the rows of `K` are `ℝ`-linearly independent, and `ker(A) = span(rows of K)`. -/
theorem rank_and_ker_eq_span_of_int_certificates {ι κ : Type*} [Finite ι] [Fintype κ]
    {r d : ℕ} (A : Matrix ι κ ℤ) (K : Matrix (Fin d) κ ℤ)
    (ρ : Fin r → ι) (γ : Fin r → κ) (WA : Matrix (Fin r) (Fin r) ℤ) {qA : ℤ} (hqA : qA ≠ 0)
    (hWA : WA * A.submatrix ρ γ = qA • (1 : Matrix (Fin r) (Fin r) ℤ))
    (σK : Fin d → κ) (WK : Matrix (Fin d) (Fin d) ℤ) {qK : ℤ} (hqK : qK ≠ 0)
    (hWK : K.submatrix id σK * WK = qK • (1 : Matrix (Fin d) (Fin d) ℤ))
    (hAK : A * K.transpose = 0) (hcard : r + d = Fintype.card κ) :
    let AR := A.map (Int.cast : ℤ → ℝ)
    let KRow : Fin d → κ → ℝ := fun j k ↦ (K j k : ℝ)
    AR.rank = r ∧
      Module.finrank ℝ (LinearMap.range AR.mulVecLin) = r ∧
      Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = d ∧
      LinearIndependent ℝ KRow ∧
      LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) := by
  cases nonempty_fintype ι
  classical
  intro AR KRow
  have hqAR : (qA : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hqA
  have hqKR : (qK : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hqK
  -- 1. Rank lower bound `r ≤ finrank (range AR.mulVecLin)` via surjective projection.
  let emb : (Fin r → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun x k := ∑ j : Fin r, if γ j = k then x j else 0
      map_add' x y := by
        ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
      map_smul' c x := by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring }
  let WAR : Matrix (Fin r) (Fin r) ℝ := WA.map (Int.cast : ℤ → ℝ)
  let proj : (ι → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    WAR.mulVecLin.comp (LinearMap.funLeft ℝ ℝ ρ)
  have hcomp_apply : ∀ (x : Fin r → ℝ) (i₀ : Fin r),
      proj (AR.mulVecLin (emb x)) i₀ = (qA : ℝ) * x i₀ := by
    intro x i₀
    have hentry : ∀ i₁ : Fin r,
        (AR.mulVec (emb x)) (ρ i₁) = ∑ j : Fin r, (A (ρ i₁) (γ j) : ℝ) * x j := by
      intro i₁
      simp only [Matrix.mulVec, dotProduct, AR, Matrix.map_apply, emb, LinearMap.coe_mk,
        AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Finset.sum_ite_eq]
    change ∑ i₁ : Fin r, (WA i₀ i₁ : ℝ) * (AR.mulVec (emb x)) (ρ i₁) = (qA : ℝ) * x i₀
    simp_rw [hentry, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul_entry : ∀ j : Fin r,
        (∑ i₁ : Fin r, (WA i₀ i₁ : ℝ) * ((A (ρ i₁) (γ j) : ℝ) * x j)) =
          (((WA * A.submatrix ρ γ) i₀ j : ℤ) : ℝ) * x j := by
      intro j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Int.cast_sum, Int.cast_mul,
        Finset.sum_mul, mul_assoc]
    simp_rw [hmul_entry, hWA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_mul]
    simp [ite_mul]
  have hsurj_proj : Function.Surjective
      (proj.comp (Submodule.subtype (LinearMap.range AR.mulVecLin))) := by
    intro v
    refine ⟨⟨AR.mulVecLin (emb ((qA : ℝ)⁻¹ • v)), ⟨emb ((qA : ℝ)⁻¹ • v), rfl⟩⟩, ?_⟩
    ext i₀
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, hcomp_apply, Pi.smul_apply,
      smul_eq_mul, mul_inv_cancel_left₀ hqAR]
  have hr_le : r ≤ Module.finrank ℝ (LinearMap.range AR.mulVecLin) := by
    have h1 := LinearMap.finrank_range_le (proj.comp
      (Submodule.subtype (LinearMap.range AR.mulVecLin)))
    rw [LinearMap.range_eq_top.mpr hsurj_proj, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at h1
    exact h1
  -- 2. Linear independence of `KRow` and inclusion in `ker AR.mulVecLin`.
  have hli : LinearIndependent ℝ KRow := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have hc_eval : ∀ m : Fin d, ∑ j : Fin d, c j * (K j (σK m) : ℝ) = 0 := by
      intro m
      have h := congrFun hc (σK m)
      simpa [KRow, smul_eq_mul] using h
    have hsum : ∑ m : Fin d, (∑ j : Fin d, c j * (K j (σK m) : ℝ)) * (WK m j₀ : ℝ) = 0 := by
      simp [hc_eval]
    have hswap : (∑ m : Fin d, (∑ j : Fin d, c j * (K j (σK m) : ℝ)) * (WK m j₀ : ℝ)) =
        (qK : ℝ) * c j₀ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin d,
          (∑ m : Fin d, c j * (K j (σK m) : ℝ) * (WK m j₀ : ℝ)) =
            c j * (((K.submatrix id σK * WK) j j₀ : ℤ) : ℝ) := by
        intro j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum, mul_assoc]
      simp_rw [hinner, hWK, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_mul]
      simp [mul_ite, mul_comm]
    rw [hswap] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hqKR
  have hspan_le : Submodule.span ℝ (Set.range KRow) ≤ LinearMap.ker AR.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have h0 := congrFun (congrFun hAK i) j
    have hcast : ((A * K.transpose) i j : ℝ) = 0 := by rw [h0, Matrix.zero_apply, Int.cast_zero]
    simpa [Matrix.mulVec, dotProduct, AR, KRow, Matrix.map_apply, Matrix.mul_apply,
      Matrix.transpose_apply] using hcast
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range KRow)) = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hd_le : d ≤ Module.finrank ℝ (LinearMap.ker AR.mulVecLin) :=
    hspan_dim ▸ Submodule.finrank_mono hspan_le
  -- 3. Conclude equalities from rank-nullity `range + ker = card κ = r + d`.
  have hrn := LinearMap.finrank_range_add_finrank_ker AR.mulVecLin
  rw [Module.finrank_pi, ← hcard] at hrn
  have hr_eq : Module.finrank ℝ (LinearMap.range AR.mulVecLin) = r := by omega
  have hd_eq : Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = d := by omega
  have hrank : AR.rank = r := by rw [Matrix.rank, hr_eq]
  have hker_eq : LinearMap.ker AR.mulVecLin = Submodule.span ℝ (Set.range KRow) :=
    (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hd_eq.symm)).symm
  exact ⟨hrank, hr_eq, hd_eq, hli, hker_eq⟩

end MatrixKernelCertificate

end Papers.arxiv_2606_24693
