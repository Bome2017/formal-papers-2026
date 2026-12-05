module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Bases

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Zariski-Open Sets on Finite-Dimensional Affine Spaces

This module formalizes Section 2.1 (`\label{subsec:zariski-limits}`, lines 282--315) of
Patrik Lundstr\"om's paper *"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`,
2026-11-20). We endow every nonempty finite-dimensional affine `K`-space `A` with its canonical
Zariski topology `affineSpaceZariskiTopology K V A` induced from
`AlgebraicGeometry.affineZariskiTopology`, establish coordinate and basepoint independence,
subspace topology inheritance, continuity of affine-linear maps, basic open characterizations,
density over infinite fields, openness of surjective affine-linear maps, and the small-cardinality
intersection property for nonempty Zariski-open subsets over infinite fields.

## Main declarations

* `Papers.arxiv_2610_22247.basicOpen`, `isOpen_basicOpen_zariski`,
  `isTopologicalBasis_basicOpen_zariski`, `IsZariskiBasicOpen`: basic Zariski-open sets `D(f)` on
  coordinate spaces and finite-dimensional affine spaces.
* `Papers.arxiv_2610_22247.affineSpaceZariskiTopology`: canonical Zariski topology on a nonempty
  finite-dimensional affine `K`-space `A` (registered `@[instance_reducible]`, not as a global
  `instance`).
* `Papers.arxiv_2610_22247.affineSpaceZariskiTopology_eq_induced`,
  `affineSpaceZariskiTopology_fun`, `affineSpaceZariskiTopology_self_eq_module_zariskiTopology`,
  `affineSubspace_affineSpaceZariskiTopology_eq_induced`: coordinate-system independence,
  agreement with `Module.zariskiTopology`, and subspace topology inheritance.
* `Papers.arxiv_2610_22247.affineMap_continuous_zariski`,
  `Papers.arxiv_2610_22247.zariski_inter_nonempty_of_infinite`,
  `Papers.arxiv_2610_22247.dense_of_isOpen_nonempty_zariski`,
  `Papers.arxiv_2610_22247.isClosed_affineSubspace_zariski`: continuity of affine maps, density
  of nonempty Zariski-open subsets over infinite fields, and closedness of affine subspaces.
* `Papers.arxiv_2610_22247.affineMap_isOpenMap_zariski`: every surjective affine-linear map
  between nonempty finite-dimensional affine `K`-spaces is open for the Zariski topology.
* `Papers.arxiv_2610_22247.nonempty_iInter_zariskiOpen_of_card_lt`,
  `Papers.arxiv_2610_22247.nonempty_iInter_zariskiOpen_of_mk_lt`,
  `Papers.arxiv_2610_22247.nonempty_iInter_zariskiOpen_of_finite`: over an infinite field `K`,
  any family of fewer than `|K|` nonempty Zariski-open subsets of `A` has nonempty intersection.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`, 2026-11-20):

* `\label{subsec:zariski-limits}` (lines 284--288, 313--315): `affineSpaceZariskiTopology`,
  `affineSpaceZariskiTopology_eq_induced`, `affineSpaceZariskiTopology_fun`,
  `affineSubspace_affineSpaceZariskiTopology_eq_induced`, `basicOpen`,
  `isOpen_basicOpen_zariski`, `isTopologicalBasis_basicOpen_zariski`,
  `zariski_inter_nonempty_of_infinite`, `affineMap_continuous_zariski`.
* `\label{lem:affine-open}` (lines 290--300): `affineMap_isOpenMap_zariski`.
* `\label{lem:small-open-intersection}` (lines 302--311):
  `nonempty_iInter_zariskiOpen_of_card_lt`, `nonempty_iInter_zariskiOpen_of_mk_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set TopologicalSpace
open scoped Cardinal

section BasicOpen

variable {K σ : Type*} [Field K]

/-- The basic Zariski-open subset `D(p) = {x : σ → K | MvPolynomial.eval x p ≠ 0}` associated to
a multivariate polynomial `p : MvPolynomial σ K`. -/
def basicOpen (p : MvPolynomial σ K) : Set (σ → K) :=
  {x : σ → K | MvPolynomial.eval x p ≠ 0}

theorem basicOpen_def (p : MvPolynomial σ K) :
    basicOpen p = {x : σ → K | MvPolynomial.eval x p ≠ 0} := by
  rfl

@[simp]
theorem mem_basicOpen_iff {p : MvPolynomial σ K} {x : σ → K} :
    x ∈ basicOpen p ↔ MvPolynomial.eval x p ≠ 0 := by
  exact Iff.rfl

@[simp]
theorem basicOpen_zero : basicOpen (0 : MvPolynomial σ K) = ∅ := by
  ext x
  simp

@[simp]
theorem basicOpen_one : basicOpen (1 : MvPolynomial σ K) = Set.univ := by
  ext x
  simp

theorem basicOpen_mul (p q : MvPolynomial σ K) :
    basicOpen (p * q) = basicOpen p ∩ basicOpen q := by
  ext x
  simp

theorem compl_basicOpen_eq_zeroLocus (p : MvPolynomial σ K) :
    (basicOpen p)ᶜ = MvPolynomial.zeroLocus K (Ideal.span {p}) := by
  ext x
  simp [basicOpen_def, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]

/-- Every basic open set `D(p)` is open in `AlgebraicGeometry.affineZariskiTopology K σ`. -/
theorem isOpen_basicOpen_zariski (p : MvPolynomial σ K) :
    @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (basicOpen p) := by
  rw [AlgebraicGeometry.isOpen_affineZariski_iff]
  exact ⟨Ideal.span {p}, (compl_basicOpen_eq_zeroLocus p).symm⟩

/-- Over an infinite field `K`, `basicOpen p` is nonempty if and only if `p ≠ 0`. -/
theorem basicOpen_nonempty_iff [Infinite K] (p : MvPolynomial σ K) :
    (basicOpen p).Nonempty ↔ p ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    simp at hx
  · intro hp
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvan : p ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := by
      intro x _
      by_contra hne
      have hx : x ∈ basicOpen p := by simpa [MvPolynomial.aeval_def] using hne
      rw [hemp] at hx
      exact hx
    rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hvan
    exact hp hvan

/-- Every point of a Zariski-open subset `U ⊆ σ → K` lies in a basic open set contained in `U`. -/
theorem exists_basicOpen_subset_of_mem_isOpen
    {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) U)
    {x : σ → K} (hx : x ∈ U) :
    ∃ p : MvPolynomial σ K, x ∈ basicOpen p ∧ basicOpen p ⊆ U := by
  obtain ⟨I, hI⟩ := AlgebraicGeometry.isOpen_affineZariski_iff.1 hU
  have hx' : x ∉ MvPolynomial.zeroLocus K I := by
    rw [hI]
    exact notMem_compl_iff.2 hx
  simp only [MvPolynomial.mem_zeroLocus_iff, not_forall] at hx'
  obtain ⟨p, hpI, hpx⟩ := hx'
  refine ⟨p, ?_, fun y hy ↦ ?_⟩
  · simpa [MvPolynomial.aeval_def] using hpx
  · by_contra hyU
    have hyZ : y ∈ MvPolynomial.zeroLocus K I := by
      rw [hI]
      exact hyU
    exact hy (by simpa [MvPolynomial.aeval_def] using hyZ p hpI)

/-- Every nonempty Zariski-open subset of `σ → K` contains a basic open set `basicOpen p` with
`p ≠ 0`. -/
theorem exists_basicOpen_subset_of_isOpen
    {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) U)
    (hne : U.Nonempty) :
    ∃ p : MvPolynomial σ K, p ≠ 0 ∧ basicOpen p ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hxp, hpU⟩ := exists_basicOpen_subset_of_mem_isOpen hU hx
  refine ⟨p, ?_, hpU⟩
  rintro rfl
  simp at hxp

/-- The basic open sets `basicOpen p` form a topological basis for
`AlgebraicGeometry.affineZariskiTopology K σ`. -/
theorem isTopologicalBasis_basicOpen_zariski :
    @TopologicalSpace.IsTopologicalBasis (σ → K)
      (AlgebraicGeometry.affineZariskiTopology K σ)
      (Set.range (basicOpen (K := K) (σ := σ))) := by
  let _ : TopologicalSpace (σ → K) := AlgebraicGeometry.affineZariskiTopology K σ
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact isOpen_basicOpen_zariski p
  · intro x U hx hU
    obtain ⟨p, hxp, hpU⟩ := exists_basicOpen_subset_of_mem_isOpen hU hx
    exact ⟨basicOpen p, ⟨p, rfl⟩, hxp, hpU⟩

end BasicOpen

section CoordinateAffineContinuity

variable {K ι κ : Type*} [Field K]

/-- Polynomial coordinates representing an affine map `f : (ι → K) →ᵃ[K] (κ → K)` for finite
domain coordinates `ι`. -/
private noncomputable def affineMapPolyCoords [Finite ι] [DecidableEq ι]
    (f : (ι → K) →ᵃ[K] (κ → K)) : κ → MvPolynomial ι K :=
  let _ : Fintype ι := Fintype.ofFinite ι
  fun j ↦ MvPolynomial.C (f 0 j) +
    ∑ i : ι, MvPolynomial.C (f.linear (Pi.single i 1) j) * MvPolynomial.X i

private lemma aeval_affineMapPolyCoords [Finite ι] [DecidableEq ι]
    (f : (ι → K) →ᵃ[K] (κ → K)) (x : ι → K) (j : κ) :
    MvPolynomial.aeval x (affineMapPolyCoords f j) = f x j := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hx : f x = f.linear x + f 0 := by
    have h := f.map_vadd 0 x
    simpa only [vadd_eq_add, add_zero] using h
  rw [hx, Pi.add_apply, affineMapPolyCoords, map_add, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, map_sum, add_comm (f 0 j)]
  congr 1
  have hlin : f.linear x = ∑ i : ι, x i • f.linear (Pi.single i 1) := by
    calc f.linear x
        = f.linear (∑ i : ι, x i • Pi.single i (1 : K)) := by
          congr 1
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
      _ = ∑ i : ι, x i • f.linear (Pi.single i 1) := by
          simp [map_sum, map_smul]
  rw [hlin, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma preimage_basicOpen_affineMap_coords [Finite ι] [DecidableEq ι]
    (f : (ι → K) →ᵃ[K] (κ → K)) (p : MvPolynomial κ K) :
    f ⁻¹' basicOpen p = basicOpen (MvPolynomial.aeval (affineMapPolyCoords f) p) := by
  ext x
  simp only [Set.mem_preimage, mem_basicOpen_iff]
  have hcomp := congrArg (· p)
    (MvPolynomial.comp_aeval (R := K) (affineMapPolyCoords f) (MvPolynomial.aeval (R := K) x))
  simp only [AlgHom.comp_apply] at hcomp
  have heq : (fun j ↦ MvPolynomial.aeval x (affineMapPolyCoords f j)) = f x :=
    funext fun j ↦ aeval_affineMapPolyCoords f x j
  rw [heq] at hcomp
  have hL : MvPolynomial.eval (f x) p = MvPolynomial.aeval (f x) p := by
    simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have hR : MvPolynomial.eval x (MvPolynomial.aeval (affineMapPolyCoords f) p) =
      MvPolynomial.aeval x (MvPolynomial.aeval (affineMapPolyCoords f) p) := by
    simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  rw [hL, hR, hcomp]

/-- Every affine-linear map `(ι → K) →ᵃ[K] (κ → K)` with finite domain coordinates `ι` is
continuous for the classical affine Zariski topologies. -/
private theorem continuous_affineMap_coords [Finite ι] (f : (ι → K) →ᵃ[K] (κ → K)) :
    @Continuous (ι → K) (κ → K)
      (AlgebraicGeometry.affineZariskiTopology K ι)
      (AlgebraicGeometry.affineZariskiTopology K κ) f := by
  classical
  let _ : TopologicalSpace (ι → K) := AlgebraicGeometry.affineZariskiTopology K ι
  let _ : TopologicalSpace (κ → K) := AlgebraicGeometry.affineZariskiTopology K κ
  rw [continuous_iff_image_closure_subset_closure_image]
  intro S
  rw [AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure,
    AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
  have hf : ⇑f = fun x j ↦ MvPolynomial.aeval x (affineMapPolyCoords f j) :=
    funext fun x ↦ funext fun j ↦ (aeval_affineMapPolyCoords f x j).symm
  rw [hf]
  exact MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image (affineMapPolyCoords f) S

end CoordinateAffineContinuity

section AffineSpaceTopology

/-- Default affine coordinate equivalence from a nonempty finite-dimensional affine `K`-space `A`
to `Fin (Module.finrank K V) → K`. -/
private noncomputable def defaultAffineCoordEquiv
    (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] : A ≃ᵃ[K] (Fin (Module.finrank K V) → K) :=
  (AffineEquiv.vaddConst K (Classical.arbitrary A)).symm.trans
    (Module.finBasis K V).equivFun.toAffineEquiv

/-- The canonical Zariski topology on a nonempty finite-dimensional affine `K`-space `A`, induced
from `AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))` via a choice of
affine coordinates. Registered `@[instance_reducible]` rather than a global `instance` so it never
collides with Euclidean or order topologies. -/
@[instance_reducible]
noncomputable def affineSpaceZariskiTopology
    (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] : TopologicalSpace A :=
  TopologicalSpace.induced (defaultAffineCoordEquiv K V A)
    (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))

/-- The Zariski topology on `A` coincides with the topology induced by any affine coordinate
equivalence `e : A ≃ᵃ[K] (ι → K)` with finite coordinate type `ι`, establishing independence of
basepoint and basis. -/
theorem affineSpaceZariskiTopology_eq_induced
    {K V A ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] [Finite ι] (e : A ≃ᵃ[K] (ι → K)) :
    affineSpaceZariskiTopology K V A =
      TopologicalSpace.induced e (AlgebraicGeometry.affineZariskiTopology K ι) := by
  let e₀ := defaultAffineCoordEquiv K V A
  let φ : (Fin (Module.finrank K V) → K) ≃ᵃ[K] (ι → K) := e₀.symm.trans e
  have hφ_ind :
      AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)) =
        TopologicalSpace.induced φ (AlgebraicGeometry.affineZariskiTopology K ι) := by
    let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
    let _ : TopologicalSpace (ι → K) := AlgebraicGeometry.affineZariskiTopology K ι
    have hcont : Continuous φ := continuous_affineMap_coords φ.toAffineMap
    have hcont_symm : Continuous φ.symm := continuous_affineMap_coords φ.symm.toAffineMap
    refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨φ.symm ⁻¹' U, hU.preimage hcont_symm, by ext x; simp⟩, ?_⟩
    rintro ⟨V, hV, rfl⟩
    exact hV.preimage hcont
  change TopologicalSpace.induced e₀ _ = _
  rw [hφ_ind, induced_compose]
  have hcomp : (φ ∘ e₀ : A → ι → K) = e := by
    ext a i
    simp [φ]
  rw [hcomp]

/-- On coordinate space `ι → K` with `[Finite ι]`, `affineSpaceZariskiTopology` agrees with
`AlgebraicGeometry.affineZariskiTopology K ι`. -/
theorem affineSpaceZariskiTopology_fun
    (K ι : Type*) [Field K] [Finite ι] :
    affineSpaceZariskiTopology K (ι → K) (ι → K) =
      AlgebraicGeometry.affineZariskiTopology K ι := by
  let _ : TopologicalSpace (ι → K) := AlgebraicGeometry.affineZariskiTopology K ι
  rw [affineSpaceZariskiTopology_eq_induced (AffineEquiv.refl K (ι → K)),
    AffineEquiv.coe_refl, induced_id]

/-- On a finite-dimensional `K`-vector space `V` viewed as an affine space over itself,
`affineSpaceZariskiTopology K V V` coincides with `Module.zariskiTopology K V`. -/
theorem affineSpaceZariskiTopology_self_eq_module_zariskiTopology
    (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    affineSpaceZariskiTopology K V V = Module.zariskiTopology K V := by
  rw [Module.zariskiTopology_def,
    affineSpaceZariskiTopology_eq_induced (Module.finBasis K V).equivFun.toAffineEquiv]
  rfl

/-- An affine subspace `S : AffineSubspace K A` (with `[Nonempty S]`) inherits the subspace
Zariski topology from `A`. -/
theorem affineSubspace_affineSpaceZariskiTopology_eq_induced
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] (S : AffineSubspace K A) [Nonempty S] :
    affineSpaceZariskiTopology K S.direction S =
      TopologicalSpace.induced ((↑) : S → A) (affineSpaceZariskiTopology K V A) := by
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S.direction
  let d₁ := Module.finrank K S.direction
  let d₂ := Module.finrank K W
  let bS := (Module.finBasis K S.direction).equivFun
  let bW := (Module.finBasis K W).equivFun
  let p₀ : S := Classical.arbitrary S
  let L : V ≃ₗ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
    (Submodule.prodEquivOfIsCompl S.direction W hSW).symm.trans
      ((bS.prodCongr bW).trans (LinearEquiv.sumArrowLequivProdArrow (Fin d₁) (Fin d₂) K K).symm)
  let eS : S ≃ᵃ[K] (Fin d₁ → K) :=
    (AffineEquiv.vaddConst K p₀).symm.trans bS.toAffineEquiv
  let eA : A ≃ᵃ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
    (AffineEquiv.vaddConst K (p₀ : A)).symm.trans L.toAffineEquiv
  let ιMap : (Fin d₁ → K) →ₗ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
    { toFun := fun x ↦ Sum.elim x 0
      map_add' := fun x y ↦ by ext (i | j) <;> simp
      map_smul' := fun c x ↦ by ext (i | j) <;> simp }
  let projMap : (Fin d₁ ⊕ Fin d₂ → K) →ₗ[K] (Fin d₁ → K) :=
    LinearMap.funLeft K K Sum.inl
  have hι_ind :
      AlgebraicGeometry.affineZariskiTopology K (Fin d₁) =
        TopologicalSpace.induced ιMap
          (AlgebraicGeometry.affineZariskiTopology K (Fin d₁ ⊕ Fin d₂)) := by
    let _ : TopologicalSpace (Fin d₁ → K) := AlgebraicGeometry.affineZariskiTopology K (Fin d₁)
    let _ : TopologicalSpace (Fin d₁ ⊕ Fin d₂ → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin d₁ ⊕ Fin d₂)
    have hcontι : Continuous ιMap := continuous_affineMap_coords ιMap.toAffineMap
    have hcontp : Continuous projMap := continuous_affineMap_coords projMap.toAffineMap
    refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨projMap ⁻¹' U, hU.preimage hcontp, ?_⟩, ?_⟩
    · ext x
      simp [projMap, ιMap, LinearMap.funLeft]
    · rintro ⟨V, hV, rfl⟩
      exact hV.preimage hcontι
  have hcomm : (eA ∘ ((↑) : S → A)) = ιMap ∘ eS := by
    ext s (i | j)
    · simp only [Function.comp_apply, AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv,
        AffineEquiv.vaddConst_symm_apply, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
        ιMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, eA, eS, L]
      have hs_sub : (s : A) -ᵥ (p₀ : A) = ((s -ᵥ p₀ : S.direction) : V) := rfl
      rw [hs_sub, Submodule.prodEquivOfIsCompl_symm_apply_left]
    · simp only [Function.comp_apply, AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv,
        AffineEquiv.vaddConst_symm_apply, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr,
        ιMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply, eA, L]
      have hs_sub : (s : A) -ᵥ (p₀ : A) = ((s -ᵥ p₀ : S.direction) : V) := rfl
      rw [hs_sub, Submodule.prodEquivOfIsCompl_symm_apply_left]
      simp
  rw [affineSpaceZariskiTopology_eq_induced eS, affineSpaceZariskiTopology_eq_induced eA,
    hι_ind, induced_compose, ← hcomm, ← induced_compose]

/-- A subset `U ⊆ A` is Zariski open in a nonempty affine subspace `S` if and only if it is the
preimage of a Zariski-open subset of `A`. -/
theorem isOpen_affineSubspace_zariski_iff
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] (S : AffineSubspace K A) [Nonempty S] {U : Set S} :
    @IsOpen S (affineSpaceZariskiTopology K S.direction S) U ↔
      ∃ W : Set A, @IsOpen A (affineSpaceZariskiTopology K V A) W ∧ ((↑) : S → A) ⁻¹' W = U := by
  rw [affineSubspace_affineSpaceZariskiTopology_eq_induced S]
  let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
  exact isOpen_induced_iff

/-- Every affine subspace `S : AffineSubspace K A` is Zariski closed in `A`. -/
theorem isClosed_affineSubspace_zariski
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] (S : AffineSubspace K A) :
    @IsClosed A (affineSpaceZariskiTopology K V A) (S : Set A) := by
  rcases S.eq_bot_or_nonempty with rfl | hne
  · let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
    simp
  · have : Nonempty S := hne.to_subtype
    obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S.direction
    let d₁ := Module.finrank K S.direction
    let d₂ := Module.finrank K W
    let bS := (Module.finBasis K S.direction).equivFun
    let bW := (Module.finBasis K W).equivFun
    let p₀ : S := Classical.arbitrary S
    let L : V ≃ₗ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
      (Submodule.prodEquivOfIsCompl S.direction W hSW).symm.trans
        ((bS.prodCongr bW).trans (LinearEquiv.sumArrowLequivProdArrow (Fin d₁) (Fin d₂) K K).symm)
    let eA : A ≃ᵃ[K] (Fin d₁ ⊕ Fin d₂ → K) :=
      (AffineEquiv.vaddConst K (p₀ : A)).symm.trans L.toAffineEquiv
    rw [affineSpaceZariskiTopology_eq_induced eA]
    let Z : Set (Fin d₁ ⊕ Fin d₂ → K) :=
      MvPolynomial.zeroLocus K
        (Ideal.span (Set.range fun j : Fin d₂ ↦
          (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin d₁ ⊕ Fin d₂) K)))
    have hZ : @IsClosed (Fin d₁ ⊕ Fin d₂ → K)
        (AlgebraicGeometry.affineZariskiTopology K (Fin d₁ ⊕ Fin d₂)) Z :=
      AlgebraicGeometry.isClosed_affineZariski_zeroLocus _
    have hpre : eA ⁻¹' Z = (S : Set A) := by
      ext a
      simp only [Set.mem_preimage, Z, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
        Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, MvPolynomial.aeval_X]
      have hcoord : ∀ j : Fin d₂, eA a (Sum.inr j) =
          bW ((Submodule.prodEquivOfIsCompl S.direction W hSW).symm (a -ᵥ (p₀ : A))).2 j := by
        intro j
        rfl
      simp_rw [hcoord]
      constructor
      · intro hj
        have h2 : ((Submodule.prodEquivOfIsCompl S.direction W hSW).symm (a -ᵥ (p₀ : A))).2 = 0 :=
          bW.injective (funext fun j ↦ by simpa using hj j)
        rw [Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero] at h2
        rw [SetLike.mem_coe, ← S.vsub_right_mem_direction_iff_mem p₀.2]
        exact h2
      · intro ha j
        have hmem : a -ᵥ (p₀ : A) ∈ S.direction :=
          (S.vsub_right_mem_direction_iff_mem p₀.2 a).2 ha
        have h2 : ((Submodule.prodEquivOfIsCompl S.direction W hSW).symm (a -ᵥ (p₀ : A))).2 = 0 :=
          (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (p := S.direction) (q := W) hSW).2
            hmem
        rw [h2]
        simp
    let _ : TopologicalSpace (Fin d₁ ⊕ Fin d₂ → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin d₁ ⊕ Fin d₂)
    let _ : TopologicalSpace A :=
      TopologicalSpace.induced eA (AlgebraicGeometry.affineZariskiTopology K (Fin d₁ ⊕ Fin d₂))
    rw [← hpre]
    exact hZ.preimage continuous_induced_dom

/-- Every linear subspace `W : Submodule K V` is Zariski closed in `V`. -/
theorem isClosed_submodule_zariski
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) :
    @IsClosed V (affineSpaceZariskiTopology K V V) (W : Set V) :=
  isClosed_affineSubspace_zariski W.toAffineSubspace

/-- Every affine-linear map `f : A →ᵃ[K] B` between nonempty finite-dimensional affine `K`-spaces
is continuous for the Zariski topology. -/
theorem affineMap_continuous_zariski
    {K V₁ A V₂ B : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [AddTorsor V₁ A]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] [AddTorsor V₂ B]
    (f : A →ᵃ[K] B) :
    @Continuous A B
      (affineSpaceZariskiTopology K V₁ A) (affineSpaceZariskiTopology K V₂ B) f := by
  let e₁ := defaultAffineCoordEquiv K V₁ A
  let e₂ := defaultAffineCoordEquiv K V₂ B
  let g : (Fin (Module.finrank K V₁) → K) →ᵃ[K] (Fin (Module.finrank K V₂) → K) :=
    e₂.toAffineMap.comp (f.comp e₁.symm.toAffineMap)
  let _ : TopologicalSpace (Fin (Module.finrank K V₁) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V₁))
  let _ : TopologicalSpace (Fin (Module.finrank K V₂) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V₂))
  let _ : TopologicalSpace A := affineSpaceZariskiTopology K V₁ A
  let _ : TopologicalSpace B := affineSpaceZariskiTopology K V₂ B
  rw [continuous_induced_rng]
  have hcomp : (⇑e₂ ∘ ⇑f : A → Fin (Module.finrank K V₂) → K) = ⇑g ∘ ⇑e₁ := by
    ext a i
    simp [g]
  rw [hcomp]
  exact (continuous_affineMap_coords g).comp continuous_induced_dom

/-- Every `K`-linear map `f : V₁ →ₗ[K] V₂` between finite-dimensional `K`-vector spaces is
continuous for `affineSpaceZariskiTopology`. -/
theorem linearMap_continuous_zariski
    {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (f : V₁ →ₗ[K] V₂) :
    @Continuous V₁ V₂
      (affineSpaceZariskiTopology K V₁ V₁) (affineSpaceZariskiTopology K V₂ V₂) f :=
  affineMap_continuous_zariski f.toAffineMap

/-- A subset `U ⊆ A` is Zariski basic open if it is the preimage of `basicOpen p` under the
coordinate equivalence `defaultAffineCoordEquiv K V A` (equivalently, under any affine
coordinate equivalence `e : A ≃ᵃ[K] (ι → K)`). -/
def IsZariskiBasicOpen
    (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] (U : Set A) : Prop :=
  ∃ p : MvPolynomial (Fin (Module.finrank K V)) K,
    U = defaultAffineCoordEquiv K V A ⁻¹' basicOpen p

/-- Any preimage of `basicOpen p` under an arbitrary affine coordinate equivalence
`e : A ≃ᵃ[K] (ι → K)` is Zariski basic open. -/
theorem isZariskiBasicOpen_of_affineEquiv
    {K V A ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] (e : A ≃ᵃ[K] (ι → K)) (p : MvPolynomial ι K) :
    IsZariskiBasicOpen K V A (e ⁻¹' basicOpen p) := by
  classical
  let e₀ := defaultAffineCoordEquiv K V A
  let φ : (Fin (Module.finrank K V) → K) →ᵃ[K] (ι → K) := e.toAffineMap.comp e₀.symm.toAffineMap
  refine ⟨MvPolynomial.aeval (affineMapPolyCoords φ) p, ?_⟩
  have hpre : φ ⁻¹' basicOpen p = basicOpen (MvPolynomial.aeval (affineMapPolyCoords φ) p) :=
    preimage_basicOpen_affineMap_coords φ p
  rw [← hpre]
  ext a
  simp [φ, e₀]

/-- Characterization of `IsZariskiBasicOpen` in terms of any affine coordinate equivalence
`A ≃ᵃ[K] (Fin (Module.finrank K V) → K)`. -/
theorem isZariskiBasicOpen_iff_exists_affineEquiv
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] {U : Set A} :
    IsZariskiBasicOpen K V A U ↔
      ∃ (e : A ≃ᵃ[K] (Fin (Module.finrank K V) → K))
        (p : MvPolynomial (Fin (Module.finrank K V)) K), U = e ⁻¹' basicOpen p := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨defaultAffineCoordEquiv K V A, p, hp⟩, ?_⟩
  rintro ⟨e, p, rfl⟩
  exact isZariskiBasicOpen_of_affineEquiv e p

/-- Every preimage `{a : A | MvPolynomial.eval (e a) p ≠ 0}` of a basic open set under an affine
coordinate equivalence `e : A ≃ᵃ[K] (ι → K)` (`[Finite ι]`) is Zariski open in `A`. -/
theorem isOpen_preimage_basicOpen_zariski
    {K V A ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] [Finite ι] (e : A ≃ᵃ[K] (ι → K)) (p : MvPolynomial ι K) :
    @IsOpen A (affineSpaceZariskiTopology K V A) (e ⁻¹' basicOpen p) := by
  rw [affineSpaceZariskiTopology_eq_induced e]
  let _ : TopologicalSpace (ι → K) := AlgebraicGeometry.affineZariskiTopology K ι
  let _ : TopologicalSpace A :=
    TopologicalSpace.induced e (AlgebraicGeometry.affineZariskiTopology K ι)
  exact isOpen_induced_iff.2 ⟨basicOpen p, isOpen_basicOpen_zariski p, rfl⟩

/-- Every Zariski basic open subset of `A` is Zariski open in `A`. -/
theorem IsZariskiBasicOpen.isOpen
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] {U : Set A} (hU : IsZariskiBasicOpen K V A U) :
    @IsOpen A (affineSpaceZariskiTopology K V A) U := by
  obtain ⟨p, rfl⟩ := hU
  exact isOpen_preimage_basicOpen_zariski (defaultAffineCoordEquiv K V A) p

/-- The basic Zariski-open subsets `{U : Set A | IsZariskiBasicOpen K V A U}` form a topological
basis for `affineSpaceZariskiTopology K V A`. -/
theorem isTopologicalBasis_zariskiBasicOpen
    (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] :
    @TopologicalSpace.IsTopologicalBasis A (affineSpaceZariskiTopology K V A)
      {U : Set A | IsZariskiBasicOpen K V A U} := by
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
  have hb := (isTopologicalBasis_basicOpen_zariski (K := K)
    (σ := Fin (Module.finrank K V))).induced (defaultAffineCoordEquiv K V A)
  have heq : (fun s : Set (Fin (Module.finrank K V) → K) ↦
      defaultAffineCoordEquiv K V A ⁻¹' s) ''
        Set.range (basicOpen (K := K) (σ := Fin (Module.finrank K V))) =
      {U : Set A | IsZariskiBasicOpen K V A U} := by
    ext U
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, IsZariskiBasicOpen]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨basicOpen p, ⟨p, rfl⟩, rfl⟩
  rw [heq] at hb
  exact hb

/-- Over an infinite field `K`, any two nonempty Zariski-open subsets of a nonempty
finite-dimensional affine `K`-space `A` have nonempty intersection. -/
theorem zariski_inter_nonempty_of_infinite
    {K V A : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddTorsor V A] {U W : Set A}
    (hU : @IsOpen A (affineSpaceZariskiTopology K V A) U)
    (hW : @IsOpen A (affineSpaceZariskiTopology K V A) W)
    (hneU : U.Nonempty) (hneW : W.Nonempty) :
    (U ∩ W).Nonempty := by
  let e := defaultAffineCoordEquiv K V A
  have hesymm : @Continuous (Fin (Module.finrank K V) → K) A
      (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))
      (affineSpaceZariskiTopology K V A) e.symm := by
    rw [← affineSpaceZariskiTopology_fun K (Fin (Module.finrank K V))]
    exact affineMap_continuous_zariski e.symm.toAffineMap
  have hU' : @IsOpen (Fin (Module.finrank K V) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))
      (e.symm ⁻¹' U) := by
    let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
    let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
    exact hU.preimage hesymm
  have hW' : @IsOpen (Fin (Module.finrank K V) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))
      (e.symm ⁻¹' W) := by
    let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
    let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
    exact hW.preimage hesymm
  obtain ⟨a, ha⟩ := hneU
  obtain ⟨b, hb⟩ := hneW
  obtain ⟨p, hp, hpU⟩ := exists_basicOpen_subset_of_isOpen hU' ⟨e a, by simpa using ha⟩
  obtain ⟨q, hq, hqW⟩ := exists_basicOpen_subset_of_isOpen hW' ⟨e b, by simpa using hb⟩
  have hpq : (basicOpen (p * q)).Nonempty :=
    (basicOpen_nonempty_iff (p * q)).2 (mul_ne_zero hp hq)
  obtain ⟨x, hx⟩ := hpq
  rw [basicOpen_mul] at hx
  exact ⟨e.symm x, hpU hx.1, hqW hx.2⟩

/-- Over an infinite field `K`, every nonempty Zariski-open subset of `A` is Zariski dense. -/
theorem dense_of_isOpen_nonempty_zariski
    {K V A : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddTorsor V A] {U : Set A}
    (hU : @IsOpen A (affineSpaceZariskiTopology K V A) U) (hne : U.Nonempty) :
    @Dense A (affineSpaceZariskiTopology K V A) U := by
  let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
  rw [dense_iff_inter_open]
  intro W hW hWne
  rw [Set.inter_comm]
  exact zariski_inter_nonempty_of_infinite hU hW hne hWne

end AffineSpaceTopology

section OpenMap

/-- Lemma: Every surjective affine-linear map `f : A →ᵃ[K] B`
between nonempty finite-dimensional affine `K`-spaces is an open map for the Zariski topology. -/
theorem affineMap_isOpenMap_zariski
    {K V₁ A V₂ B : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [AddTorsor V₁ A]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] [AddTorsor V₂ B]
    {f : A →ᵃ[K] B} (hf : Function.Surjective f) :
    @IsOpenMap A B
      (affineSpaceZariskiTopology K V₁ A) (affineSpaceZariskiTopology K V₂ B) f := by
  classical
  let _ : TopologicalSpace A := affineSpaceZariskiTopology K V₁ A
  let _ : TopologicalSpace B := affineSpaceZariskiTopology K V₂ B
  have hlin_surj : Function.Surjective f.linear := by
    intro w
    let a₀ : A := Classical.arbitrary A
    obtain ⟨a₁, ha₁⟩ := hf (w +ᵥ f a₀)
    refine ⟨a₁ -ᵥ a₀, ?_⟩
    rw [AffineMap.linear_apply_vsub, ha₁, vadd_vsub]
  let b₂ := Module.finBasis K V₂
  choose v hv using fun i ↦ hlin_surj (b₂ i)
  let g : V₂ →ₗ[K] V₁ := b₂.constr K v
  have hfg : ∀ w : V₂, f.linear (g w) = w := by
    have hcomp : f.linear.comp g = LinearMap.id :=
      b₂.ext fun i ↦ by simp [g, hv]
    intro w
    exact LinearMap.congr_fun hcomp w
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨a, haO, rfl⟩
  let s : B →ᵃ[K] A := AffineMap.mk' (fun z ↦ g (z -ᵥ f a) +ᵥ a) g (f a) fun _ ↦ by simp
  refine ⟨s ⁻¹' O, ?_, hO.preimage (affineMap_continuous_zariski s), ?_⟩
  · rintro z hz
    refine ⟨s z, hz, ?_⟩
    simp [s, AffineMap.map_vadd, hfg]
  · simp [s, haO]

/-- Specialization of `affineMap_isOpenMap_zariski` to surjective `K`-linear maps between
finite-dimensional `K`-vector spaces. -/
theorem linearMap_isOpenMap_zariski
    {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {f : V₁ →ₗ[K] V₂} (hf : Function.Surjective f) :
    @IsOpenMap V₁ V₂
      (affineSpaceZariskiTopology K V₁ V₁) (affineSpaceZariskiTopology K V₂ V₂) f :=
  affineMap_isOpenMap_zariski (f := f.toAffineMap) hf

end OpenMap

section SmallOpenIntersection

universe u uK uV uA uΛ

private lemma nonempty_iInter_basicOpen_fin_of_card_lt
    {K : Type uK} [Field K] [Infinite K] {Λ : Type uΛ}
    (hcard : Cardinal.lift.{uK, uΛ} (#Λ) < Cardinal.lift.{uΛ, uK} (#K)) :
    ∀ (n : ℕ) (p : Λ → MvPolynomial (Fin n) K),
      (∀ i, p i ≠ 0) → ∃ x : Fin n → K, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨0, fun i h0 ↦ hp i ?_⟩
    exact MvPolynomial.aeval_injective_iff_of_isEmpty.2 (RingHom.injective (algebraMap K K))
      (by simpa [MvPolynomial.aeval_def] using h0)
  | succ n ih =>
    intro p hp
    let P : Λ → Polynomial (MvPolynomial (Fin n) K) :=
      fun i ↦ MvPolynomial.finSuccEquiv K n (p i)
    have hPne : ∀ i, P i ≠ 0 := fun i h0 ↦
      hp i ((MvPolynomial.finSuccEquiv K n).injective (by simpa [P] using h0))
    have hlead : ∀ i, (P i).leadingCoeff ≠ 0 :=
      fun i ↦ Polynomial.leadingCoeff_ne_zero.2 (hPne i)
    obtain ⟨s, hs⟩ := ih (fun i ↦ (P i).leadingCoeff) hlead
    let Q : Λ → Polynomial K := fun i ↦ Polynomial.map (MvPolynomial.eval s) (P i)
    have hQne : ∀ i, Q i ≠ 0 := by
      intro i h0
      have hc := congrArg (fun q : Polynomial K ↦ q.coeff (P i).natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
      exact hs i hc
    let R : Λ → Set K := fun i ↦ {y : K | (Q i).eval y = 0}
    have hRfin : ∀ i, (R i).Finite := by
      intro i
      refine ((Q i).roots.toFinset.finite_toSet).subset fun y hy ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQne i)]
      exact hy
    have hcompl : (⋃ i : Λ, R i)ᶜ.Nonempty := by
      by_cases hfin : Finite Λ
      · have hUfin : (⋃ i : Λ, R i).Finite := Set.finite_iUnion hRfin
        have hdiff : (Set.univ \ ⋃ i : Λ, R i).Infinite := Set.infinite_univ.sdiff hUfin
        rw [← Set.compl_eq_univ_sdiff] at hdiff
        exact hdiff.nonempty
      · have : Infinite Λ := not_finite_iff_infinite.1 hfin
        have haleph_le_Λ : ℵ₀ ≤ Cardinal.lift.{uK, uΛ} (#Λ) := by
          simp [Cardinal.aleph0_le_mk]
        have haleph_lt_K : ℵ₀ < Cardinal.lift.{uΛ, uK} (#K) :=
          haleph_le_Λ.trans_lt hcard
        have hiSup_le : (⨆ i : Λ, Cardinal.lift.{uΛ, uK} (#(R i))) ≤ ℵ₀ := by
          refine ciSup_le fun i ↦ ?_
          have hRi_lt : #(R i) < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.2 (hRfin i)
          have hRi_lift : Cardinal.lift.{uΛ, uK} (#(R i)) < ℵ₀ := by
            have hlt := Cardinal.lift_lt.{uK, uΛ}.2 hRi_lt
            simpa only [Cardinal.lift_aleph0] using hlt
          exact hRi_lift.le
        have hmul_lt :
            Cardinal.lift.{uK, uΛ} (#Λ) * (⨆ i : Λ, Cardinal.lift.{uΛ, uK} (#(R i))) <
              Cardinal.lift.{uΛ, uK} (#K) :=
          Cardinal.mul_lt_of_lt haleph_lt_K.le hcard (hiSup_le.trans_lt haleph_lt_K)
        have hU_lt : Cardinal.lift.{uΛ, uK} (#(⋃ i : Λ, R i)) < Cardinal.lift.{uΛ, uK} (#K) :=
          (Cardinal.mk_iUnion_le_lift R).trans_lt hmul_lt
        rw [Cardinal.lift_lt] at hU_lt
        exact Cardinal.compl_nonempty_of_mk_lt_mk hU_lt
    obtain ⟨y, hy⟩ := hcompl
    refine ⟨Fin.cons y s, fun i ↦ ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    intro hev
    exact hy (Set.mem_iUnion.2 ⟨i, hev⟩)

/-- Lemma: Over an infinite field `K`, any family of
fewer than `|K|` nonempty Zariski-open subsets of a nonempty finite-dimensional affine `K`-space
`A` has nonempty intersection. Stated across arbitrary universes `uK`, `uV`, `uA`, `uΛ` via
`Cardinal.lift`. -/
theorem nonempty_iInter_zariskiOpen_of_card_lt
    {K : Type uK} {V : Type uV} {A : Type uA} {Λ : Type uΛ}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A]
    (hcard : Cardinal.lift.{uK, uΛ} (#Λ) < Cardinal.lift.{uΛ, uK} (#K))
    {O : Λ → Set A}
    (hopen : ∀ i, @IsOpen A (affineSpaceZariskiTopology K V A) (O i))
    (hne : ∀ i, (O i).Nonempty) :
    (⋂ i, O i).Nonempty := by
  classical
  let e := defaultAffineCoordEquiv K V A
  have hesymm : @Continuous (Fin (Module.finrank K V) → K) A
      (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))
      (affineSpaceZariskiTopology K V A) e.symm := by
    rw [← affineSpaceZariskiTopology_fun K (Fin (Module.finrank K V))]
    exact affineMap_continuous_zariski e.symm.toAffineMap
  have hO' : ∀ i, @IsOpen (Fin (Module.finrank K V) → K)
      (AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V)))
      (e.symm ⁻¹' O i) := fun i ↦ by
    let _ : TopologicalSpace A := affineSpaceZariskiTopology K V A
    let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
      AlgebraicGeometry.affineZariskiTopology K (Fin (Module.finrank K V))
    exact (hopen i).preimage hesymm
  have hne' : ∀ i, (e.symm ⁻¹' O i).Nonempty := fun i ↦ by
    obtain ⟨a, ha⟩ := hne i
    exact ⟨e a, by simpa using ha⟩
  choose p hp_ne hp_sub using fun i ↦ exists_basicOpen_subset_of_isOpen (hO' i) (hne' i)
  obtain ⟨x, hx⟩ := nonempty_iInter_basicOpen_fin_of_card_lt hcard
    (Module.finrank K V) p hp_ne
  refine ⟨e.symm x, Set.mem_iInter.2 fun i ↦ ?_⟩
  exact hp_sub i (hx i)

/-- Same-universe specialization of `nonempty_iInter_zariskiOpen_of_card_lt` when `Λ` and `K`
live in the same universe `Type u`. -/
theorem nonempty_iInter_zariskiOpen_of_mk_lt
    {K : Type u} {V : Type*} {A : Type*} {Λ : Type u}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A]
    (hcard : #Λ < #K) {O : Λ → Set A}
    (hopen : ∀ i, @IsOpen A (affineSpaceZariskiTopology K V A) (O i))
    (hne : ∀ i, (O i).Nonempty) :
    (⋂ i, O i).Nonempty :=
  nonempty_iInter_zariskiOpen_of_card_lt (Cardinal.lift_lt.2 hcard) hopen hne

/-- Finite-index specialization of `nonempty_iInter_zariskiOpen_of_card_lt`: over an infinite field
`K`, any finite family of nonempty Zariski-open subsets of `A` has nonempty intersection. -/
theorem nonempty_iInter_zariskiOpen_of_finite
    {K : Type uK} {V : Type uV} {A : Type uA} {Λ : Type uΛ}
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddTorsor V A] [Finite Λ] {O : Λ → Set A}
    (hopen : ∀ i, @IsOpen A (affineSpaceZariskiTopology K V A) (O i))
    (hne : ∀ i, (O i).Nonempty) :
    (⋂ i, O i).Nonempty := by
  have hcard : Cardinal.lift.{uK, uΛ} (#Λ) < Cardinal.lift.{uΛ, uK} (#K) := by
    have h1 : Cardinal.lift.{uK, uΛ} (#Λ) < ℵ₀ := by
      simp [Cardinal.mk_lt_aleph0]
    have h2 : ℵ₀ ≤ Cardinal.lift.{uΛ, uK} (#K) := by
      simp [Cardinal.aleph0_le_mk]
    exact h1.trans_le h2
  exact nonempty_iInter_zariskiOpen_of_card_lt hcard hopen hne

end SmallOpenIntersection

end Papers.arxiv_2610_22247
