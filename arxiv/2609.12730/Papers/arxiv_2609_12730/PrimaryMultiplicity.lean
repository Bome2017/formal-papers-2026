module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Papers.arxiv_2609_12730.Decomposition
public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.HilbertSeries

import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Primary Decomposition Multiplicity, Exact-Sequence Additivity, and Variable Elimination

This module establishes, under standard Lean axioms, the graded Hilbert-series and
multiplicity calculus for homogeneous ideals in multivariate polynomial rings over a field `K`:

* Short-exact-sequence additivity of `hilbertFun` and `hilbertSeries` for intersections and sums
  of homogeneous ideals (`hilbertFun_inf_add_hilbertFun_sup`, `hilbertSeries_inf_eq`).
* Invariance of `hilbertFun`, `hilbertSeries`, `krullDimQuotient`, `Ideal.height`,
  `hilbertNumerator`, and `hilbertCoeff` under variable renamings `MvPolynomial.renameEquiv`.
* Tensor-product multiplicativity on disjoint variable sets
  (`hilbertFun_map_inl_sup_map_inr`, `hilbertSeries_map_inl_sup_map_inr`,
  `krullDimQuotient_map_inl_sup_map_inr`, `hilbertNumerator_map_inl_sup_map_inr`,
  `hilbertCoeff_zero_map_inl_sup_map_inr`), pure free-variable extensions (`hilbertSeries_bot`,
  `hilbertSeries_map_inl`, `krullDimQuotient_map_inl`, `hilbertCoeff_map_inl`), and variable
  elimination modulo `varIdeal` (including `varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v`).
* Dimension-gap and height-gap preservation of low-degree Hilbert coefficients
  (`hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt`,
  `hilbertCoeff_inf_eq_left_of_height_lt`, and their right-hand counterparts).
* Additivity of multiplicity `e_0` over top-dimensional primary components in an irredundant
  primary decomposition (`hilbertCoeff_zero_of_primary_decomposition`,
  `hilbertCoeff_zero_of_isMinimalPrimaryDecomposition`).

## Main declarations

* `Papers.«arxiv-2609.12730».hilbertFun_inf_add_hilbertFun_sup`,
  `Papers.«arxiv-2609.12730».hilbertSeries_inf_eq`
* `Papers.«arxiv-2609.12730».hilbertSeries_map_renameEquiv`,
  `Papers.«arxiv-2609.12730».height_map_renameEquiv`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_map_renameEquiv`
* `Papers.«arxiv-2609.12730».hilbertSeries_map_inl_sup_map_inr`,
  `Papers.«arxiv-2609.12730».hilbertSeries_bot`,
  `Papers.«arxiv-2609.12730».hilbertSeries_map_inl`,
  `Papers.«arxiv-2609.12730».hilbertSeries_irrel_sup_map_inl`,
  `Papers.«arxiv-2609.12730».hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal`
* `Papers.«arxiv-2609.12730».hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_inf_eq_right_of_height_lt`
* `Papers.«arxiv-2609.12730».hilbertCoeff_zero_of_primary_decomposition`,
  `Papers.«arxiv-2609.12730».hilbertCoeff_zero_of_isMinimalPrimaryDecomposition`

## Source correspondence

* Section 2.1 (`arx-corrected.tex` lines 138–158): `hilbertFun_inf_add_hilbertFun_sup`,
  `hilbertSeries_inf_add_hilbertSeries_sup`, `hilbertSeries_inf_eq`.
* Section 2.1, Lemma 2.1 (`arx-corrected.tex` lines 159–166):
  `hilbertCoeff_zero_of_primary_decomposition`,
  `hilbertCoeff_zero_of_isMinimalPrimaryDecomposition`.
* Section 3 (`arx-corrected.tex` lines 267–281) & Section 4 (`arx-corrected.tex` lines 450,
  464–476): `hilbertSeries_map_inl_sup_map_inr`, `hilbertSeries_varIdeal_sup_map`,
  `hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal`,
  `hilbertCoeff_inf_eq_left_of_height_lt`, `hilbertCoeff_inf_eq_right_of_height_lt`.
-/

public section

namespace Papers.arxiv_2609_12730

open scoped DirectSum TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Short-exact-sequence additivity for homogeneous ideals -/

section GradedSESAdditivity

@[simp]
theorem hilbertFun_top (K : Type*) [Field K] {ι : Type*} (n : ℕ) :
    hilbertFun K (⊤ : Ideal (MvPolynomial ι K)) n = 0 := by
  rw [hilbertFun_def]
  have hbot : TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule ι K) (⊤ : Ideal (MvPolynomial ι K)) n = ⊥ := by
    rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
    exact fun _ _ ↦ Submodule.mem_top
  rw [hbot, finrank_bot]

@[simp]
theorem hilbertSeries_top (K : Type*) [Field K] {ι : Type*} :
    hilbertSeries K (⊤ : Ideal (MvPolynomial ι K)) = 0 := by
  ext n
  rw [coeff_hilbertSeries_eq_hilbertFun, hilbertFun_top, Nat.cast_zero, map_zero]

private lemma quotientPiece_factor_mem {K : Type*} [Field K] {ι : Type*}
    {I J : Ideal (MvPolynomial ι K)} (hIJ : I ≤ J) {n : ℕ}
    {x : MvPolynomial ι K ⧸ I}
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I n) :
    Ideal.Quotient.factor hIJ x ∈
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) J n := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hx
  rw [Ideal.Quotient.factor_mk]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J hp

private lemma factor_smul {K : Type*} [Field K] {ι : Type*} {I J : Ideal (MvPolynomial ι K)}
    (hIJ : I ≤ J) (r : K) (x : MvPolynomial ι K ⧸ I) :
    Ideal.Quotient.factor hIJ (r • x) = r • Ideal.Quotient.factor hIJ x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (r • p)) =
    r • Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I p)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  rfl

/-- Degree-`n` additivity of the Hilbert function for two homogeneous ideals `I` and `J`:
`HF(S / (I ⊓ J), n) + HF(S / (I ⊔ J), n) = HF(S / I, n) + HF(S / J, n)`. -/
theorem hilbertFun_inf_add_hilbertFun_sup (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I J : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) (n : ℕ) :
    hilbertFun K (I ⊓ J) n + hilbertFun K (I ⊔ J) n =
      hilbertFun K I n + hilbertFun K J n := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule ι K
  let f : TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊓ J) n →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I n × TauCeti.GradedAlgebra.quotientPiece 𝒜 J n :=
    { toFun := fun x ↦
        (⟨Ideal.Quotient.factor inf_le_left x.1, quotientPiece_factor_mem inf_le_left x.2⟩,
         ⟨Ideal.Quotient.factor inf_le_right x.1, quotientPiece_factor_mem inf_le_right x.2⟩)
      map_add' := fun a b ↦ Prod.ext
        (Subtype.ext (map_add (Ideal.Quotient.factor inf_le_left) a.1 b.1))
        (Subtype.ext (map_add (Ideal.Quotient.factor inf_le_right) a.1 b.1))
      map_smul' := fun r a ↦ Prod.ext
        (Subtype.ext (factor_smul inf_le_left r a.1))
        (Subtype.ext (factor_smul inf_le_right r a.1)) }
  let g : TauCeti.GradedAlgebra.quotientPiece 𝒜 I n ×
      TauCeti.GradedAlgebra.quotientPiece 𝒜 J n →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ J) n :=
    { toFun := fun xy ↦
        ⟨Ideal.Quotient.factor le_sup_left xy.1.1 - Ideal.Quotient.factor le_sup_right xy.2.1,
          sub_mem (quotientPiece_factor_mem le_sup_left xy.1.2)
            (quotientPiece_factor_mem le_sup_right xy.2.2)⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; ring
      map_smul' := fun r a ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul]
        change Ideal.Quotient.factor le_sup_left (r • a.1.1) -
            Ideal.Quotient.factor le_sup_right (r • a.2.1) =
          r • (Ideal.Quotient.factor le_sup_left a.1.1 - Ideal.Quotient.factor le_sup_right a.2.1)
        rw [factor_smul, factor_smul, smul_sub] }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨p, -, hp⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (I ⊓ J)).mp x.2
    obtain ⟨q, -, hq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (I ⊓ J)).mp y.2
    have h1 := congrArg (fun z : _ × _ ↦ z.1.1) hxy
    have h2 := congrArg (fun z : _ × _ ↦ z.2.1) hxy
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    rw [← hp, ← hq, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at h1 h2
    rw [Ideal.Quotient.eq] at h1 h2
    exact Subtype.ext (by rw [← hp, ← hq, Ideal.Quotient.eq]; exact Ideal.mem_inf.mpr ⟨h1, h2⟩)
  have hg_surj : Function.Surjective g := by
    intro z
    obtain ⟨p, hp, hzp⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (I ⊔ J)).mp z.2
    refine ⟨(⟨Ideal.Quotient.mk I p, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hp⟩, 0),
      Subtype.ext ?_⟩
    change Ideal.Quotient.factor le_sup_left (Ideal.Quotient.mk I p) -
        Ideal.Quotient.factor le_sup_right (0 : MvPolynomial ι K ⧸ J) = z.1
    rw [Ideal.Quotient.factor_mk, map_zero, sub_zero, hzp]
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Prod.ext_iff, Subtype.ext_iff]
    refine ⟨fun h0 ↦ ?_, fun ⟨z, hz1, hz2⟩ ↦ ?_⟩
    · obtain ⟨p, hp, hpx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.2
      obtain ⟨q, hq, hqy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.2
      have hsub_mem : p - q ∈ I ⊔ J := by
        change Ideal.Quotient.factor le_sup_left x.1 -
            Ideal.Quotient.factor le_sup_right y.1 = 0 at h0
        rw [← hpx, ← hqy, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
          ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      obtain ⟨a, haI, b, hbJ, hab⟩ := Submodule.mem_sup.mp hsub_mem
      let a' : MvPolynomial ι K := (DirectSum.decompose 𝒜 a n : MvPolynomial ι K)
      let b' : MvPolynomial ι K := (DirectSum.decompose 𝒜 b n : MvPolynomial ι K)
      have ha'I : a' ∈ I := hI n haI
      have hb'J : b' ∈ J := hJ n hbJ
      have ha'A : a' ∈ 𝒜 n := (DirectSum.decompose 𝒜 a n).2
      have hab_eq : a' + b' = p - q := by
        have hdec : DirectSum.decompose 𝒜 (a + b) n = DirectSum.decompose 𝒜 (p - q) n :=
          congrArg (fun t ↦ DirectSum.decompose 𝒜 t n) hab
        have h1 : (DirectSum.decompose 𝒜 (a + b) n : MvPolynomial ι K) = a' + b' := by
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        have h2 : (DirectSum.decompose 𝒜 (p - q) n : MvPolynomial ι K) = p - q :=
          DirectSum.decompose_of_mem_same 𝒜 (sub_mem hp hq)
        rw [← h1, ← h2, hdec]
      have hpa_eq : p - a' = q + b' := by
        calc p - a' = (p - q) + q - a' := by ring
          _ = (a' + b') + q - a' := by rw [← hab_eq]
          _ = q + b' := by ring
      refine ⟨⟨Ideal.Quotient.mk (I ⊓ J) (p - a'),
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (I ⊓ J) (sub_mem hp ha'A)⟩, ?_, ?_⟩
      · change Ideal.Quotient.factor inf_le_left (Ideal.Quotient.mk (I ⊓ J) (p - a')) = x.1
        rw [Ideal.Quotient.factor_mk, ← hpx, Ideal.Quotient.eq]
        simpa [sub_sub_cancel_left] using neg_mem ha'I
      · change Ideal.Quotient.factor inf_le_right (Ideal.Quotient.mk (I ⊓ J) (p - a')) = y.1
        rw [hpa_eq, Ideal.Quotient.factor_mk, ← hqy, Ideal.Quotient.eq]
        simpa [add_sub_cancel_left] using hb'J
    · change Ideal.Quotient.factor le_sup_left x.1 -
          Ideal.Quotient.factor le_sup_right y.1 = 0
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hz1 hz2
      obtain ⟨s, -, hsz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (I ⊓ J)).mp z.2
      rw [← hz1, ← hz2, ← hsz, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
        Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, sub_self]
  have hfin := hex.finrank_eq_add hf_inj hg_surj
  rw [Module.finrank_prod] at hfin
  rw [hilbertFun_def, hilbertFun_def, hilbertFun_def, hilbertFun_def]
  exact hfin.symm

/-- Additivity of the Hilbert series for two homogeneous ideals `I` and `J`:
`HS(S / (I ⊓ J)) + HS(S / (I ⊔ J)) = HS(S / I) + HS(S / J)`. -/
theorem hilbertSeries_inf_add_hilbertSeries_sup (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I J : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) :
    hilbertSeries K (I ⊓ J) + hilbertSeries K (I ⊔ J) =
      hilbertSeries K I + hilbertSeries K J := by
  ext n
  simp only [map_add, coeff_hilbertSeries_eq_hilbertFun]
  exact_mod_cast hilbertFun_inf_add_hilbertFun_sup K hI hJ n

theorem hilbertSeries_inf_eq (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I J : Ideal (MvPolynomial ι K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) :
    hilbertSeries K (I ⊓ J) =
      hilbertSeries K I + hilbertSeries K J - hilbertSeries K (I ⊔ J) :=
  eq_sub_of_add_eq (hilbertSeries_inf_add_hilbertSeries_sup K hI hJ)

end GradedSESAdditivity

/-! ### Variable renaming invariance and ideal transport -/

section RenamingInvariance

/-- Mapping a homogeneous ideal along `MvPolynomial.rename f` preserves homogeneity. -/
theorem isHomogeneous_map_rename (K : Type*) [CommRing K] {ι₁ ι₂ : Type*} (f : ι₁ → ι₂)
    {I : Ideal (MvPolynomial ι₁ K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) :
    (I.map (MvPolynomial.rename f).toRingHom).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule ι₂ K) := by
  rw [Ideal.IsHomogeneous.iff_exists] at hI
  obtain ⟨S, rfl⟩ := hI
  rw [Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := s.2
  refine ⟨d, ?_⟩
  rw [MvPolynomial.mem_homogeneousSubmodule] at hd ⊢
  exact hd.rename_isHomogeneous

private lemma map_renameEquiv_symm_self {K : Type*} [CommRing K] {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) :
    (I.map (MvPolynomial.renameEquiv K e).toRingHom).map
        (MvPolynomial.renameEquiv K e.symm).toRingHom = I := by
  rw [Ideal.map_map]
  convert Ideal.map_id I
  exact MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun p ↦ by simp)

private lemma isHomogeneous_map_renameEquiv_iff {K : Type*} [CommRing K] {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) :
    (I.map (MvPolynomial.renameEquiv K e).toRingHom).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule ι₂ K) ↔
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHomogeneous_map_rename K e h⟩
  rw [← map_renameEquiv_symm_self e I]
  exact isHomogeneous_map_rename K e.symm h

private lemma map_renameEquiv_eq_top_iff {K : Type*} [CommRing K] {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) :
    I.map (MvPolynomial.renameEquiv K e).toRingHom = ⊤ ↔ I = ⊤ := by
  let φ := MvPolynomial.renameEquiv K e
  refine ⟨fun htop ↦ ?_, fun htop ↦ by subst htop; exact Ideal.map_top _⟩
  have h1 : (1 : MvPolynomial ι₂ K) ∈ I.map φ.toRingHom := htop ▸ Submodule.mem_top
  rw [Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective] at h1
  rcases h1 with ⟨x, hx, hx1⟩
  have hx' : x = 1 := φ.injective (by simpa using hx1)
  exact Ideal.eq_top_of_isUnit_mem I (hx' ▸ hx) isUnit_one

private noncomputable def quotientPieceRenameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) (j : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι₁ K) I j ≃ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι₂ K)
        (I.map (MvPolynomial.renameEquiv K e).toRingHom) j := by
  let φ := MvPolynomial.renameEquiv K e
  have hIJ : I.map (MvPolynomial.renameEquiv K e).toRingHom =
      I.map (φ : MvPolynomial ι₁ K →+* MvPolynomial ι₂ K) := rfl
  let ψ := Ideal.quotientEquivAlg I (I.map (MvPolynomial.renameEquiv K e).toRingHom) φ hIJ
  have hmap : (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule ι₁ K) I j).map ψ.toLinearEquiv.toLinearMap =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule ι₂ K) (I.map φ.toRingHom) j := by
    ext y
    simp only [Submodule.mem_map, TauCeti.GradedAlgebra.mem_quotientPiece_iff,
      MvPolynomial.mem_homogeneousSubmodule, AlgEquiv.toLinearEquiv_toLinearMap,
      AlgEquiv.toLinearMap_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨φ p, by simpa [φ] using hp.rename_isHomogeneous, ?_⟩
      exact (Ideal.quotientEquivAlg_mk _ φ hIJ p).symm
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk I (φ.symm q), ⟨φ.symm q, ?_, rfl⟩, ?_⟩
      · simpa [φ] using hq.rename_isHomogeneous
      · change Ideal.quotientEquivAlg I _ φ hIJ (Ideal.Quotient.mk I (φ.symm q)) = _
        rw [Ideal.quotientEquivAlg_mk _ φ hIJ, φ.apply_symm_apply]
  exact (ψ.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)

theorem hilbertFun_map_renameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) (j : ℕ) :
    hilbertFun K (I.map (MvPolynomial.renameEquiv K e).toRingHom) j = hilbertFun K I j := by
  rw [hilbertFun_def, hilbertFun_def]
  exact (quotientPieceRenameEquiv K e I j).symm.finrank_eq

theorem hilbertSeries_map_renameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) :
    hilbertSeries K (I.map (MvPolynomial.renameEquiv K e).toRingHom) = hilbertSeries K I := by
  ext j
  rw [coeff_hilbertSeries_eq_hilbertFun, coeff_hilbertSeries_eq_hilbertFun,
    hilbertFun_map_renameEquiv]

theorem krullDimQuotient_map_renameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) :
    krullDimQuotient K (I.map (MvPolynomial.renameEquiv K e).toRingHom) =
      krullDimQuotient K I := by
  rw [krullDimQuotient_def, krullDimQuotient_def]
  have h := ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquivAlg I (I.map (MvPolynomial.renameEquiv K e).toRingHom)
      (MvPolynomial.renameEquiv K e) rfl).toRingEquiv
  rw [h]

private lemma height_map_ringEquiv_le {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map e.toRingHom).height ≤ I.height := by
  have he_comap : ∀ J : Ideal R, J.map e.toRingHom = J.comap e.symm.toRingHom := fun J ↦ by
    ext y
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
  let φ : PrimeSpectrum R ≃o PrimeSpectrum S :=
    { toFun := fun p ↦ ⟨p.asIdeal.map e.toRingHom, by
        rw [he_comap]; exact Ideal.IsPrime.comap _⟩
      invFun := fun q ↦ ⟨q.asIdeal.comap e.toRingHom, Ideal.IsPrime.comap _⟩
      left_inv := fun p ↦ PrimeSpectrum.ext (by dsimp only; rw [he_comap]; ext x; simp)
      right_inv := fun q ↦
        PrimeSpectrum.ext (Ideal.map_comap_of_surjective e.toRingHom e.surjective q.asIdeal)
      map_rel_iff' := fun {p₁ p₂} ↦ by
        change p₁.asIdeal.map e.toRingHom ≤ p₂.asIdeal.map e.toRingHom ↔ p₁.asIdeal ≤ p₂.asIdeal
        rw [Ideal.map_le_iff_le_comap, he_comap]
        exact ⟨fun h x hx ↦ by simpa using h hx, fun h x hx ↦ by simpa using h hx⟩ }
  rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun p hp ↦ ?_
  have : p.IsPrime := hp.isPrime
  let q : PrimeSpectrum S := φ ⟨p, this⟩
  have hq_min : q.asIdeal ∈ (I.map e.toRingHom).minimalPrimes := by
    refine ⟨⟨q.isPrime, Ideal.map_mono hp.le⟩, fun r ⟨hr_prime, hIr⟩ hrq ↦ ?_⟩
    have hr_le : r.comap e.toRingHom ≤ p := fun x hx ↦ by
      have hxq : e x ∈ p.map e.toRingHom := hrq (Ideal.mem_comap.mp hx)
      rw [he_comap] at hxq
      simpa using Ideal.mem_comap.mp hxq
    have hIp_le : p ≤ r.comap e.toRingHom :=
      hp.2 ⟨Ideal.IsPrime.comap _, Ideal.map_le_iff_le_comap.mp hIr⟩ hr_le
    intro y hy
    change y ∈ p.map e.toRingHom at hy
    rw [he_comap] at hy
    have hy' : e.symm y ∈ r.comap e.toRingHom := hIp_le (Ideal.mem_comap.mp hy)
    simpa using Ideal.mem_comap.mp hy'
  have hht_eq : q.asIdeal.height = p.height := by
    rw [PrimeSpectrum.height_eq_orderHeight q, PrimeSpectrum.height_eq_orderHeight ⟨p, this⟩]
    exact Order.height_orderIso φ ⟨p, this⟩
  exact (iInf₂_le q.asIdeal hq_min).trans_eq hht_eq

theorem height_map_renameEquiv (K : Type*) [CommRing K] {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Ideal (MvPolynomial ι₁ K)) :
    (I.map (MvPolynomial.renameEquiv K e).toRingHom).height = I.height := by
  refine le_antisymm (height_map_ringEquiv_le (MvPolynomial.renameEquiv K e).toRingEquiv I) ?_
  conv_lhs => rw [← map_renameEquiv_symm_self e I]
  exact height_map_ringEquiv_le (MvPolynomial.renameEquiv K e.symm).toRingEquiv _

theorem hilbertNumerator_map_renameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*} [Finite ι₁]
    [Finite ι₂] (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) :
    hilbertNumerator K (I.map (MvPolynomial.renameEquiv K e).toRingHom) =
      hilbertNumerator K I := by
  by_cases hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K) ∧ I ≠ ⊤
  · have hI' : (I.map (MvPolynomial.renameEquiv K e).toRingHom).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule ι₂ K) :=
      (isHomogeneous_map_renameEquiv_iff e I).mpr hI.1
    have hI'_ne : I.map (MvPolynomial.renameEquiv K e).toRingHom ≠ ⊤ := by
      rw [ne_eq, map_renameEquiv_eq_top_iff e I]; exact hI.2
    have hmul := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI.1 hI.2
    rw [← hilbertSeries_map_renameEquiv K e I, ← krullDimQuotient_map_renameEquiv K e I] at hmul
    have hpos : (hilbertNumerator K I).eval 1 ≠ 0 := by
      have h1 := one_le_eval_one_hilbertNumerator K hI.1 hI.2
      omega
    exact (krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hI' hI'_ne hmul hpos).2
  · have hnot : ¬ ((I.map (MvPolynomial.renameEquiv K e).toRingHom).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule ι₂ K) ∧
        I.map (MvPolynomial.renameEquiv K e).toRingHom ≠ ⊤) := by
      rintro ⟨h1, h2⟩
      exact hI ⟨(isHomogeneous_map_renameEquiv_iff e I).mp h1,
        fun htop ↦ h2 ((map_renameEquiv_eq_top_iff e I).mpr htop)⟩
    classical
    rw [hilbertNumerator_def, hilbertNumerator_def]
    split_ifs; simp_all

theorem hilbertCoeff_map_renameEquiv (K : Type*) [Field K] {ι₁ ι₂ : Type*} [Finite ι₁]
    [Finite ι₂] (e : ι₁ ≃ ι₂) (I : Ideal (MvPolynomial ι₁ K)) (j : ℕ) :
    hilbertCoeff K (I.map (MvPolynomial.renameEquiv K e).toRingHom) j = hilbertCoeff K I j := by
  rw [hilbertCoeff_def, hilbertCoeff_def, hilbertNumerator_map_renameEquiv]

end RenamingInvariance

/-! ### Tensor-product multiplicativity, free-variable extensions, and variable elimination -/

section TensorAndElimination

private lemma tensorEquivSum_comp_includeLeft (K : Type*) [CommRing K] (ι₁ ι₂ : Type*) :
    (MvPolynomial.tensorEquivSum K ι₁ ι₂ K).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      MvPolynomial.rename (Sum.inl : ι₁ → ι₁ ⊕ ι₂) :=
  MvPolynomial.algHom_ext fun i ↦ by simp [Algebra.TensorProduct.includeLeft_apply]

private lemma tensorEquivSum_comp_includeRight (K : Type*) [CommRing K] (ι₁ ι₂ : Type*) :
    (MvPolynomial.tensorEquivSum K ι₁ ι₂ K).toAlgHom.comp Algebra.TensorProduct.includeRight =
      MvPolynomial.rename (Sum.inr : ι₂ → ι₁ ⊕ ι₂) :=
  MvPolynomial.algHom_ext fun j ↦ by simp [Algebra.TensorProduct.includeRight_apply]

private lemma isInternal_eq_of_le {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
    {C Q : ℕ → Submodule K M} (hC : DirectSum.IsInternal C) (hQ : DirectSum.IsInternal Q)
    (hCQ : ∀ n, C n ≤ Q n) (n : ℕ) : C n = Q n := by
  refine le_antisymm (hCQ n) fun z hz ↦ ?_
  let _ := hC.chooseDecomposition
  let _ := hQ.chooseDecomposition
  have hdec := DirectSum.map_decompose_shift C Q (AddMonoidHom.id M) id Function.injective_id
    (fun i x hx ↦ hCQ i hx) n z
  simp only [AddMonoidHom.id_apply, id_eq, DirectSum.decompose_of_mem_same Q hz] at hdec
  exact hdec ▸ (DirectSum.decompose C z n).2

theorem hilbertFun_map_inl_sup_map_inr (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K)) (n : ℕ) :
    hilbertFun K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) n =
      ∑ ij ∈ Finset.antidiagonal n, hilbertFun K I₁ ij.1 * hilbertFun K I₂ ij.2 := by
  classical
  let 𝒜₁ := MvPolynomial.homogeneousSubmodule ι₁ K
  let 𝒜₂ := MvPolynomial.homogeneousSubmodule ι₂ K
  let 𝒜 := MvPolynomial.homogeneousSubmodule (ι₁ ⊕ ι₂) K
  let I : Ideal (MvPolynomial (ι₁ ⊕ ι₂) K) :=
    I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
      I₂.map (MvPolynomial.rename Sum.inr).toRingHom
  have hI : I.IsHomogeneous 𝒜 :=
    (isHomogeneous_map_rename K Sum.inl hI₁).sup (isHomogeneous_map_rename K Sum.inr hI₂)
  let eSum := MvPolynomial.tensorEquivSum K ι₁ ι₂ K
  have hI_map : I =
      (I₁.map (Algebra.TensorProduct.includeLeft :
          MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K) ⊔
        I₂.map (Algebra.TensorProduct.includeRight :
          MvPolynomial ι₂ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K)).map
        (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K →+*
          MvPolynomial (ι₁ ⊕ ι₂) K) := by
    have hL : (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K →+*
        MvPolynomial (ι₁ ⊕ ι₂) K).comp
          (Algebra.TensorProduct.includeLeft :
            MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K) =
        (MvPolynomial.rename Sum.inl).toRingHom :=
      congrArg AlgHom.toRingHom (tensorEquivSum_comp_includeLeft K ι₁ ι₂)
    have hR : (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K →+*
        MvPolynomial (ι₁ ⊕ ι₂) K).comp
          (Algebra.TensorProduct.includeRight :
            MvPolynomial ι₂ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K) =
        (MvPolynomial.rename Sum.inr).toRingHom :=
      congrArg AlgHom.toRingHom (tensorEquivSum_comp_includeRight K ι₁ ι₂)
    dsimp only [I]
    rw [Ideal.map_sup]
    congr 1
    · exact ((I₁.map_map (Algebra.TensorProduct.includeLeft :
          MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K).toRingHom
        (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K →+*
          MvPolynomial (ι₁ ⊕ ι₂) K)).trans (by rw [← hL]; rfl)).symm
    · exact ((I₂.map_map (Algebra.TensorProduct.includeRight :
          MvPolynomial ι₂ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K).toRingHom
        (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K →+*
          MvPolynomial (ι₁ ⊕ ι₂) K)).trans (by rw [← hR]; rfl)).symm
  let E : (MvPolynomial ι₁ K ⧸ I₁) ⊗[K] (MvPolynomial ι₂ K ⧸ I₂) ≃ₐ[K]
      MvPolynomial (ι₁ ⊕ ι₂) K ⧸ I :=
    (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := K) I₁ I₂).trans
      (Ideal.quotientEquivAlg _ I eSum hI_map)
  have hE_tmul : ∀ (a : MvPolynomial ι₁ K) (b : MvPolynomial ι₂ K),
      E (Ideal.Quotient.mk I₁ a ⊗ₜ[K] Ideal.Quotient.mk I₂ b) =
        Ideal.Quotient.mk I (MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b) := by
    intro a b
    change Ideal.quotientEquivAlg _ I eSum hI_map
      (Algebra.TensorProduct.quotientTensorQuotientEquiv (A := K) I₁ I₂
        (Ideal.Quotient.mk I₁ a ⊗ₜ[K] Ideal.Quotient.mk I₂ b)) = _
    rw [Algebra.TensorProduct.quotientTensorQuotientEquiv_tmul,
      Ideal.quotientEquivAlg_mk I eSum hI_map]
    congr 1
    calc (eSum : MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K → MvPolynomial (ι₁ ⊕ ι₂) K)
          (a ⊗ₜ[K] b)
        = eSum ((a ⊗ₜ[K] 1) * (1 ⊗ₜ[K] b)) := by simp
      _ = (eSum.toAlgHom.comp
            (Algebra.TensorProduct.includeLeft :
              MvPolynomial ι₁ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K)) a *
          (eSum.toAlgHom.comp
            (Algebra.TensorProduct.includeRight :
              MvPolynomial ι₂ K →ₐ[K] MvPolynomial ι₁ K ⊗[K] MvPolynomial ι₂ K)) b := by
          rw [map_mul]; rfl
      _ = MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b := by
          dsimp only [eSum]
          rw [tensorEquivSum_comp_includeLeft, tensorEquivSum_comp_includeRight]
  let P₁ := TauCeti.GradedAlgebra.quotientPiece 𝒜₁ I₁
  let P₂ := TauCeti.GradedAlgebra.quotientPiece 𝒜₂ I₂
  let M : ℕ × ℕ → Submodule K ((MvPolynomial ι₁ K ⧸ I₁) ⊗[K] (MvPolynomial ι₂ K ⧸ I₂)) :=
    fun p ↦ Submodule.map₂ (TensorProduct.mk K _ _) (P₁ p.1) (P₂ p.2)
  let B : ℕ → Submodule K ((MvPolynomial ι₁ K ⧸ I₁) ⊗[K] (MvPolynomial ι₂ K ⧸ I₂)) :=
    fun k ↦ ⨆ p : ℕ × ℕ, ⨆ _ : p.1 + p.2 = k, M p
  have hP₁ : DirectSum.IsInternal P₁ := TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜₁ I₁ hI₁
  have hP₂ : DirectSum.IsInternal P₂ := TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜₂ I₂ hI₂
  have hM : DirectSum.IsInternal M := DirectSum.IsInternal.tensorProduct P₁ P₂ hP₁ hP₂
  have hB : DirectSum.IsInternal B := hM.iSup_fiber fun p : ℕ × ℕ ↦ p.1 + p.2
  let C : ℕ → Submodule K (MvPolynomial (ι₁ ⊕ ι₂) K ⧸ I) :=
    fun k ↦ (B k).map E.toLinearEquiv.toLinearMap
  let Q := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  have hCQ : ∀ k, C k ≤ Q k := fun k ↦ by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun p hp ↦ ?_
    rw [← Submodule.map_le_iff_le_comap]
    change (Submodule.map₂ (TensorProduct.mk K _ _) (P₁ p.1) (P₂ p.2)).map
        E.toLinearEquiv.toLinearMap ≤ Q k
    rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜₁ I₁).mp hx
    obtain ⟨b, hb, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜₂ I₂).mp hy
    change E (Ideal.Quotient.mk I₁ a ⊗ₜ[K] Ideal.Quotient.mk I₂ b) ∈ Q k
    rw [hE_tmul]
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I ?_
    rw [MvPolynomial.mem_homogeneousSubmodule, ← hp]
    exact ((MvPolynomial.mem_homogeneousSubmodule p.1 a).mp ha).rename_isHomogeneous.mul
      ((MvPolynomial.mem_homogeneousSubmodule p.2 b).mp hb).rename_isHomogeneous
  have hQB_equiv : Q n ≃ₗ[K] B n :=
    (LinearEquiv.ofEq _ _ (isInternal_eq_of_le (hB.map_linearEquiv E.toLinearEquiv)
      (TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜 I hI) hCQ n).symm).trans
      ((B n).equivMapOfInjective E.toLinearEquiv.toLinearMap E.toLinearEquiv.injective).symm
  let _ := hP₁.chooseDecomposition
  let _ := hP₂.chooseDecomposition
  have hinj_incl : ∀ i j : ℕ, Function.Injective (TensorProduct.mapIncl (P₁ i) (P₂ j)) :=
    fun i j ↦ LinearMap.injective_of_comp_eq_id _
      (TensorProduct.map
        (DirectSum.component K ℕ (fun a ↦ P₁ a) i ∘ₗ DirectSum.decomposeLinearEquiv P₁)
        (DirectSum.component K ℕ (fun b ↦ P₂ b) j ∘ₗ DirectSum.decomposeLinearEquiv P₂))
      (by ext; simp)
  let Φ_amb : (⨁ ij : Finset.antidiagonal n, P₁ ij.1.1 ⊗[K] P₂ ij.1.2) →ₗ[K]
      (MvPolynomial ι₁ K ⧸ I₁) ⊗[K] (MvPolynomial ι₂ K ⧸ I₂) :=
    DirectSum.toModule K (Finset.antidiagonal n) _ fun ij ↦
      TensorProduct.mapIncl (P₁ ij.1.1) (P₂ ij.1.2)
  have hΦ_range : LinearMap.range Φ_amb = B n := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_le_iff_comap, Submodule.eq_top_iff']
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of ij v =>
        simp only [Submodule.mem_comap]
        have hmem : Φ_amb (DirectSum.of (fun ab : Finset.antidiagonal n ↦
            P₁ ab.1.1 ⊗[K] P₂ ab.1.2) ij v) ∈ M ij.1 := by
          rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
          dsimp only [M]
          rw [← TensorProduct.range_mapIncl (P₁ ij.1.1) (P₂ ij.1.2)]
          exact LinearMap.mem_range_self _ v
        exact Submodule.mem_iSup_of_mem ij.1
          (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.mp ij.2) hmem)
      | add x y hx hy => exact add_mem hx hy
    · refine iSup₂_le fun p hp ↦ ?_
      dsimp only [M]
      rw [← TensorProduct.range_mapIncl (P₁ p.1) (P₂ p.2)]
      rintro _ ⟨v, rfl⟩
      refine ⟨DirectSum.lof K _ (fun ij : Finset.antidiagonal n ↦ P₁ ij.1.1 ⊗[K] P₂ ij.1.2)
        ⟨p, Finset.mem_antidiagonal.mpr hp⟩ v, ?_⟩
      simp [Φ_amb]
  let Φ : (⨁ ij : Finset.antidiagonal n, P₁ ij.1.1 ⊗[K] P₂ ij.1.2) →ₗ[K] B n :=
    Φ_amb.codRestrict (B n) fun x ↦ hΦ_range ▸ LinearMap.mem_range_self Φ_amb x
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have h0 : Φ_amb (x - y) = 0 := by
        have hxy' := congrArg Subtype.val hxy
        simp only [Φ, LinearMap.codRestrict_apply] at hxy'
        rw [map_sub, sub_eq_zero]
        exact hxy'
      let z := x - y
      have hmem_z : ∀ ij : Finset.antidiagonal n,
          TensorProduct.mapIncl (P₁ ij.1.1) (P₂ ij.1.2) (z ij) ∈ M ij.1 := fun ij ↦ by
        dsimp only [M]
        rw [← TensorProduct.range_mapIncl (P₁ ij.1.1) (P₂ ij.1.2)]
        exact LinearMap.mem_range_self _ (z ij)
      have hz_eq : DirectSum.coeAddMonoidHom M
          (∑ ij ∈ z.support, DirectSum.of (fun p ↦ M p) ij.1
            ⟨TensorProduct.mapIncl (P₁ ij.1.1) (P₂ ij.1.2) (z ij), hmem_z ij⟩) =
          DirectSum.coeAddMonoidHom M 0 := by
        rw [map_zero]
        trans Φ_amb z
        · rw [map_sum]
          conv_rhs => rw [← DirectSum.sum_support_of z, map_sum]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [DirectSum.coeAddMonoidHom_of]
          change TensorProduct.mapIncl (P₁ ij.1.1) (P₂ ij.1.2) (z ij) =
            Φ_amb (DirectSum.of (fun ab : Finset.antidiagonal n ↦ P₁ ab.1.1 ⊗[K] P₂ ab.1.2)
              ij (z ij))
          rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
        · exact h0
      have hsum0 := hM.injective hz_eq
      have hx_sub : x - y = 0 := by
        ext ij
        have hcomp := congrArg (fun d : ⨁ p, M p ↦ d ij.1) hsum0
        rw [DirectSum.zero_apply, DirectSum.sum_apply] at hcomp
        by_cases hij : ij ∈ z.support
        · rw [Finset.sum_eq_single ij (fun ab _ hab ↦ by
              have hne : ab.1 ≠ ij.1 := fun h ↦ hab (Subtype.ext h)
              simp [DirectSum.of_apply, hne])
            (fun h ↦ (h hij).elim), DirectSum.of_eq_same] at hcomp
          exact hinj_incl ij.1.1 ij.1.2
            ((congrArg Subtype.val hcomp).trans (LinearMap.map_zero _).symm)
        · exact DFinsupp.notMem_support_iff.mp hij
      exact sub_eq_zero.mp hx_sub
    · have hy : y.1 ∈ LinearMap.range Φ_amb := by rw [hΦ_range]; exact y.2
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  let E_tot := hQB_equiv.trans (LinearEquiv.ofBijective Φ hΦ_bij).symm
  rw [hilbertFun_def]
  change Module.finrank K (Q n) = _
  rw [E_tot.finrank_eq, Module.finrank_directSum]
  have hsum : (∑ ij : Finset.antidiagonal n,
      Module.finrank K (P₁ ij.1.1 ⊗[K] P₂ ij.1.2)) =
      ∑ ij : Finset.antidiagonal n, hilbertFun K I₁ ij.1.1 * hilbertFun K I₂ ij.1.2 := by
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Module.finrank_tensorProduct, hilbertFun_def, hilbertFun_def]
  rw [hsum, Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal n)
    fun ij ↦ hilbertFun K I₁ ij.1 * hilbertFun K I₂ ij.2]

theorem hilbertSeries_map_inl_sup_map_inr (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K)) :
    hilbertSeries K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) =
      hilbertSeries K I₁ * hilbertSeries K I₂ := by
  ext n
  rw [coeff_hilbertSeries_eq_hilbertFun, PowerSeries.coeff_mul,
    hilbertFun_map_inl_sup_map_inr K hI₁ hI₂ n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Nat.cast_mul, coeff_hilbertSeries_eq_hilbertFun, coeff_hilbertSeries_eq_hilbertFun]

private lemma one_le_hilbertFun_zero_of_ne_top {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) : 1 ≤ hilbertFun K I 0 := by
  rw [hilbertFun_def]
  have h1 : (1 : MvPolynomial ι K ⧸ I) ∈
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (MvPolynomial.isHomogeneous_one ι K)
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hI
  have hne0 : (⟨(1 : MvPolynomial ι K ⧸ I), h1⟩ :
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) I 0) ≠ 0 :=
    fun hz ↦ one_ne_zero (congrArg Subtype.val hz)
  exact Module.finrank_pos_iff.mpr ⟨⟨⟨1, h1⟩, 0, hne0⟩⟩

private lemma krullDimQuotient_and_hilbertNumerator_map_inl_sup_map_inr (K : Type*) [Field K]
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    krullDimQuotient K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) =
        krullDimQuotient K I₁ + krullDimQuotient K I₂ ∧
      hilbertNumerator K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) =
        hilbertNumerator K I₁ * hilbertNumerator K I₂ := by
  have hI : (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
      I₂.map (MvPolynomial.rename Sum.inr).toRingHom).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (ι₁ ⊕ ι₂) K) :=
    (isHomogeneous_map_rename K Sum.inl hI₁).sup (isHomogeneous_map_rename K Sum.inr hI₂)
  have hI_ne : I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
      I₂.map (MvPolynomial.rename Sum.inr).toRingHom ≠ ⊤ := by
    intro htop
    have h0 := hilbertFun_map_inl_sup_map_inr K hI₁ hI₂ 0
    rw [htop, hilbertFun_top, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
    have h1 := one_le_hilbertFun_zero_of_ne_top hI₁_ne
    have h2 := one_le_hilbertFun_zero_of_ne_top hI₂_ne
    nlinarith
  have hm₁ := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI₁ hI₁_ne
  have hm₂ := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hI₂ hI₂_ne
  have hmul : hilbertSeries K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
      I₂.map (MvPolynomial.rename Sum.inr).toRingHom) *
        (1 - PowerSeries.X) ^ (krullDimQuotient K I₁ + krullDimQuotient K I₂) =
      ((hilbertNumerator K I₁ * hilbertNumerator K I₂ : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [hilbertSeries_map_inl_sup_map_inr K hI₁ hI₂, pow_add]
    calc (hilbertSeries K I₁ * hilbertSeries K I₂) *
          ((1 - PowerSeries.X) ^ krullDimQuotient K I₁ *
            (1 - PowerSeries.X) ^ krullDimQuotient K I₂)
        = (hilbertSeries K I₁ * (1 - PowerSeries.X) ^ krullDimQuotient K I₁) *
            (hilbertSeries K I₂ * (1 - PowerSeries.X) ^ krullDimQuotient K I₂) := by ring
      _ = (hilbertNumerator K I₁ : PowerSeries ℤ) * (hilbertNumerator K I₂ : PowerSeries ℤ) := by
          rw [hm₁, hm₂]
      _ = ((hilbertNumerator K I₁ * hilbertNumerator K I₂ : Polynomial ℤ) : PowerSeries ℤ) := by
          simp
  have hQ : (hilbertNumerator K I₁ * hilbertNumerator K I₂).eval 1 ≠ 0 := by
    have hq₁ := one_le_eval_one_hilbertNumerator K hI₁ hI₁_ne
    have hq₂ := one_le_eval_one_hilbertNumerator K hI₂ hI₂_ne
    rw [Polynomial.eval_mul]
    nlinarith
  exact krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hI hI_ne hmul hQ

theorem krullDimQuotient_map_inl_sup_map_inr (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    krullDimQuotient K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) =
      krullDimQuotient K I₁ + krullDimQuotient K I₂ :=
  (krullDimQuotient_and_hilbertNumerator_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne).1

theorem hilbertNumerator_map_inl_sup_map_inr (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    hilbertNumerator K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) =
      hilbertNumerator K I₁ * hilbertNumerator K I₂ :=
  (krullDimQuotient_and_hilbertNumerator_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne).2

theorem hilbertCoeff_zero_map_inl_sup_map_inr (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)} {I₂ : Ideal (MvPolynomial ι₂ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₂ K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    hilbertCoeff K (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom) 0 =
      hilbertCoeff K I₁ 0 * hilbertCoeff K I₂ 0 := by
  simp only [hilbertCoeff_zero_eq_eval_one,
    hilbertNumerator_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne, Polynomial.eval_mul]

/-- The Hilbert series of the polynomial ring `MvPolynomial ι K` over a field `K` is
`1 / (1 - t)^|ι|` (`PowerSeries.invOneSubPow ℤ (Fintype.card ι)`),
valid even when `ι` is empty. -/
theorem hilbertSeries_bot (K : Type*) [Field K] {ι : Type*} [Fintype ι] :
    hilbertSeries K (⊥ : Ideal (MvPolynomial ι K)) =
      (PowerSeries.invOneSubPow ℤ (Fintype.card ι)).val := by
  ext n
  rw [coeff_hilbertSeries_eq_hilbertFun, hilbertFun_def,
    TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
  cases hd : Fintype.card ι with
  | zero =>
    simp only [PowerSeries.invOneSubPow_zero, Units.val_one]
    cases n with
    | zero => simp [Nat.multichoose_zero_right]
    | succ k => simp [Nat.multichoose_zero_succ]
  | succ d =>
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.multichoose_eq, show d + 1 + n - 1 = d + n by omega, Nat.choose_symm_add]

theorem hilbertNumerator_bot (K : Type*) [Field K] {ι : Type*} [Finite ι] :
    hilbertNumerator K (⊥ : Ideal (MvPolynomial ι K)) = 1 := by
  let _ := Fintype.ofFinite ι
  have hmul : hilbertSeries K (⊥ : Ideal (MvPolynomial ι K)) *
      (1 - PowerSeries.X) ^ Fintype.card ι = ((1 : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [hilbertSeries_bot, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow ℤ _).val_inv]
    simp
  exact (krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K (Ideal.IsHomogeneous.bot _)
    bot_ne_top hmul (by simp)).2

theorem hilbertCoeff_bot (K : Type*) [Field K] {ι : Type*} [Finite ι] (j : ℕ) :
    hilbertCoeff K (⊥ : Ideal (MvPolynomial ι K)) j = if j = 0 then 1 else 0 := by
  rw [hilbertCoeff_def, hilbertNumerator_bot, ← Polynomial.C_1, Polynomial.taylor_C,
    Polynomial.coeff_C]

theorem hilbertSeries_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Fintype ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) :
    hilbertSeries K (I₁.map (MvPolynomial.rename (Sum.inl : ι₁ → ι₁ ⊕ ι₂)).toRingHom) =
      hilbertSeries K I₁ * (PowerSeries.invOneSubPow ℤ (Fintype.card ι₂)).val := by
  have hbot := hilbertSeries_map_inl_sup_map_inr K hI₁
    (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule ι₂ K))
  rw [Ideal.map_bot, sup_bot_eq, hilbertSeries_bot] at hbot
  exact hbot

theorem krullDimQuotient_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Fintype ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤) :
    krullDimQuotient K (I₁.map (MvPolynomial.rename (Sum.inl : ι₁ → ι₁ ⊕ ι₂)).toRingHom) =
      krullDimQuotient K I₁ + Fintype.card ι₂ := by
  have h := krullDimQuotient_map_inl_sup_map_inr K hI₁
    (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule ι₂ K)) hI₁_ne bot_ne_top
  rw [Ideal.map_bot, sup_bot_eq, krullDimQuotient_bot] at h
  exact h

theorem hilbertNumerator_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤) :
    hilbertNumerator K (I₁.map (MvPolynomial.rename (Sum.inl : ι₁ → ι₁ ⊕ ι₂)).toRingHom) =
      hilbertNumerator K I₁ := by
  have h := hilbertNumerator_map_inl_sup_map_inr K hI₁
    (Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule ι₂ K)) hI₁_ne bot_ne_top
  rw [Ideal.map_bot, sup_bot_eq, hilbertNumerator_bot, mul_one] at h
  exact h

theorem hilbertCoeff_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤)
    (j : ℕ) :
    hilbertCoeff K (I₁.map (MvPolynomial.rename (Sum.inl : ι₁ → ι₁ ⊕ ι₂)).toRingHom) j =
      hilbertCoeff K I₁ j := by
  rw [hilbertCoeff_def, hilbertCoeff_def, hilbertNumerator_map_inl K hI₁ hI₁_ne]

private lemma irrel_isHomogeneous (K : Type*) [CommRing K] (ι : Type*) :
    (Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule ι K) :=
  Ideal.homogeneous_span _ _ fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨1, MvPolynomial.isHomogeneous_X K j⟩

private lemma irrel_ne_top (K : Type*) [Field K] (ι : Type*) :
    Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K)) ≠ ⊤ := by
  intro htop
  have hle : Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K)) ≤
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ι K →+* K) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp
  have h1 : (1 : MvPolynomial ι K) ∈
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ι K →+* K) :=
    hle (htop ▸ Submodule.mem_top)
  simp at h1

private lemma hilbertSeries_irrel (K : Type*) [Field K] (ι : Type*) [Finite ι] :
    hilbertSeries K (Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))) =
      1 := by
  let irrel : Ideal (MvPolynomial ι K) :=
    Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))
  ext n
  rw [coeff_hilbertSeries_eq_hilbertFun]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hle : hilbertFun K irrel 0 ≤ 1 := by
      rw [hilbertFun_def]
      let e : MvPolynomial.homogeneousSubmodule ι K 0 →ₗ[K]
          TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) irrel 0 :=
        { toFun := fun p ↦ ⟨Ideal.Quotient.mk irrel p.1,
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ irrel p.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add (Ideal.Quotient.mk irrel) _ _)
          map_smul' := fun r p ↦ Subtype.ext (map_smul (Ideal.Quotient.mkₐ K irrel) r p.1) }
      have he_surj : Function.Surjective e := fun ⟨_, hy⟩ ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ irrel).mp hy
        exact ⟨⟨p, hp⟩, rfl⟩
      have hfin := LinearMap.finrank_le_finrank_of_surjective he_surj
      have hcard : Module.finrank K (MvPolynomial.homogeneousSubmodule ι K 0) = 1 := by
        let _ := Fintype.ofFinite ι
        rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_zero_right]
      omega
    have hge : 1 ≤ hilbertFun K irrel 0 := one_le_hilbertFun_zero_of_ne_top (irrel_ne_top K ι)
    exact_mod_cast le_antisymm hle hge
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
      Nat.cast_eq_zero, hilbertFun_def]
    have hbot : TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule ι K) irrel
        (k + 1) = ⊥ := by
      rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
      intro p hp
      rw [MvPolynomial.mem_homogeneousSubmodule] at hp
      rw [p.as_sum]
      refine Ideal.sum_mem irrel fun mon hmon ↦ ?_
      have hdeg := hp (MvPolynomial.mem_support_iff.mp hmon)
      have hm0 : mon ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
      have hj1 : 1 ≤ mon j := Nat.pos_of_ne_zero hj
      have hm_eq : mon = Finsupp.single j 1 + (mon - Finsupp.single j 1) := by
        ext t
        by_cases htj : t = j
        · subst htj; simp; omega
        · simp [htj]
      have hprod : (mon.prod fun a b ↦ (MvPolynomial.X a : MvPolynomial ι K) ^ b) =
          MvPolynomial.X j *
            ((mon - Finsupp.single j 1).prod fun a b ↦ MvPolynomial.X a ^ b) := by
        conv_lhs => rw [hm_eq]
        rw [Finsupp.prod_add_index' (by simp) (by intros; ring),
          Finsupp.prod_single_index (by simp), pow_one]
      rw [MvPolynomial.monomial_eq, hprod, mul_left_comm]
      exact irrel.mul_mem_right _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [hbot, finrank_bot]

private lemma krullDimQuotient_and_hilbertNumerator_irrel (K : Type*) [Field K] (ι : Type*)
    [Finite ι] :
    krullDimQuotient K
        (Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))) = 0 ∧
      hilbertNumerator K
        (Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))) = 1 := by
  let irrel := Ideal.span (Set.range fun j : ι ↦ (MvPolynomial.X j : MvPolynomial ι K))
  have hmul : hilbertSeries K irrel * (1 - PowerSeries.X) ^ 0 =
      ((1 : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [hilbertSeries_irrel, pow_zero, mul_one, Polynomial.coe_one]
  exact krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K (irrel_isHomogeneous K ι)
    (irrel_ne_top K ι) hmul (by simp)

theorem hilbertSeries_irrel_sup_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) :
    hilbertSeries K
        ((Ideal.span (Set.range fun j : ι₂ ↦ (MvPolynomial.X j : MvPolynomial ι₂ K))).map
            (MvPolynomial.rename Sum.inr).toRingHom ⊔
          I₁.map (MvPolynomial.rename Sum.inl).toRingHom) =
      hilbertSeries K I₁ := by
  rw [sup_comm, hilbertSeries_map_inl_sup_map_inr K hI₁ (irrel_isHomogeneous K ι₂),
    hilbertSeries_irrel, mul_one]

theorem krullDimQuotient_irrel_sup_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤) :
    krullDimQuotient K
        ((Ideal.span (Set.range fun j : ι₂ ↦ (MvPolynomial.X j : MvPolynomial ι₂ K))).map
            (MvPolynomial.rename Sum.inr).toRingHom ⊔
          I₁.map (MvPolynomial.rename Sum.inl).toRingHom) =
      krullDimQuotient K I₁ := by
  rw [sup_comm, krullDimQuotient_map_inl_sup_map_inr K hI₁ (irrel_isHomogeneous K ι₂)
    hI₁_ne (irrel_ne_top K ι₂), (krullDimQuotient_and_hilbertNumerator_irrel K ι₂).1, add_zero]

theorem hilbertNumerator_irrel_sup_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤) :
    hilbertNumerator K
        ((Ideal.span (Set.range fun j : ι₂ ↦ (MvPolynomial.X j : MvPolynomial ι₂ K))).map
            (MvPolynomial.rename Sum.inr).toRingHom ⊔
          I₁.map (MvPolynomial.rename Sum.inl).toRingHom) =
      hilbertNumerator K I₁ := by
  rw [sup_comm, hilbertNumerator_map_inl_sup_map_inr K hI₁ (irrel_isHomogeneous K ι₂)
    hI₁_ne (irrel_ne_top K ι₂), (krullDimQuotient_and_hilbertNumerator_irrel K ι₂).2, mul_one]

theorem hilbertCoeff_irrel_sup_map_inl (K : Type*) [Field K] {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {I₁ : Ideal (MvPolynomial ι₁ K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι₁ K)) (hI₁_ne : I₁ ≠ ⊤)
    (j : ℕ) :
    hilbertCoeff K
        ((Ideal.span (Set.range fun j : ι₂ ↦ (MvPolynomial.X j : MvPolynomial ι₂ K))).map
            (MvPolynomial.rename Sum.inr).toRingHom ⊔
          I₁.map (MvPolynomial.rename Sum.inl).toRingHom) j =
      hilbertCoeff K I₁ j := by
  rw [hilbertCoeff_def, hilbertCoeff_def, hilbertNumerator_irrel_sup_map_inl K hI₁ hI₁_ne]

private noncomputable def partitionProdEquiv (m : ℕ) {V : Type*} (P : V → Prop) :
    (Fin m × {u : V // ¬ P u}) ⊕ (Fin m × {u : V // P u}) ≃ Fin m × V :=
  let := Classical.decPred P
  { toFun := Sum.elim (Prod.map id Subtype.val) (Prod.map id Subtype.val)
    invFun := fun p ↦ if hp : P p.2 then Sum.inr (p.1, ⟨p.2, hp⟩) else Sum.inl (p.1, ⟨p.2, hp⟩)
    left_inv := fun x ↦ by rcases x with ⟨i, u⟩ | ⟨i, u⟩ <;> simp [u.2]
    right_inv := fun ⟨i, u⟩ ↦ by by_cases hp : P u <;> simp [hp] }

private lemma map_renameEquiv_partitionProd (K : Type*) [CommRing K] (m : ℕ) {V : Type*}
    (P : V → Prop) (I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)) :
    ((Ideal.span (Set.range fun j : Fin m × {u : V // P u} ↦
          (MvPolynomial.X j : MvPolynomial (Fin m × {u : V // P u}) K))).map
        (MvPolynomial.rename Sum.inr).toRingHom ⊔
      I.map (MvPolynomial.rename Sum.inl).toRingHom).map
        (MvPolynomial.renameEquiv K (partitionProdEquiv m P)).toRingHom =
      varIdeal K m {u : V | P u} ⊔
        I.map (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom := by
  let e := partitionProdEquiv m P
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]
  congr 1
  · rw [Ideal.map_span, varIdeal_def]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨i, u⟩, rfl⟩, rfl⟩
      refine ⟨i, u.1, u.2, ?_⟩
      rw [RingHom.comp_apply]
      change MvPolynomial.rename e (MvPolynomial.rename Sum.inr (MvPolynomial.X (i, u))) = _
      simp [e, partitionProdEquiv]
    · rintro ⟨i, v, hv, rfl⟩
      refine ⟨MvPolynomial.X (i, (⟨v, hv⟩ : {u : V // P u})), ⟨(i, ⟨v, hv⟩), rfl⟩, ?_⟩
      rw [RingHom.comp_apply]
      change MvPolynomial.rename e (MvPolynomial.rename Sum.inr (MvPolynomial.X _)) = _
      simp [e, partitionProdEquiv]
  · congr 1
    exact MvPolynomial.ringHom_ext (fun r ↦ by simp)
      (fun ⟨i, u⟩ ↦ by simp [partitionProdEquiv])

theorem hilbertSeries_varIdeal_sup_map (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (P : V → Prop) {I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × {u : V // ¬ P u}) K)) :
    hilbertSeries K (varIdeal K m {u : V | P u} ⊔
        I.map (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom) =
      hilbertSeries K I := by
  rw [← map_renameEquiv_partitionProd K m P I, hilbertSeries_map_renameEquiv,
    hilbertSeries_irrel_sup_map_inl K hI]

theorem krullDimQuotient_varIdeal_sup_map (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (P : V → Prop) {I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × {u : V // ¬ P u}) K))
    (hI_ne : I ≠ ⊤) :
    krullDimQuotient K (varIdeal K m {u : V | P u} ⊔
        I.map (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom) =
      krullDimQuotient K I := by
  rw [← map_renameEquiv_partitionProd K m P I, krullDimQuotient_map_renameEquiv,
    krullDimQuotient_irrel_sup_map_inl K hI hI_ne]

theorem hilbertNumerator_varIdeal_sup_map (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (P : V → Prop) {I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × {u : V // ¬ P u}) K))
    (hI_ne : I ≠ ⊤) :
    hilbertNumerator K (varIdeal K m {u : V | P u} ⊔
        I.map (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom) =
      hilbertNumerator K I := by
  rw [← map_renameEquiv_partitionProd K m P I, hilbertNumerator_map_renameEquiv,
    hilbertNumerator_irrel_sup_map_inl K hI hI_ne]

theorem hilbertCoeff_varIdeal_sup_map (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (P : V → Prop) {I : Ideal (MvPolynomial (Fin m × {u : V // ¬ P u}) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × {u : V // ¬ P u}) K))
    (hI_ne : I ≠ ⊤) (j : ℕ) :
    hilbertCoeff K (varIdeal K m {u : V | P u} ⊔
        I.map (MvPolynomial.rename (Prod.map id Subtype.val)).toRingHom) j =
      hilbertCoeff K I j := by
  rw [hilbertCoeff_def, hilbertCoeff_def, hilbertNumerator_varIdeal_sup_map K m P hI hI_ne]

theorem hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal (K : Type*) [Field K]
    (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    hilbertSeries K (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) =
      hilbertSeries K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  rw [liftDeleteVertexIdeal_def]
  simpa only [Set.ofPred_eq_eq_singleton] using
    hilbertSeries_varIdeal_sup_map K m (· = v) (isHomogeneous_genBinomEdgeIdeal K m _)

theorem krullDimQuotient_varIdeal_singleton_sup_liftDeleteVertexIdeal (K : Type*) [Field K]
    (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    krullDimQuotient K (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) =
      krullDimQuotient K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  rw [liftDeleteVertexIdeal_def]
  have hne : genBinomEdgeIdeal K m (deleteVertex G v) ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp
    (instNontrivialQuotientGenBinomEdgeIdeal K m (deleteVertex G v))
  simpa only [Set.ofPred_eq_eq_singleton] using
    krullDimQuotient_varIdeal_sup_map K m (· = v) (isHomogeneous_genBinomEdgeIdeal K m _) hne

theorem hilbertNumerator_varIdeal_singleton_sup_liftDeleteVertexIdeal (K : Type*) [Field K]
    (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    hilbertNumerator K (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) =
      hilbertNumerator K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  rw [liftDeleteVertexIdeal_def]
  have hne : genBinomEdgeIdeal K m (deleteVertex G v) ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp
    (instNontrivialQuotientGenBinomEdgeIdeal K m (deleteVertex G v))
  simpa only [Set.ofPred_eq_eq_singleton] using
    hilbertNumerator_varIdeal_sup_map K m (· = v) (isHomogeneous_genBinomEdgeIdeal K m _) hne

theorem hilbertCoeff_varIdeal_singleton_sup_liftDeleteVertexIdeal (K : Type*) [Field K]
    (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) (j : ℕ) :
    hilbertCoeff K (varIdeal K m {v} ⊔ liftDeleteVertexIdeal K m G v) j =
      hilbertCoeff K (genBinomEdgeIdeal K m (deleteVertex G v)) j := by
  rw [hilbertCoeff_def, hilbertCoeff_def,
    hilbertNumerator_varIdeal_singleton_sup_liftDeleteVertexIdeal]

theorem hilbertSeries_map_prodInl_sup_map_prodInr (K : Type*) [Field K] (m : ℕ)
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial (Fin m × V₁) K)} {I₂ : Ideal (MvPolynomial (Fin m × V₂) K)}
    (hI₁ : I₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × V₁) K))
    (hI₂ : I₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m × V₂) K)) :
    hilbertSeries K
        (I₁.map (MvPolynomial.rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
          I₂.map (MvPolynomial.rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom) =
      hilbertSeries K I₁ * hilbertSeries K I₂ := by
  let e : (Fin m × V₁) ⊕ (Fin m × V₂) ≃ Fin m × (V₁ ⊕ V₂) :=
    (Equiv.prodSumDistrib (Fin m) V₁ V₂).symm
  have hmap :
      (I₁.map (MvPolynomial.rename Sum.inl).toRingHom ⊔
        I₂.map (MvPolynomial.rename Sum.inr).toRingHom).map
          (MvPolynomial.renameEquiv K e).toRingHom =
      I₁.map (MvPolynomial.rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        I₂.map (MvPolynomial.rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom := by
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]
    congr 1 <;> congr 1
    · exact MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun ⟨i, v⟩ ↦ by simp [e])
    · exact MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun ⟨i, w⟩ ↦ by simp [e])
  rw [← hmap, hilbertSeries_map_renameEquiv, hilbertSeries_map_inl_sup_map_inr K hI₁ hI₂]

end TensorAndElimination

/-! ### Dimension-gap and height-gap invariance (`[KKP, Lemma 3.1]`) -/

section KKPBoundedGap

/-- If `A` and `B` are homogeneous ideals (`A ≠ ⊤`) with `dim(S / B) + t < dim(S / A)`, then
`dim(S / (A ⊓ B)) = dim(S / A)` and `e_j(S / (A ⊓ B)) = e_j(S / A)` for all `j ≤ t`. -/
theorem hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {A B : Ideal (MvPolynomial ι K)}
    (hA : A.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB : B.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hA_ne : A ≠ ⊤) {t : ℕ} (hgap : krullDimQuotient K B + t < krullDimQuotient K A) :
    krullDimQuotient K (A ⊓ B) = krullDimQuotient K A ∧
      ∀ j ≤ t, hilbertCoeff K (A ⊓ B) j = hilbertCoeff K A j := by
  by_cases hB_top : B = ⊤
  · subst hB_top; rw [inf_top_eq]; exact ⟨rfl, fun _ _ ↦ rfl⟩
  let d := krullDimQuotient K A
  let dB := krullDimQuotient K B
  have hAB_hom : (A ⊓ B).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := hA.inf hB
  have hAB_ne : A ⊓ B ≠ ⊤ := fun htop ↦ hA_ne (top_unique (htop ▸ inf_le_left))
  have hser := hilbertSeries_inf_eq K hA hB
  have hmulA := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hA hA_ne
  have hmulB := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hB hB_top
  have hQ₁ : (hilbertNumerator K A).eval 1 ≠ 0 := by
    have := one_le_eval_one_hilbertNumerator K hA hA_ne; omega
  have hkB : t + 1 ≤ d - dB := by omega
  have hB_term : hilbertSeries K B * (1 - PowerSeries.X) ^ d =
      (((1 - Polynomial.X) ^ (t + 1) *
        (hilbertNumerator K B * (1 - Polynomial.X) ^ (d - dB - (t + 1))) : Polynomial ℤ) :
          PowerSeries ℤ) := by
    have hexp : d = dB + ((t + 1) + (d - dB - (t + 1))) := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, ← mul_assoc, hmulB]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
    ring
  have hS_term : ∃ R_S : Polynomial ℤ, hilbertSeries K (A ⊔ B) * (1 - PowerSeries.X) ^ d =
      (((1 - Polynomial.X) ^ (t + 1) * R_S : Polynomial ℤ) : PowerSeries ℤ) := by
    by_cases hS_top : A ⊔ B = ⊤
    · refine ⟨0, ?_⟩
      rw [hS_top, hilbertSeries_top, zero_mul, mul_zero, Polynomial.coe_zero]
    · have hS_hom : (A ⊔ B).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := hA.sup hB
      have hS_dim : krullDimQuotient K (A ⊔ B) ≤ dB := krullDimQuotient_mono K le_sup_right
      have hmulS := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hS_hom hS_top
      let dS := krullDimQuotient K (A ⊔ B)
      refine ⟨hilbertNumerator K (A ⊔ B) * (1 - Polynomial.X) ^ (d - dS - (t + 1)), ?_⟩
      have hexp : d = dS + ((t + 1) + (d - dS - (t + 1))) := by omega
      conv_lhs => rw [hexp, pow_add, pow_add, ← mul_assoc, hmulS]
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X]
      ring
  obtain ⟨R_S, hR_S⟩ := hS_term
  let R : Polynomial ℤ :=
    hilbertNumerator K B * (1 - Polynomial.X) ^ (d - dB - (t + 1)) - R_S
  have hmul : hilbertSeries K (A ⊓ B) * (1 - PowerSeries.X) ^ d =
      ((hilbertNumerator K A + (1 - Polynomial.X) ^ (t + 1) * R : Polynomial ℤ) :
        PowerSeries ℤ) := by
    rw [hser, sub_mul, add_mul, hmulA, hB_term, hR_S]
    simp only [R, mul_sub, Polynomial.coe_add, Polynomial.coe_sub]
    ring
  have hex := hilbertCoeff_eq_of_mul_one_sub_pow_eq_add_pow_mul K hAB_hom hAB_ne
    (Nat.succ_pos t) hmul hQ₁
  refine ⟨hex.1, fun j hj ↦ ?_⟩
  rw [hex.2.2 j (Nat.lt_succ_of_le hj), hilbertCoeff_def]

/-- Symmetric right-hand version of `hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt`. -/
theorem hilbertCoeff_inf_eq_right_of_krullDimQuotient_lt (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {A B : Ideal (MvPolynomial ι K)}
    (hA : A.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB : B.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB_ne : B ≠ ⊤) {t : ℕ} (hgap : krullDimQuotient K A + t < krullDimQuotient K B) :
    krullDimQuotient K (A ⊓ B) = krullDimQuotient K B ∧
      ∀ j ≤ t, hilbertCoeff K (A ⊓ B) j = hilbertCoeff K B j := by
  rw [inf_comm]
  exact hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt K hB hA hB_ne hgap

/-- Height-gap version of `hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt`:
if `ht(A) + t < ht(B)`, then `dim(S / (A ⊓ B)) = dim(S / A)` and
`e_j(S / (A ⊓ B)) = e_j(S / A)` for all `j ≤ t`. -/
theorem hilbertCoeff_inf_eq_left_of_height_lt (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {A B : Ideal (MvPolynomial ι K)}
    (hA : A.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB : B.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hA_ne : A ≠ ⊤) {t : ℕ} (hgap : A.height + t < B.height) :
    krullDimQuotient K (A ⊓ B) = krullDimQuotient K A ∧
      ∀ j ≤ t, hilbertCoeff K (A ⊓ B) j = hilbertCoeff K A j := by
  by_cases hB_top : B = ⊤
  · subst hB_top; rw [inf_top_eq]; exact ⟨rfl, fun _ _ ↦ rfl⟩
  have hdim_gap := (height_lt_iff_krullDimQuotient_lt K hA_ne hB_top t).mp hgap
  exact hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt K hA hB hA_ne hdim_gap

/-- Symmetric right-hand height-gap version:
if `ht(B) + t < ht(A)`, then `dim(S / (A ⊓ B)) = dim(S / B)` and
`e_j(S / (A ⊓ B)) = e_j(S / B)` for all `j ≤ t`. -/
theorem hilbertCoeff_inf_eq_right_of_height_lt (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {A B : Ideal (MvPolynomial ι K)}
    (hA : A.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB : B.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hB_ne : B ≠ ⊤) {t : ℕ} (hgap : B.height + t < A.height) :
    krullDimQuotient K (A ⊓ B) = krullDimQuotient K B ∧
      ∀ j ≤ t, hilbertCoeff K (A ⊓ B) j = hilbertCoeff K B j := by
  rw [inf_comm]
  exact hilbertCoeff_inf_eq_left_of_height_lt K hB hA hB_ne hgap

end KKPBoundedGap

/-! ### Multiplicity of irredundant primary decompositions (Lemma 2.1) -/

section PrimaryDecompositionMultiplicity

private lemma exists_le_of_finset_inf_le_isPrime {R α : Type*} [CommRing R] {s : Finset α}
    {f : α → Ideal R} {Q : Ideal R} (hQ : Q.IsPrime) (hle : s.inf f ≤ Q) :
    ∃ a ∈ s, f a ≤ Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hle
    exact (hQ.ne_top (top_unique hle)).elim
  | insert a s _ ih =>
    rw [Finset.inf_insert] at hle
    have hmul : f a * s.inf f ≤ Q := Ideal.mul_le_inf.trans hle
    rcases hQ.mul_le.mp hmul with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨b, hb, hfb⟩ := ih hs
      exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

private lemma iInf_fin_succ_eq_inf {R : Type*} [CommRing R] {r : ℕ}
    (P : Fin (r + 1) → Ideal R) :
    (⨅ i : Fin (r + 1), P i) = (⨅ i : Fin r, P i.castSucc) ⊓ P (Fin.last r) := by
  refine le_antisymm (le_inf (le_iInf fun i ↦ iInf_le P i.castSucc) (iInf_le P (Fin.last r)))
    (le_iInf fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => exact inf_le_right
  | cast j => exact inf_le_left.trans (iInf_le (fun k : Fin r ↦ P k.castSucc) j)

private lemma hilbertCoeff_zero_iInf_topDim (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {d : ℕ} :
    ∀ {r : ℕ} (P : Fin (r + 1) → Ideal (MvPolynomial ι K)),
      (∀ i, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) →
      (∀ i, (P i).IsPrimary) →
      Function.Injective (fun i ↦ (P i).radical) →
      (∀ i, krullDimQuotient K (P i) = d) →
      hilbertCoeff K (⨅ i : Fin (r + 1), P i) 0 = ∑ i : Fin (r + 1), hilbertCoeff K (P i) 0
  | 0, P, _, _, _, _ => by
    have hinf : (⨅ i : Fin 1, P i) = P 0 := by rw [← Finset.inf_univ_eq_iInf]; simp
    rw [hinf, Fin.sum_univ_one]
  | r + 1, P, hP_hom, hP_prim, hP_rad, hP_dim => by
    let P_init : Fin (r + 1) → Ideal (MvPolynomial ι K) := fun i ↦ P i.castSucc
    let L : Ideal (MvPolynomial ι K) := ⨅ i : Fin (r + 1), P_init i
    let P_last : Ideal (MvPolynomial ι K) := P (Fin.last (r + 1))
    have hdecomp : (⨅ i : Fin (r + 2), P i) = L ⊓ P_last := iInf_fin_succ_eq_inf P
    have hL_hom : L.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
      Ideal.IsHomogeneous.iInf fun i ↦ hP_hom i.castSucc
    have hlast_hom : P_last.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
      hP_hom (Fin.last (r + 1))
    have hL_ne : L ≠ ⊤ := fun htop ↦
      (hP_prim (0 : Fin (r + 2))).ne_top (top_unique (htop ▸ iInf_le P_init 0))
    have hlast_ne : P_last ≠ ⊤ := (hP_prim (Fin.last (r + 1))).ne_top
    have hL_dim : krullDimQuotient K L = d := by
      dsimp only [L]
      rw [← Finset.inf_univ_eq_iInf, krullDimQuotient_finsetInf]
      refine le_antisymm (Finset.sup_le fun i _ ↦ (hP_dim i.castSucc).le) ?_
      simpa [P_init, hP_dim 0] using
        Finset.le_sup (f := fun i : Fin (r + 1) ↦ krullDimQuotient K (P_init i))
          (Finset.mem_univ (0 : Fin (r + 1)))
    have hlast_dim : krullDimQuotient K P_last = d := hP_dim (Fin.last (r + 1))
    have hLP_hom : (L ⊓ P_last).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
      hL_hom.inf hlast_hom
    have hLP_ne : L ⊓ P_last ≠ ⊤ := fun htop ↦ hlast_ne (top_unique (htop ▸ inf_le_right))
    have hQ_L := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hL_hom hL_ne
    have hQ_last := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hlast_hom hlast_ne
    rw [hL_dim] at hQ_L
    rw [hlast_dim] at hQ_last
    have hQ_pos : (hilbertNumerator K L + hilbertNumerator K P_last).eval 1 ≠ 0 := by
      have h1 := one_le_eval_one_hilbertNumerator K hL_hom hL_ne
      have h2 := one_le_eval_one_hilbertNumerator K hlast_hom hlast_ne
      rw [Polynomial.eval_add]; omega
    have hcoef_step : hilbertCoeff K (L ⊓ P_last) 0 =
        hilbertCoeff K L 0 + hilbertCoeff K P_last 0 := by
      by_cases hsup_top : L ⊔ P_last = ⊤
      · rw [hilbertCoeff_zero_eq_eval_one, hilbertCoeff_zero_eq_eval_one,
          hilbertCoeff_zero_eq_eval_one, ← Polynomial.eval_add]
        have hser : hilbertSeries K (L ⊓ P_last) * (1 - PowerSeries.X) ^ d =
            ((hilbertNumerator K L + hilbertNumerator K P_last : Polynomial ℤ) :
              PowerSeries ℤ) := by
          rw [hilbertSeries_inf_eq K hL_hom hlast_hom, hsup_top, hilbertSeries_top, sub_zero,
            add_mul, hQ_L, hQ_last]
          simp
        rw [(krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K hLP_hom hLP_ne hser hQ_pos).2]
      · have hsup_gt : P_last.height < (L ⊔ P_last).height := by
          refine lt_of_le_of_ne (Ideal.height_mono le_sup_right) fun heq ↦ ?_
          obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hsup_top)
          obtain ⟨Q, hQ_prime, hSQ, hQh⟩ := Ideal.exists_isPrime_height_eq hh.symm
          have hQ_ht_eq : Q.height = (L ⊔ P_last).height := by rw [hQh, hh]
          have hrad_last_le : P_last.radical ≤ Q :=
            hQ_prime.isRadical.radical_le_iff.mpr (le_sup_right.trans hSQ)
          have hrad_last_prime : P_last.radical.IsPrime :=
            Ideal.isPrime_radical (hP_prim (Fin.last (r + 1)))
          have hQ_le_rad_last : Q.height ≤ P_last.radical.height := by
            rw [height_radical, hQ_ht_eq, heq]
          have hQ_eq_last : P_last.radical = Q :=
            Ideal.eq_of_le_of_height_le P_last.radical hrad_last_le hQ_le_rad_last
          have hL_le_Q : (Finset.univ : Finset (Fin (r + 1))).inf P_init ≤ Q := by
            rw [Finset.inf_univ_eq_iInf]; exact le_sup_left.trans hSQ
          obtain ⟨i, -, hiQ⟩ := exists_le_of_finset_inf_le_isPrime hQ_prime hL_le_Q
          have hi_rad_le : (P_init i).radical ≤ Q := hQ_prime.isRadical.radical_le_iff.mpr hiQ
          have hi_rad_prime : (P_init i).radical.IsPrime :=
            Ideal.isPrime_radical (hP_prim i.castSucc)
          have hi_ne : P_init i ≠ ⊤ := (hP_prim i.castSucc).ne_top
          have hi_ht_eq : (P_init i).height = P_last.height := by
            rw [height_eq_natCast_sub_krullDimQuotient K hi_ne,
              height_eq_natCast_sub_krullDimQuotient K hlast_ne, hP_dim i.castSucc, hlast_dim]
          have hQ_le_rad_i : Q.height ≤ (P_init i).radical.height := by
            rw [height_radical, hi_ht_eq, hQ_ht_eq, heq]
          have hQ_eq_i : (P_init i).radical = Q :=
            Ideal.eq_of_le_of_height_le (P_init i).radical hi_rad_le hQ_le_rad_i
          exact (Fin.castSucc_lt_last i).ne (hP_rad (hQ_eq_i.trans hQ_eq_last.symm))
        have hsup_dim_lt : krullDimQuotient K (L ⊔ P_last) < d := by
          simpa [hlast_dim] using
            (height_lt_iff_krullDimQuotient_lt K hlast_ne hsup_top 0).mp (by simpa using hsup_gt)
        have hsup_hom : (L ⊔ P_last).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
          hL_hom.sup hlast_hom
        have hQ_sup := hilbertSeries_mul_one_sub_pow_hilbertNumerator K hsup_hom hsup_top
        let dS := krullDimQuotient K (L ⊔ P_last)
        have hsup_term : hilbertSeries K (L ⊔ P_last) * (1 - PowerSeries.X) ^ d =
            (((1 - Polynomial.X) ^ (d - dS) * hilbertNumerator K (L ⊔ P_last) : Polynomial ℤ) :
              PowerSeries ℤ) := by
          have hexp : d = dS + (d - dS) := by omega
          conv_lhs => rw [hexp, pow_add, ← mul_assoc, hQ_sup]
          simp [mul_comm]
        have hser : hilbertSeries K (L ⊓ P_last) * (1 - PowerSeries.X) ^ d =
            (((hilbertNumerator K L + hilbertNumerator K P_last) +
              (1 - Polynomial.X) ^ (d - dS) * (-hilbertNumerator K (L ⊔ P_last)) : Polynomial ℤ) :
                PowerSeries ℤ) := by
          rw [hilbertSeries_inf_eq K hL_hom hlast_hom, sub_mul, add_mul, hQ_L, hQ_last, hsup_term]
          simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_neg]
          ring
        have hres := hilbertCoeff_zero_eq_of_mul_one_sub_pow_eq_add_pow_mul K hLP_hom hLP_ne
          (by omega : 1 ≤ d - dS) hser hQ_pos
        simpa only [Polynomial.eval_add, hilbertCoeff_zero_eq_eval_one] using hres
    have ih := hilbertCoeff_zero_iInf_topDim K P_init (fun i ↦ hP_hom i.castSucc)
      (fun i ↦ hP_prim i.castSucc) (fun i j hij ↦ Fin.castSucc_injective _ (hP_rad hij))
      (fun i ↦ hP_dim i.castSucc)
    rw [hdecomp, hcoef_step, ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]

/-- **Lemma 2.1**: For a proper homogeneous ideal `I` with irredundant primary decomposition
`I = (⨅ i : Fin r, P i) ⊓ (⨅ j : Fin s, Q j)` where `1 ≤ r`, all `P i` have dimension
`dim(S / I)` and pairwise distinct radicals, and all `Q j` have strictly smaller dimension
`dim(S / Q j) < dim(S / I)`, the multiplicity satisfies
`e_0(S / I) = ∑ i : Fin r, e_0(S / P i)`. -/
theorem hilbertCoeff_zero_of_primary_decomposition (K : Type*) [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} {r s : ℕ} (hr : 1 ≤ r)
    (P : Fin r → Ideal (MvPolynomial ι K)) (Q : Fin s → Ideal (MvPolynomial ι K))
    (hdecomp : I = (⨅ i : Fin r, P i) ⊓ (⨅ j : Fin s, Q j))
    (hP_hom : ∀ i, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hQ_hom : ∀ j, (Q j).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K))
    (hP_prim : ∀ i, (P i).IsPrimary) (hQ_prim : ∀ j, (Q j).IsPrimary)
    (hP_rad : Function.Injective (fun i ↦ (P i).radical))
    (hP_dim : ∀ i, krullDimQuotient K (P i) = krullDimQuotient K I)
    (hQ_dim : ∀ j, krullDimQuotient K (Q j) < krullDimQuotient K I) :
    hilbertCoeff K I 0 = ∑ i : Fin r, hilbertCoeff K (P i) 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let A : Ideal (MvPolynomial ι K) := ⨅ i : Fin (r' + 1), P i
  let B : Ideal (MvPolynomial ι K) := ⨅ j : Fin s, Q j
  have hA_hom : A.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
    Ideal.IsHomogeneous.iInf hP_hom
  have hB_hom : B.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) :=
    Ideal.IsHomogeneous.iInf hQ_hom
  have hA_ne : A ≠ ⊤ := fun htop ↦ (hP_prim (0 : Fin (r' + 1))).ne_top
    (top_unique (htop ▸ iInf_le P (0 : Fin (r' + 1))))
  have hA_coef : hilbertCoeff K I 0 = hilbertCoeff K A 0 := by
    by_cases hs : s = 0
    · subst hs
      have hB_top : B = ⊤ := iInf_of_empty Q
      rw [hdecomp, show (⨅ j : Fin 0, Q j) = B from rfl, hB_top, inf_top_eq]
    · have hB_dim : krullDimQuotient K B < krullDimQuotient K A := by
        have hA_dim : krullDimQuotient K A = krullDimQuotient K I := by
          dsimp only [A]
          rw [← Finset.inf_univ_eq_iInf, krullDimQuotient_finsetInf]
          refine le_antisymm (Finset.sup_le fun i _ ↦ (hP_dim i).le) ?_
          simpa [hP_dim 0] using
            Finset.le_sup (f := fun i : Fin (r' + 1) ↦ krullDimQuotient K (P i))
              (Finset.mem_univ (0 : Fin (r' + 1)))
        dsimp only [B]
        rw [hA_dim, ← Finset.inf_univ_eq_iInf, krullDimQuotient_finsetInf]
        have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hs⟩, Finset.mem_univ _⟩
        exact (Finset.sup_lt_iff (by
          obtain ⟨j₀, _⟩ := hs_ne
          exact Nat.zero_lt_of_lt (hQ_dim j₀))).mpr fun j _ ↦ hQ_dim j
      rw [hdecomp]
      exact (hilbertCoeff_inf_eq_left_of_krullDimQuotient_lt K hA_hom hB_hom hA_ne
        (by simpa using hB_dim)).2 0 le_rfl
  rw [hA_coef]
  exact hilbertCoeff_zero_iInf_topDim K P hP_hom hP_prim hP_rad hP_dim

private lemma iInf_equivFin_eq_inf {R : Type*} [CommRing R] (s : Finset (Ideal R)) :
    (⨅ i : Fin s.card, (s.equivFin.symm i).1) = s.inf id := by
  refine le_antisymm (Finset.le_inf fun J hJ ↦ ?_) (le_iInf fun i ↦ ?_)
  · exact iInf_le (fun i : Fin s.card ↦ (s.equivFin.symm i).1) (s.equivFin ⟨J, hJ⟩) |>.trans_eq
      (by simp)
  · exact Finset.inf_le (f := id) (s.equivFin.symm i).2

/-- `Finset` `Ideal.IsMinimalPrimaryDecomposition` specialization of Lemma 2.1:
for any minimal primary decomposition `t` of a proper ideal `I` into homogeneous primary ideals,
`e_0(S / I)` equals the sum of `e_0(S / Q)` over the top-dimensional components `Q ∈ t`. -/
theorem hilbertCoeff_zero_of_isMinimalPrimaryDecomposition (K : Type*) [Field K] {ι : Type*}
    [Finite ι] {I : Ideal (MvPolynomial ι K)} (hI_ne : I ≠ ⊤)
    {t : Finset (Ideal (MvPolynomial ι K))} (ht : I.IsMinimalPrimaryDecomposition t)
    (ht_hom : ∀ Q ∈ t, Q.IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K)) :
    hilbertCoeff K I 0 =
      ∑ Q ∈ t.filter (fun Q ↦ krullDimQuotient K Q = krullDimQuotient K I),
        hilbertCoeff K Q 0 := by
  classical
  obtain ⟨ht_inf, ht_prim, ht_rad, _⟩ := Ideal.isMinimalPrimaryDecomposition_iff_ideal.mp ht
  let t_top := t.filter (fun Q ↦ krullDimQuotient K Q = krullDimQuotient K I)
  let t_bot := t.filter (fun Q ↦ krullDimQuotient K Q ≠ krullDimQuotient K I)
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.inf_empty] at ht_inf
    exact hI_ne ht_inf.symm
  have hI_sup : krullDimQuotient K I = t.sup (fun Q ↦ krullDimQuotient K Q) := by
    rw [← ht_inf, krullDimQuotient_finsetInf]
    rfl
  have ht_top_ne : t_top.Nonempty := by
    obtain ⟨Q₀, hQ₀, hmax⟩ := t.exists_max_image (fun Q ↦ krullDimQuotient K Q) ht_ne
    refine ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, ?_⟩⟩
    rw [hI_sup]
    exact le_antisymm (Finset.le_sup hQ₀) (Finset.sup_le fun Q hQ ↦ hmax Q hQ)
  let e_top := t_top.equivFin
  let e_bot := t_bot.equivFin
  let P : Fin t_top.card → Ideal (MvPolynomial ι K) := fun i ↦ (e_top.symm i).1
  let Q : Fin t_bot.card → Ideal (MvPolynomial ι K) := fun j ↦ (e_bot.symm j).1
  have hdecomp : I = (⨅ i : Fin t_top.card, P i) ⊓ (⨅ j : Fin t_bot.card, Q j) := by
    rw [show (⨅ i : Fin t_top.card, P i) = t_top.inf id from iInf_equivFin_eq_inf t_top,
      show (⨅ j : Fin t_bot.card, Q j) = t_bot.inf id from iInf_equivFin_eq_inf t_bot,
      ← Finset.inf_union, show t_top ∪ t_bot = t from by
        ext x; simp only [t_top, t_bot, Finset.mem_union, Finset.mem_filter]; tauto, ht_inf]
  have hP_hom : ∀ i, (P i).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := fun i ↦
    ht_hom _ (Finset.filter_subset _ _ (e_top.symm i).2)
  have hQ_hom : ∀ j, (Q j).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := fun j ↦
    ht_hom _ (Finset.filter_subset _ _ (e_bot.symm j).2)
  have hP_prim : ∀ i, (P i).IsPrimary := fun i ↦
    ht_prim (Finset.filter_subset _ _ (e_top.symm i).2)
  have hQ_prim : ∀ j, (Q j).IsPrimary := fun j ↦
    ht_prim (Finset.filter_subset _ _ (e_bot.symm j).2)
  have hP_rad : Function.Injective (fun i ↦ (P i).radical) := by
    intro i₁ i₂ hij
    by_contra hne
    have hne_val : P i₁ ≠ P i₂ := fun hval ↦ hne (e_top.symm.injective (Subtype.ext hval))
    exact ht_rad
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ (e_top.symm i₁).2))
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ (e_top.symm i₂).2))
      hne_val hij
  have hP_dim : ∀ i, krullDimQuotient K (P i) = krullDimQuotient K I := fun i ↦
    (Finset.mem_filter.mp (e_top.symm i).2).2
  have hQ_dim : ∀ j, krullDimQuotient K (Q j) < krullDimQuotient K I := fun j ↦ by
    have hmem := Finset.mem_filter.mp (e_bot.symm j).2
    have hle : krullDimQuotient K (Q j) ≤ krullDimQuotient K I :=
      krullDimQuotient_mono K (ht_inf ▸ Finset.inf_le hmem.1)
    exact lt_of_le_of_ne hle hmem.2
  have hres := hilbertCoeff_zero_of_primary_decomposition K
    (Finset.card_pos.mpr ht_top_ne) P Q hdecomp hP_hom hQ_hom hP_prim hQ_prim
    hP_rad hP_dim hQ_dim
  rw [hres]
  refine Finset.sum_bij (fun i _ ↦ (e_top.symm i).1)
    (fun i _ ↦ (e_top.symm i).2)
    (fun i₁ _ i₂ _ h ↦ e_top.symm.injective (Subtype.ext h))
    (fun x hx ↦ ⟨e_top ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

end PrimaryDecompositionMultiplicity

end Papers.arxiv_2609_12730
