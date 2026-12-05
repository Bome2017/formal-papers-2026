module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about Jordan's bound
   on the size of finite linear groups", arXiv:2603.15813 (v1), https://arxiv.org/abs/2603.15813v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# G-Invariant Norms and Operator Norm Properties

This module formalizes Section 2 ("Normed vector spaces and linear isometries") of Peter Müller,
*A note about Jordan's bound on the size of finite linear groups* (`arXiv:2603.15813v1`), under
standard Lean axioms.

Given a finite-dimensional complex vector space `V` and a finite subgroup `G ≤ GL(V)`, averaging
a coordinate `ℓ¹`-type norm on `V` over `G` constructs a compatible complex normed space structure
on `V` for which every `g ∈ G` acts by linear isometries, embedding `G` into `V ≃ₗᵢ[ℂ] V`. We
also establish operator norm attainment on the unit sphere and the standard operator norm
identities, inequalities, linear-isometry invariances, and eigenvalue bounds needed in subsequent
sections.

## Main declarations

* `Papers.arxiv_2603_15813.groupInvariantNormedAddCommGroup`: `G`-averaged norm on `V`.
* `Papers.arxiv_2603_15813.groupInvariantNormedSpace`: compatible `NormedSpace ℂ V` structure.
* `Papers.arxiv_2603_15813.groupInvariantNorm_apply_eq`: `G`-invariance of the averaged norm.
* `Papers.arxiv_2603_15813.exists_norm_forall_isometry_of_finite_subgroup`: existence of a
  compatible `G`-invariant complex norm on `V`.
* `Papers.arxiv_2603_15813.toLinearIsometryEquivHom`: embedding of an isometrically acting
  subgroup `G ≤ GL(V)` into `V ≃ₗᵢ[ℂ] V`.
* `Papers.arxiv_2603_15813.exists_norm_isometry_embedding_of_finite_subgroup`: existence of a
  compatible complex norm embedding finite `G ≤ GL(V)` into `V ≃ₗᵢ[ℂ] V`.
* `Papers.arxiv_2603_15813.exists_norm_eq_one_opNorm_eq`: attainment of the operator norm on the
  unit sphere.
* `Papers.arxiv_2603_15813.norm_apply_le_opNorm`, `Papers.arxiv_2603_15813.opNorm_smul_eq`,
  `Papers.arxiv_2603_15813.opNorm_add_le`, `Papers.arxiv_2603_15813.opNorm_comp_le`:
  elementary operator norm properties.
* `Papers.arxiv_2603_15813.opNorm_comp_linearIsometryEquiv`,
  `Papers.arxiv_2603_15813.opNorm_linearIsometryEquiv`,
  `Papers.arxiv_2603_15813.norm_eigenvalue_le_opNorm`: invariance under linear isometries, unit
  operator norm of linear isometries, and spectral radius bound by operator norm.

## Source correspondence

* Section 2, Lemma `\label{l:uv}` (lines 165–182):
  `groupInvariantNormedAddCommGroup`, `groupInvariantNormedSpace`, `groupInvariantNorm_apply_eq`,
  `exists_norm_forall_isometry_of_finite_subgroup`, `toLinearIsometryEquivHom`,
  `exists_norm_isometry_embedding_of_finite_subgroup`.
* Section 2, unit-sphere operator norm attainment (lines 184–188):
  `exists_norm_eq_one_opNorm_eq`.
* Section 2, operator norm inequalities and homogeneity (lines 191–195):
  `norm_apply_le_opNorm`, `opNorm_smul_eq`, `opNorm_add_le`, `opNorm_comp_le`.
* Section 2, linear-isometry invariance, isometry norm `1`, and eigenvalue bound (lines 200–206):
  `opNorm_comp_linearIsometryEquiv`, `opNorm_left_comp_linearIsometryEquiv`,
  `opNorm_right_comp_linearIsometryEquiv`, `opNorm_conj_linearIsometryEquiv`,
  `opNorm_linearIsometryEquiv`, `norm_eigenvalue_le_opNorm`, `norm_eigenvalue_le_opNorm_clm`.
-/

public section

namespace Papers.arxiv_2603_15813

section GroupInvariantNorm

/-- The canonical `ℂ`-linear embedding of a finite-dimensional complex vector space `V` into the
`ℓ¹`-sum over a subgroup `G ≤ \mathrm{GL}(V)` of coordinate spaces `Fin (finrank ℂ V) → ℂ`. -/
noncomputable def groupInvariantEmbedding
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) :
    V →ₗ[ℂ] PiLp 1 (fun _ : G ↦ (Fin (Module.finrank ℂ V) → ℂ)) where
  toFun v := WithLp.toLp 1 fun h : G ↦
    (Module.finBasis ℂ V).equivFun ((h : LinearMap.GeneralLinearGroup ℂ V).val v)
  map_add' v w := by
    ext h i
    simp
  map_smul' c v := by
    ext h i
    simp

private theorem groupInvariantEmbedding_injective
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) :
    Function.Injective (groupInvariantEmbedding G) := by
  intro v w hvw
  have h1 :
      (groupInvariantEmbedding G v) (1 : G) = (groupInvariantEmbedding G w) (1 : G) :=
    congrArg (fun f ↦ f (1 : G)) hvw
  simp only [groupInvariantEmbedding, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    OneMemClass.coe_one, Units.val_one, one_apply_eq_self] at h1
  exact (Module.finBasis ℂ V).equivFun.injective h1

/-- The `G`-averaged norm on a finite-dimensional complex vector space `V` obtained by summing the
coordinate norm of `h v` over all elements `h` of a finite subgroup `G ≤ \mathrm{GL}(V)`. -/
@[instance_reducible]
noncomputable def groupInvariantNormedAddCommGroup
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) [Finite G] :
    NormedAddCommGroup V :=
  let _ : Fintype G := Fintype.ofFinite G
  NormedAddCommGroup.induced V
    (PiLp 1 fun _ : G ↦ (Fin (Module.finrank ℂ V) → ℂ))
    (groupInvariantEmbedding G) (by exact groupInvariantEmbedding_injective G)

/-- The complex normed space structure on `V` compatible with `groupInvariantNormedAddCommGroup`
and the underlying `Module ℂ V`. -/
@[instance_reducible]
noncomputable def groupInvariantNormedSpace
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) [Finite G] :
    @NormedSpace ℂ V _ (groupInvariantNormedAddCommGroup G).toSeminormedAddCommGroup :=
  let _ : Fintype G := Fintype.ofFinite G
  let _ : SeminormedAddCommGroup V :=
    (groupInvariantNormedAddCommGroup G).toSeminormedAddCommGroup
  { toModule := ‹Module ℂ V›
    norm_smul_le := fun c v ↦ by
      change ‖groupInvariantEmbedding G (c • v)‖ ≤ ‖c‖ * ‖groupInvariantEmbedding G v‖
      rw [map_smul]
      exact norm_smul_le c (groupInvariantEmbedding G v) }

/-- The averaged norm `groupInvariantNormedAddCommGroup` is invariant under every element of `G`. -/
theorem groupInvariantNorm_apply_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) [Finite G]
    {g : LinearMap.GeneralLinearGroup ℂ V} (hg : g ∈ G) (v : V) :
    @norm V (groupInvariantNormedAddCommGroup G).toNorm (g.val v) =
      @norm V (groupInvariantNormedAddCommGroup G).toNorm v := by
  let _ : Fintype G := Fintype.ofFinite G
  change ‖groupInvariantEmbedding G (g.val v)‖ = ‖groupInvariantEmbedding G v‖
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ fun h ↦ ?_
  simp only [groupInvariantEmbedding, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul]
  rfl

/-- Every finite subgroup `G ≤ \mathrm{GL}(V)` of linear automorphisms of a finite-dimensional
complex vector space `V` preserves a compatible complex norm on `V`. -/
theorem exists_norm_forall_isometry_of_finite_subgroup
    {V : Type*} [instAdd : AddCommGroup V] [instMod : Module ℂ V]
    [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) [Finite G] :
    ∃ (na : NormedAddCommGroup V)
      (ns : @NormedSpace ℂ V _ na.toSeminormedAddCommGroup),
      na.toAddCommGroup = instAdd ∧
      ns.toModule ≍ instMod ∧
      ∀ g ∈ G, ∀ v : V, @norm V na.toNorm (g.val v) = @norm V na.toNorm v :=
  ⟨groupInvariantNormedAddCommGroup G, groupInvariantNormedSpace G, rfl, HEq.rfl,
    fun _ hg v ↦ groupInvariantNorm_apply_eq G hg v⟩

/-- The canonical group homomorphism embedding a subgroup `G ≤ \mathrm{GL}(V)` that acts by
isometries on a complex normed space `V` into the group `V ≃ₗᵢ[ℂ] V` of linear isometries. -/
def toLinearIsometryEquivHom
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V))
    (hG : ∀ g ∈ G, ∀ v : V, ‖g.val v‖ = ‖v‖) :
    G →* (V ≃ₗᵢ[ℂ] V) where
  toFun g :=
    { toLinearEquiv := (g : LinearMap.GeneralLinearGroup ℂ V).toLinearEquiv
      norm_map' := hG g.1 g.2 }
  map_one' := LinearIsometryEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Applying `toLinearIsometryEquivHom G hG g` to `v` agrees with the underlying linear map
of `g`. -/
@[simp]
theorem toLinearIsometryEquivHom_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V))
    (hG : ∀ g ∈ G, ∀ v : V, ‖g.val v‖ = ‖v‖)
    (g : G) (v : V) :
    (toLinearIsometryEquivHom G hG g) v = (g : LinearMap.GeneralLinearGroup ℂ V).val v := by
  rfl

/-- The underlying linear equivalence of `toLinearIsometryEquivHom G hG g` agrees with
`(g : \mathrm{GL}(V)).toLinearEquiv`. -/
@[simp]
theorem toLinearIsometryEquivHom_toLinearEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V))
    (hG : ∀ g ∈ G, ∀ v : V, ‖g.val v‖ = ‖v‖)
    (g : G) :
    (toLinearIsometryEquivHom G hG g).toLinearEquiv =
      (g : LinearMap.GeneralLinearGroup ℂ V).toLinearEquiv := by
  rfl

/-- The homomorphism `toLinearIsometryEquivHom G hG` is injective. -/
theorem toLinearIsometryEquivHom_injective
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V))
    (hG : ∀ g ∈ G, ∀ v : V, ‖g.val v‖ = ‖v‖) :
    Function.Injective (toLinearIsometryEquivHom G hG) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Units.ext
  ext v
  exact DFunLike.congr_fun h v

/-- A finite-dimensional complex vector space `V` with a finite subgroup `G ≤ \mathrm{GL}(V)`
admits a compatible complex norm under which `G` embeds injectively into `V ≃ₗᵢ[ℂ] V`. -/
theorem exists_norm_isometry_embedding_of_finite_subgroup
    {V : Type*} [instAdd : AddCommGroup V] [instMod : Module ℂ V]
    [FiniteDimensional ℂ V]
    (G : Subgroup (LinearMap.GeneralLinearGroup ℂ V)) [Finite G] :
    ∃ (na : NormedAddCommGroup V)
      (ns : @NormedSpace ℂ V _ na.toSeminormedAddCommGroup),
      na.toAddCommGroup = instAdd ∧
      ns.toModule ≍ instMod ∧
      let _ := na.toSeminormedAddCommGroup
      let _ := ns.toModule
      ∃ φ : G →* (V ≃ₗᵢ[ℂ] V),
        Function.Injective φ ∧
        ∀ (g : G) (v : V), φ g v = (g : LinearMap.GeneralLinearGroup ℂ V).val v := by
  let na : NormedAddCommGroup V := groupInvariantNormedAddCommGroup G
  let ns : @NormedSpace ℂ V _ na.toSeminormedAddCommGroup := groupInvariantNormedSpace G
  refine ⟨na, ns, rfl, HEq.rfl, ?_⟩
  refine ⟨@toLinearIsometryEquivHom V na ns G
      (fun _ hg v ↦ groupInvariantNorm_apply_eq G hg v),
    @toLinearIsometryEquivHom_injective V na ns G _, fun _ _ ↦ rfl⟩

end GroupInvariantNorm

section OperatorNorm

/-- For a continuous linear endomorphism `a` of a nontrivial finite-dimensional complex normed
space `V`, the operator norm `‖a‖` is attained at some unit vector `v` with `‖v‖ = 1`. -/
theorem exists_norm_eq_one_opNorm_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (a : V →L[ℂ] V) :
    ∃ v : V, ‖v‖ = 1 ∧ ‖a‖ = ‖a v‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hcompact : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq (E := V) (c := 1) zero_le_one
  have hne : (Metric.sphere (0 : V) 1).Nonempty := ⟨v₀, by simpa [Metric.mem_sphere] using hv₀⟩
  obtain ⟨v, hv_mem, hv_max⟩ := hcompact.exists_isMaxOn hne a.continuous.norm.continuousOn
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_mem
  refine ⟨v, hv_norm, le_antisymm ?_ ?_⟩
  · refine a.opNorm_le_bound (norm_nonneg (a v)) fun w ↦ ?_
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let u : V := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by simpa [Metric.mem_sphere] using hu_norm
      have h_le : ‖a u‖ ≤ ‖a v‖ := hv_max hu_mem
      have h_eq : ‖a u‖ = ‖w‖⁻¹ * ‖a w‖ := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      rw [h_eq, inv_mul_le_iff₀ hw_pos] at h_le
      simpa [mul_comm] using h_le
  · calc
      ‖a v‖ ≤ ‖a‖ * ‖v‖ := a.le_opNorm v
      _ = ‖a‖ := by rw [hv_norm, mul_one]

/-- The norm of `a v` is bounded by `‖a‖ * ‖v‖`. -/
theorem norm_apply_le_opNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (a : V →L[ℂ] V) (v : V) :
    ‖a v‖ ≤ ‖a‖ * ‖v‖ :=
  a.le_opNorm v

/-- The operator norm satisfies `‖c • a‖ = ‖c‖ * ‖a‖` for `c : ℂ`. -/
theorem opNorm_smul_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) (a : V →L[ℂ] V) :
    ‖c • a‖ = ‖c‖ * ‖a‖ :=
  norm_smul c a

/-- The operator norm satisfies the triangle inequality `‖a + b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem opNorm_add_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (a b : V →L[ℂ] V) :
    ‖a + b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_add_le a b

/-- The operator norm is submultiplicative under composition: `‖a.comp b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem opNorm_comp_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (a b : V →L[ℂ] V) :
    ‖a.comp b‖ ≤ ‖a‖ * ‖b‖ :=
  ContinuousLinearMap.opNorm_comp_le a b

/-- Pre- and post-composing a continuous linear endomorphism by linear isometries preserves its
operator norm. -/
theorem opNorm_comp_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V →L[ℂ] V) (x y : V ≃ₗᵢ[ℂ] V) :
    ‖(x.toContinuousLinearEquiv : V →L[ℂ] V).comp
      (a.comp (y.toContinuousLinearEquiv : V →L[ℂ] V))‖ = ‖a‖ := by
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Post-composing a continuous linear endomorphism by a linear isometry preserves its operator
norm. -/
theorem opNorm_left_comp_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x : V ≃ₗᵢ[ℂ] V) (a : V →L[ℂ] V) :
    ‖(x.toContinuousLinearEquiv : V →L[ℂ] V).comp a‖ = ‖a‖ :=
  ContinuousLinearMap.opNorm_linearIsometryEquiv_comp x a

/-- Pre-composing a continuous linear endomorphism by a linear isometry preserves its operator
norm. -/
theorem opNorm_right_comp_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : V →L[ℂ] V) (y : V ≃ₗᵢ[ℂ] V) :
    ‖a.comp (y.toContinuousLinearEquiv : V →L[ℂ] V)‖ = ‖a‖ :=
  ContinuousLinearMap.opNorm_comp_linearIsometryEquiv a y

/-- Conjugating a continuous linear endomorphism by a linear isometry preserves its operator
norm. -/
theorem opNorm_conj_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x : V ≃ₗᵢ[ℂ] V) (a : V →L[ℂ] V) :
    ‖((x⁻¹.toContinuousLinearEquiv : V →L[ℂ] V) * a) *
      (x.toContinuousLinearEquiv : V →L[ℂ] V)‖ = ‖a‖ :=
  opNorm_comp_linearIsometryEquiv a x⁻¹ x

/-- Every linear isometry on a nontrivial complex normed space has operator norm `1`. -/
theorem opNorm_linearIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    (x : V ≃ₗᵢ[ℂ] V) :
    ‖(x.toContinuousLinearEquiv : V →L[ℂ] V)‖ = 1 :=
  x.norm_toContinuousLinearMap

/-- The modulus of any eigenvalue of a continuous linear endomorphism `a` is bounded above by the
operator norm `‖a‖`. -/
theorem norm_eigenvalue_le_opNorm_clm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : V →L[ℂ] V} {μ : ℂ} (hμ : Module.End.HasEigenvalue a.toLinearMap μ) :
    ‖μ‖ ≤ ‖a‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have h_le : ‖μ‖ * ‖v‖ ≤ ‖a‖ * ‖v‖ := by
    calc
      ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
      _ = ‖a v‖ := by rw [← hv.apply_eq_smul]; rfl
      _ ≤ ‖a‖ * ‖v‖ := a.le_opNorm v
  exact le_of_mul_le_mul_right h_le hv_pos

/-- The modulus of any eigenvalue of a linear endomorphism `a` of a finite-dimensional complex
normed space is bounded above by the operator norm `‖LinearMap.toContinuousLinearMap a‖`. -/
theorem norm_eigenvalue_le_opNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {a : Module.End ℂ V} {μ : ℂ} (hμ : a.HasEigenvalue μ) :
    ‖μ‖ ≤ ‖LinearMap.toContinuousLinearMap a‖ :=
  norm_eigenvalue_le_opNorm_clm (a := LinearMap.toContinuousLinearMap a) (by simpa using hμ)

end OperatorNorm

end Papers.arxiv_2603_15813
