module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.Distribution.FlatChart
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Manifold.Foliation.Leaf
public import TauCeti.Geometry.Symplectic.Coadjoint

import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import TauCeti.Geometry.Manifold.Distribution.VectorBundle

/-!
# Lie Algebra, Coadjoint Orbit, and Foliation Preliminaries

Under standard Lean axioms, this module formalizes Sections 2.1–2.3 (`def:1`–`def:7`, `prop:1`,
`prop:2`) of Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu,
Michel Bertrand Djiadeu Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and
the Koszul Form"* (`arXiv:2609.30976v1`), directly on canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* Lie algebras & classical matrix algebras (`def:1`, `def:2`, `prop:1`): `lie_jacobi_identity`,
  `mem_lieCenter_iff`, `isSimple_not_isLieAbelian`, `isSimple_finrank_gt_one`,
  `lieSubalgebra_bracket_mem`, `mem_sl_iff_trace_zero`, `finrank_sl_fin`,
  `finrank_real_sl_complex`, `mem_so_iff_add_transpose_eq_zero`, `soEntryEquiv`, `finrank_so`,
  `mem_lieSubalgebra_sl_iff`, `mem_lieSubalgebra_so_iff`.
* Adjoint/coadjoint, KKS & Souriau (`def:3`, `def:4`): `adjointRep_apply`, `coadjointRep_apply`,
  `coadjointOrbit`, `kksSymplecticForm_apply`, `souriauCocycleTensor`, `IsLieTwoCocycle`,
  `souriauMetric`, `souriauCocycleTensor_isAlt`, `souriauMetric_sub_swap`, `souriauMetric_isSymm`.
* Foliations & Lie orbits (`def:5`, `def:6`, `def:7`, `prop:2`): `foliation_exists_flatChart`,
  `foliation_exists_flatChart_extend`, `actionOrbit`, `isotropyGroup`,
  `infinitesimalActionOrbitFoliation`, `actionOrbitFoliation`,
  `mulInvariantExp_mem_leaf_actionOrbitFoliation`.

## Source correspondence

`Manuscript1.tex` (`arXiv:2609.30976v1`, Sections 2.1–2.3): `\label{def:1}`, `\label{c}`,
`\label{def:2}`, `\label{prop:1}`, `\label{def:3}`, `\label{def:4}`, `\label{def:5}`,
`\label{def:6}`, `\label{00}`, `\label{def:7}`, `\label{prop:2}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30976

open Bundle Filter Function Matrix Module Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

/-! ### Section 2.1: Lie algebras and classical matrix Lie algebras -/

section LieAlgebras

section General

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Jacobi identity in a Lie algebra (`def:1`). -/
theorem lie_jacobi_identity (X Y Z : L) :
    ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆ = 0 :=
  lie_jacobi X Y Z

/-- An element lies in the center of `L` iff its bracket with every element vanishes (`def:1`). -/
theorem mem_lieCenter_iff {X : L} : X ∈ LieAlgebra.center R L ↔ ∀ Y : L, ⁅X, Y⁆ = 0 := by
  simp only [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h Y ↦ ?_, fun h Y ↦ ?_⟩ <;> rw [← neg_eq_zero, lie_skew] <;> exact h Y

/-- The center of a Lie algebra is an abelian Lie subalgebra/ideal (`def:1`). -/
theorem lieCenter_isLieAbelian : IsLieAbelian (LieAlgebra.center R L) :=
  inferInstance

/-- A Lie subalgebra is closed under the Lie bracket (`def:2`). -/
theorem lieSubalgebra_bracket_mem (S : LieSubalgebra R L) {X Y : L}
    (hX : X ∈ S) (hY : Y ∈ S) : ⁅X, Y⁆ ∈ S :=
  S.lie_mem hX hY

end General

/-- Every simple Lie algebra is semisimple (`def:1`). -/
theorem isSimple_isSemisimple (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSimple R L] : LieAlgebra.IsSemisimple R L :=
  inferInstance

/-- A simple Lie algebra is not abelian (`def:1`). -/
theorem isSimple_not_isLieAbelian (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieAlgebra.IsSimple R L] : ¬IsLieAbelian L :=
  LieAlgebra.IsSimple.non_abelian R

/-- Over a field, a simple finite-dimensional Lie algebra has dimension strictly greater than `1`,
matching the convention excluding 0- and 1-dimensional Lie algebras (`def:1`). -/
theorem isSimple_finrank_gt_one (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSimple K L] [Module.Finite K L] : 1 < Module.finrank K L := by
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K L
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hne : Module.finrank K L ≠ 1 := by
    intro h1
    rw [_root_.finrank_eq_one_iff'] at h1
    obtain ⟨v, _, hv⟩ := h1
    apply isSimple_not_isLieAbelian K L
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hv x
    obtain ⟨b, rfl⟩ := hv y
    simp only [smul_lie, lie_smul, lie_self, smul_zero]
  omega

section ClassicalMatrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Membership in `sl(n, R)` is trace zero (`prop:1`). -/
theorem mem_sl_iff_trace_zero {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) : A ∈ LieAlgebra.SpecialLinear.sl n R ↔ A.trace = 0 :=
  LieAlgebra.SpecialLinear.mem_sl_iff

/-- Over any field `K`, `dim_K sl(n, K) = n^2 - 1` (`prop:1`). -/
theorem finrank_sl_fin (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (LieAlgebra.SpecialLinear.sl (Fin n) K) = n ^ 2 - 1 := by
  simp [TauCeti.finrank_sl]

/-- Real dimension of `sl(2, ℝ)` is `3` (`prop:1`). -/
theorem finrank_sl2_real :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 := by
  norm_num [finrank_sl_fin]

/-- Real dimension of `sl(n, ℂ)` is `2 * (n^2 - 1)` (`prop:1`). -/
theorem finrank_real_sl_complex (n : ℕ) :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) = 2 * (n ^ 2 - 1) := by
  rw [finrank_real_of_complex, finrank_sl_fin]

/-- Membership in `so(n, ℝ)` is `A + Aᵀ = 0` (`prop:1`). -/
theorem mem_so_iff_add_transpose_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : A ∈ LieAlgebra.Orthogonal.so n ℝ ↔ A + Aᵀ = 0 := by
  rw [LieAlgebra.Orthogonal.mem_so n ℝ A, add_eq_zero_iff_eq_neg']

/-- Skew-symmetric `n × n` real matrices are linearly equivalent to their strictly
upper-triangular entries `p.1 < p.2` (`prop:1`). -/
def soEntryEquiv (n : ℕ) :
    LieAlgebra.Orthogonal.so (Fin n) ℝ ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.val p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨Matrix.of fun i j ↦
        if h : i < j then g ⟨(i, j), h⟩
        else if h' : j < i then -g ⟨(j, i), h'⟩
        else 0, by
      rw [LieAlgebra.Orthogonal.mem_so (Fin n) ℝ]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, lt_asymm hij]
      · simp
      · simp [hji, lt_asymm hji]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    have hA := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ A.val).mp A.property
    have hji_eq : A.val j i = -A.val i j := by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hA
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp only [lt_self_iff_false, ↓reduceDIte]
      linarith
    · simp [lt_asymm hji, hji, hji_eq]
  right_inv g := by
    funext p
    simp [p.property]

@[simp]
theorem soEntryEquiv_apply (n : ℕ) (A : LieAlgebra.Orthogonal.so (Fin n) ℝ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    soEntryEquiv n A p = A.val p.1.1 p.1.2 :=
  (rfl)

@[simp]
theorem soEntryEquiv_symm_apply_of_lt (n : ℕ) (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    {i j : Fin n} (hij : i < j) :
    ((soEntryEquiv n).symm g).val i j = g ⟨(i, j), hij⟩ :=
  congrFun ((soEntryEquiv n).apply_symm_apply g) ⟨(i, j), hij⟩

@[simp]
theorem soEntryEquiv_symm_apply_of_gt (n : ℕ) (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    {i j : Fin n} (hji : j < i) :
    ((soEntryEquiv n).symm g).val i j = -g ⟨(j, i), hji⟩ := by
  have h := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ ((soEntryEquiv n).symm g).val).mp
    ((soEntryEquiv n).symm g).property
  have hji_eq : ((soEntryEquiv n).symm g).val i j = -((soEntryEquiv n).symm g).val j i := by
    simpa [eq_neg_iff_add_eq_zero, add_comm] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) h
  rw [hji_eq, soEntryEquiv_symm_apply_of_lt n g hji]

@[simp]
theorem soEntryEquiv_symm_apply_diag (n : ℕ) (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
    (i : Fin n) : ((soEntryEquiv n).symm g).val i i = 0 := by
  have h := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ ((soEntryEquiv n).symm g).val).mp
    ((soEntryEquiv n).symm g).property
  have hii : ((soEntryEquiv n).symm g).val i i = -((soEntryEquiv n).symm g).val i i := by
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) h
  linarith

private theorem card_strictlyUpperPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, ← Nat.choose_two_right]
  have hcard := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  simpa [Finset.univ_product_univ] using hcard

/-- Dimension of `so(n, ℝ)` is `n * (n - 1) / 2` (`prop:1`). -/
theorem finrank_so (n : ℕ) :
    Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin n) ℝ) = n * (n - 1) / 2 := by
  rw [(soEntryEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, card_strictlyUpperPairs]

/-- Dimension of `so(2, ℝ)` is `1` (`prop:1`). -/
private theorem finrank_so2 : Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin 2) ℝ) = 1 := by
  rw [finrank_so]

/-- Dimension of `so(3, ℝ)` is `3` (`prop:1`). -/
private theorem finrank_so3 : Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) = 3 := by
  rw [finrank_so]

/-- Lie subalgebra correspondence between `SL(n, ℝ)` and `sl(n, ℝ)` (`prop:1`). -/
theorem mem_lieSubalgebra_sl_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup
          ((Matrix.SpecialLinearGroup.toGL :
              Matrix.SpecialLinearGroup (Fin n) ℝ →* GL (Fin n) ℝ).range :
            Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) ↔
      A ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
  TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl A

/-- Lie subalgebra correspondence between `SO(n, ℝ)` and `so(n, ℝ)` (`prop:1`). -/
theorem mem_lieSubalgebra_so_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup
          (MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
            (show QuadraticForm ℝ (Fin n → ℝ) from realCliffordForm n 0)) :
              Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so n A

end ClassicalMatrix

end LieAlgebras

/-! ### Section 2.2: Adjoint/coadjoint representations, KKS form, and Souriau metric -/

section CoadjointAndSouriau

section Representations

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- Pointwise formula for the adjoint representation `Ad_g` (`def:3`). -/
theorem adjointRep_apply (g : G) (X : GroupLieAlgebra I G) :
    TauCeti.Lie.adjointRepresentation 𝕜 I G g X =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) g X :=
  TauCeti.Lie.adjointRepresentation_apply g X

/-- Pointwise formula for the coadjoint representation `⟨Ad*_g F, Y⟩ = ⟨F, Ad_{g⁻¹} Y⟩`
(`def:3`). -/
theorem coadjointRep_apply (g : G) (F : Dual 𝕜 (GroupLieAlgebra I G))
    (Y : GroupLieAlgebra I G) :
    TauCeti.Lie.coadjointRepresentation 𝕜 I G g F Y =
      F (TauCeti.Lie.adjointContinuousLinearMap (I := I) g⁻¹ Y) :=
  TauCeti.Lie.coadjointRepresentation_apply g F Y

/-- Multiplicative action of `G` on `𝔤*` induced by `TauCeti.Lie.coadjointRepresentation`. -/
@[instance_reducible]
def coadjointMulAction : MulAction G (Dual 𝕜 (GroupLieAlgebra I G)) :=
  MulAction.compHom _ (TauCeti.Lie.coadjointRepresentation 𝕜 I G)

/-- The coadjoint orbit `O_F = {Ad*_g F | g ∈ G}` (`def:3`). -/
def coadjointOrbit (F : Dual 𝕜 (GroupLieAlgebra I G)) : Set (Dual 𝕜 (GroupLieAlgebra I G)) :=
  @MulAction.orbit G (Dual 𝕜 (GroupLieAlgebra I G)) (coadjointMulAction 𝕜 I G).toSMul F

theorem coadjointOrbit_def (F : Dual 𝕜 (GroupLieAlgebra I G)) :
    coadjointOrbit 𝕜 I G F =
      @MulAction.orbit G (Dual 𝕜 (GroupLieAlgebra I G)) (coadjointMulAction 𝕜 I G).toSMul F :=
  (rfl)

@[simp]
theorem mem_coadjointOrbit_iff {F μ : Dual 𝕜 (GroupLieAlgebra I G)} :
    μ ∈ coadjointOrbit 𝕜 I G F ↔
      ∃ g : G, TauCeti.Lie.coadjointRepresentation 𝕜 I G g F = μ := by
  let _ := coadjointMulAction 𝕜 I G
  exact MulAction.mem_orbit_iff

end Representations

section CoadjointSmooth

/-- Derivative at the identity of the coadjoint orbit map `g ↦ (Ad*_g ν) ξ` (`def:3`). -/
theorem coadjointRep_deriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (ν : Dual ℝ (GroupLieAlgebra I G)) (ξ η : GroupLieAlgebra I G) :
    mvfderiv I (fun g : G ↦ TauCeti.Lie.coadjointRepresentation ℝ I G g ν ξ) 1 η =
      ν ⁅ξ, η⁆ :=
  TauCeti.Lie.mvfderiv_coadjointRepresentation_apply_one ν ξ η

end CoadjointSmooth

section KKS

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] (ν : Dual ℝ L)

/-- Formula for the Kirillov–Kostant–Souriau symplectic form on `L ⧸ L_ν` (`def:3`). -/
theorem kksSymplecticForm_apply (ξ η : L) :
    ν.kksSymplecticForm (Submodule.Quotient.mk ξ) (Submodule.Quotient.mk η) = ν ⁅ξ, η⁆ := by
  change ν.kksSymplecticForm.toBilinForm _ _ = _
  rw [Dual.kksSymplecticForm_toBilinForm, ν.kksForm_mk]

/-- Finite-dimensional coadjoint tangent spaces `L ⧸ L_ν` have even dimension (`def:3`). -/
theorem even_finrank_coadjointTangent
    [FiniteDimensional ℝ (L ⧸ (TauCeti.lieAnnihilator ℝ L ν).toSubmodule)] :
    Even (Module.finrank ℝ (L ⧸ (TauCeti.lieAnnihilator ℝ L ν).toSubmodule)) :=
  ν.even_finrank_quotient_lieAnnihilator

end KKS

section Souriau

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Souriau's cocycle-modified bilinear pairing
`θ̃_η(Z₁, Z₂) = θ(Z₁, Z₂) + η ⁅Z₁, Z₂⁆` (`def:4`). -/
def souriauCocycleTensor (θ : LinearMap.BilinForm ℝ 𝔤) (η : Dual ℝ 𝔤) :
    LinearMap.BilinForm ℝ 𝔤 :=
  LinearMap.mk₂ ℝ (fun Z₁ Z₂ ↦ θ Z₁ Z₂ + η ⁅Z₁, Z₂⁆)
    (fun _ _ _ ↦ by simp only [LinearMap.add_apply, map_add, add_lie]; ring)
    (fun _ _ _ ↦ by simp only [LinearMap.smul_apply, map_smul, smul_lie, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul, smul_eq_mul]; ring)

@[simp]
theorem souriauCocycleTensor_apply (θ : LinearMap.BilinForm ℝ 𝔤) (η : Dual ℝ 𝔤)
    (Z₁ Z₂ : 𝔤) :
    souriauCocycleTensor θ η Z₁ Z₂ = θ Z₁ Z₂ + η ⁅Z₁, Z₂⁆ :=
  (rfl)

/-- If `θ` is alternating, then `souriauCocycleTensor θ η` is alternating (`def:4`). -/
theorem souriauCocycleTensor_isAlt {θ : LinearMap.BilinForm ℝ 𝔤} (hθ : θ.IsAlt)
    (η : Dual ℝ 𝔤) : (souriauCocycleTensor θ η).IsAlt := by
  intro Z
  simp [hθ Z]

/-- Antisymmetry of `souriauCocycleTensor θ η` when `θ` is alternating (`def:4`). -/
theorem souriauCocycleTensor_antisymm {θ : LinearMap.BilinForm ℝ 𝔤} (hθ : θ.IsAlt)
    (η : Dual ℝ 𝔤) (Z₁ Z₂ : 𝔤) :
    souriauCocycleTensor θ η Z₁ Z₂ = -souriauCocycleTensor θ η Z₂ Z₁ :=
  ((souriauCocycleTensor_isAlt hθ η).neg_eq Z₂ Z₁).symm

/-- The Lie algebra 2-cocycle condition for a bilinear form `θ` on `𝔤`:
`θ(X, ⁅Y, Z⁆) + θ(Y, ⁅Z, X⁆) + θ(Z, ⁅X, Y⁆) = 0`. -/
def IsLieTwoCocycle (θ : LinearMap.BilinForm ℝ 𝔤) : Prop :=
  ∀ X Y Z : 𝔤, θ X ⁅Y, Z⁆ + θ Y ⁅Z, X⁆ + θ Z ⁅X, Y⁆ = 0

theorem isLieTwoCocycle_def (θ : LinearMap.BilinForm ℝ 𝔤) :
    IsLieTwoCocycle θ ↔ ∀ X Y Z : 𝔤, θ X ⁅Y, Z⁆ + θ Y ⁅Z, X⁆ + θ Z ⁅X, Y⁆ = 0 :=
  Iff.rfl

/-- Generalized Fisher–Souriau metric pulled back to `𝔤` via `Z ↦ ⁅β, Z⁆`:
`souriauMetric θ η β Z₁ Z₂ = θ̃_η(Z₁, ⁅β, Z₂⁆)`, representing `g_β(⁅β, Z₁⁆, ⁅β, Z₂⁆)` (`def:4`). -/
def souriauMetric (θ : LinearMap.BilinForm ℝ 𝔤) (η : Dual ℝ 𝔤) (β : 𝔤) :
    LinearMap.BilinForm ℝ 𝔤 :=
  LinearMap.mk₂ ℝ (fun Z₁ Z₂ ↦ souriauCocycleTensor θ η Z₁ ⁅β, Z₂⁆)
    (fun _ _ _ ↦ by simp only [LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by simp only [LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [lie_add, map_add])
    (fun _ _ _ ↦ by simp only [lie_smul, map_smul, smul_eq_mul])

@[simp]
theorem souriauMetric_apply (θ : LinearMap.BilinForm ℝ 𝔤) (η : Dual ℝ 𝔤) (β Z₁ Z₂ : 𝔤) :
    souriauMetric θ η β Z₁ Z₂ = souriauCocycleTensor θ η Z₁ ⁅β, Z₂⁆ :=
  (rfl)

/-- Skew-symmetry defect of `souriauMetric θ η β` for a 2-cocycle `θ` (`def:4`). -/
theorem souriauMetric_sub_swap {θ : LinearMap.BilinForm ℝ 𝔤}
    (hCocycle : IsLieTwoCocycle θ) (η : Dual ℝ 𝔤) (β Z₁ Z₂ : 𝔤) :
    souriauMetric θ η β Z₁ Z₂ - souriauMetric θ η β Z₂ Z₁ =
      souriauCocycleTensor θ η β ⁅Z₁, Z₂⁆ := by
  simp only [souriauMetric_apply, souriauCocycleTensor_apply]
  have hc := hCocycle Z₁ β Z₂
  have hjac := lie_jacobi Z₁ β Z₂
  have h1 : ⁅Z₁, β⁆ = -⁅β, Z₁⁆ := (lie_skew Z₁ β).symm
  have h2 : ⁅Z₁, Z₂⁆ = -⁅Z₂, Z₁⁆ := (lie_skew Z₁ Z₂).symm
  rw [h1, map_neg] at hc
  have hθ : θ Z₁ ⁅β, Z₂⁆ - θ Z₂ ⁅β, Z₁⁆ = θ β ⁅Z₁, Z₂⁆ := by
    rw [h2, map_neg]
    linarith
  have hη : η ⁅Z₁, ⁅β, Z₂⁆⁆ - η ⁅Z₂, ⁅β, Z₁⁆⁆ = η ⁅β, ⁅Z₁, Z₂⁆⁆ := by
    rw [h1, lie_neg] at hjac
    have hbr : ⁅Z₁, ⁅β, Z₂⁆⁆ - ⁅Z₂, ⁅β, Z₁⁆⁆ = ⁅β, ⁅Z₁, Z₂⁆⁆ := by
      rw [h2, lie_neg]
      exact eq_neg_of_add_eq_zero_left (by rw [← hjac]; abel)
    rw [← map_sub, hbr]
  linarith

/-- Symmetry of the generalized Fisher–Souriau metric `g_β([β, Z₁], [β, Z₂])` when `θ` is a
2-cocycle and `β` lies in the radical of `θ̃_η` (`def:4`). -/
theorem souriauMetric_isSymm {θ : LinearMap.BilinForm ℝ 𝔤}
    (hCocycle : IsLieTwoCocycle θ) {η : Dual ℝ 𝔤} {β : 𝔤}
    (hβ : ∀ Z : 𝔤, souriauCocycleTensor θ η β Z = 0) :
    (souriauMetric θ η β).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro Z₁ Z₂
  have hdiff := souriauMetric_sub_swap hCocycle η β Z₁ Z₂
  rw [hβ ⁅Z₁, Z₂⁆, sub_eq_zero] at hdiff
  exact hdiff

/-- Specialization of `souriauMetric_isSymm` to the exact (`θ = 0`) case when `ad_β^* η = 0`. -/
theorem souriauMetric_isSymm_of_zero_cocycle {η : Dual ℝ 𝔤} {β : 𝔤}
    (hβ : ∀ Z : 𝔤, η ⁅β, Z⁆ = 0) :
    (souriauMetric 0 η β).IsSymm :=
  souriauMetric_isSymm (fun _ _ _ ↦ by simp) (fun Z ↦ by simp [hβ Z])

end Souriau

end CoadjointAndSouriau

/-! ### Section 2.3: Foliations, Lie group actions, and orbits -/

section FoliationsAndOrbits

section FlatCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {m : ℕ∞} {k : ℕ}

/-- Local Frobenius flat chart for a `C^m` foliation of rank `k` at an interior point
(`def:5`, `def:6`). -/
theorem foliation_exists_flatChart (hm : 1 ≤ m) [IsManifold I ((m : ℕ∞ω) + 1) M]
    (F : TauCeti.Foliation I (m : ℕ∞ω) M k) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ (e : OpenPartialHomeomorph M H) (W : Submodule ℝ E),
      e ∈ IsManifold.maximalAtlas I m M ∧ x ∈ e.source ∧ Module.finrank ℝ W = k ∧
        ∀ y ∈ e.source,
          (F.distribution y).map (mfderiv I 𝓘(ℝ, E) (I ∘ e) y).toLinearMap = W := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (m : ℕ∞ω) + 1)
    (le_trans (by exact_mod_cast hm) le_self_add)
  exact F.isInvolutiveDistribution.exists_flatChart hm le_rfl F.isContMDiffDistribution hx

/-- Extended Frobenius flat coordinate map `Φ : PartialEquiv M E` for a `C^m` foliation
at an interior point (`def:5`, `def:6`). -/
theorem foliation_exists_flatChart_extend (hm : 1 ≤ m) [IsManifold I ((m : ℕ∞ω) + 1) M]
    (F : TauCeti.Foliation I (m : ℕ∞ω) M k) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ (Φ : PartialEquiv M E) (W : Submodule ℝ E),
      IsOpen Φ.source ∧ x ∈ Φ.source ∧ Module.finrank ℝ W = k ∧
        ContMDiffOn I 𝓘(ℝ, E) m Φ Φ.source ∧
        (∀ z ∈ Φ.source, (F.distribution z).map (mfderiv I 𝓘(ℝ, E) Φ z).toLinearMap = W) ∧
        ∀ z ∈ Φ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) Φ z) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (m : ℕ∞ω) + 1)
    (le_trans (by exact_mod_cast hm) le_self_add)
  exact F.isInvolutiveDistribution.exists_flatChart_extend hm le_rfl F.isContMDiffDistribution hx

/-- Extended Frobenius flat coordinate map on a boundaryless manifold (`def:5`, `def:6`). -/
theorem foliation_exists_flatChart_extend_of_boundaryless [BoundarylessManifold I M]
    (hm : 1 ≤ m) [IsManifold I ((m : ℕ∞ω) + 1) M]
    (F : TauCeti.Foliation I (m : ℕ∞ω) M k) (x : M) :
    ∃ (Φ : PartialEquiv M E) (W : Submodule ℝ E),
      IsOpen Φ.source ∧ x ∈ Φ.source ∧ Module.finrank ℝ W = k ∧
        ContMDiffOn I 𝓘(ℝ, E) m Φ Φ.source ∧
        (∀ z ∈ Φ.source, (F.distribution z).map (mfderiv I 𝓘(ℝ, E) Φ z).toLinearMap = W) ∧
        ∀ z ∈ Φ.source, Function.Injective (mfderiv I 𝓘(ℝ, E) Φ z) :=
  foliation_exists_flatChart_extend hm F (BoundarylessManifold.isInteriorPoint (I := I) (x := x))

end FlatCharts

section GroupOrbits

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Orbit of a point `x` under a group action (`def:7`). -/
def actionOrbit (G : Type*) {M : Type*} [Group G] [MulAction G M] (x : M) : Set M :=
  MulAction.orbit G x

theorem actionOrbit_def (G : Type*) {M : Type*} [Group G] [MulAction G M] (x : M) :
    actionOrbit G x = MulAction.orbit G x :=
  (rfl)

@[simp]
theorem mem_actionOrbit_iff {G M : Type*} [Group G] [MulAction G M] {x y : M} :
    y ∈ actionOrbit G x ↔ ∃ g : G, g • x = y :=
  MulAction.mem_orbit_iff

/-- Isotropy (stabilizer) subgroup at `x` (`def:7`). -/
def isotropyGroup (G : Type*) {M : Type*} [Group G] [MulAction G M] (x : M) : Subgroup G :=
  MulAction.stabilizer G x

theorem isotropyGroup_def (G : Type*) {M : Type*} [Group G] [MulAction G M] (x : M) :
    isotropyGroup G x = MulAction.stabilizer G x :=
  (rfl)

@[simp]
theorem mem_isotropyGroup_iff {G M : Type*} [Group G] [MulAction G M] {x : M} {g : G} :
    g ∈ isotropyGroup G x ↔ g • x = x :=
  MulAction.mem_stabilizer_iff

/-- The stabilizer of a continuous Lie group action on a `T₁` manifold is an embedded Lie
subgroup (`def:7`). -/
theorem isEmbeddedLieSubgroup_isotropy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {M : Type*} [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]
    (x : M) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := I) (isotropyGroup G x) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer I x

/-- The Lie subalgebra of the stabilizer subgroup equals the pullback of the infinitesimal isotropy
subalgebra (`def:7`). -/
theorem lieSubalgebra_isotropy_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [T2Space M] [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    (h₁ : I.IsInteriorPoint (1 : G)) (x : M) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (isotropyGroup G x) =
      ((TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁).toLieHom :=
  TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer h₁ x

/-- The stabilizer subgroup has discrete topology iff the infinitesimal isotropy vanishes
(`def:7`). -/
theorem discreteTopology_isotropy_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [T2Space M] [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
    (x : M) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    DiscreteTopology (isotropyGroup G x) ↔
      (TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
  TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot

end GroupOrbits

section OrbitFoliation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The translation foliation of a normed space by a finite-dimensional subspace (`prop:2`). -/
def submoduleFoliation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] {n : ℕ∞ω} (hn : 1 ≤ n) :
    TauCeti.Foliation 𝓘(ℝ, E) n E (Module.finrank ℝ S) :=
  TauCeti.Foliation.ofSubmodule S hn

theorem leaf_submoduleFoliation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] {n : ℕ∞ω} (hn : 1 ≤ n) (x : E) :
    (submoduleFoliation S hn).leaf x = {y | y - x ∈ S} :=
  TauCeti.Foliation.leaf_ofSubmodule S hn x

private theorem exists_infinitesimalAction_frame {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M]
    (a : TauCeti.InfinitesimalAction 𝔤 I' M) {k : ℕ}
    (hrank : ∀ x : M, Module.finrank ℝ (a.orbitTangent x) = k) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ Z : Fin k → 𝔤,
      TauCeti.IsDistributionFrameOn I' ∞ a.orbitTangent (fun i ↦ a (Z i)) U := by
  let b : Basis (Fin k) ℝ (a.orbitTangent x₀) :=
    (Module.finBasis ℝ (a.orbitTangent x₀)).reindex (finCongr (hrank x₀))
  have hZ : ∀ i : Fin k, ∃ Z : 𝔤, a Z x₀ = (b i).1 := fun i ↦
    (a.mem_orbitTangent_iff x₀).1 (b i).2
  choose Z hZeq using hZ
  let X : Fin k → Π x : M, TangentSpace I' x := fun i ↦ a (Z i)
  have hXcont : ∀ i, ContinuousAt (fun x ↦ TotalSpace.mk' E' x (X i x)) x₀ := fun i ↦
    ((a.contMDiff (Z i)).continuous).continuousAt
  let e := trivializationAt E' (TangentSpace I') x₀
  have hxe : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let A : M → (Fin k → ℝ) →L[ℝ] E' := TauCeti.IsSubbundleFrameOn.trivOperator ℝ E' X x₀
  have hA_inj : Function.Injective (A x₀) := by
    intro c c' hcc'
    have htriv : ∀ d, A x₀ d = (e ⟨x₀, ∑ i, d i • X i x₀⟩).2 :=
      TauCeti.IsSubbundleFrameOn.trivOperator_apply hxe
    rw [htriv c, htriv c'] at hcc'
    have heq := (e.continuousLinearEquivAt ℝ x₀ hxe).injective
      (by simpa [Trivialization.continuousLinearEquivAt_apply] using hcc')
    have hli : LinearIndependent ℝ (fun i ↦ X i x₀) := by
      have hb : (fun i ↦ X i x₀) = (a.orbitTangent x₀).subtype ∘ b := funext hZeq
      rw [hb]
      exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 hli
      (by simpa [Fintype.linearCombination_apply] using heq)
  obtain ⟨L, _, hLA⟩ :=
    (TauCeti.IsSubbundleFrameOn.continuousAt_trivOperator hXcont).exists_continuousAt_leftInverse
      (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hA_inj)
  have hnb : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet ∧ Function.LeftInverse (L y) (A y) :=
    Filter.Eventually.and (IsOpen.mem_nhds e.open_baseSet hxe) hLA
  obtain ⟨U, hUsub, hUopen, hx₀U⟩ := mem_nhds_iff.1 hnb
  have hli_at : ∀ y ∈ U, LinearIndependent ℝ (fun i ↦ X i y) := fun y hy ↦ by
    obtain ⟨hy_e, hy_linv⟩ := hUsub hy
    refine linearIndependent_iff_injective_fintypeLinearCombination.2 fun c c' hcc' ↦ ?_
    apply hy_linv.injective
    have htriv : ∀ d, A y d = (e ⟨y, ∑ i, d i • X i y⟩).2 :=
      TauCeti.IsSubbundleFrameOn.trivOperator_apply hy_e
    rw [htriv c, htriv c']
    simpa [Fintype.linearCombination_apply] using
      congrArg (fun v : TangentSpace I' y ↦ (e ⟨y, v⟩).2) hcc'
  refine ⟨U, hUopen, hx₀U, Z, fun i ↦ (a.contMDiff (Z i)).contMDiffOn,
    fun {y} hy ↦ hli_at y hy, fun {y} hy ↦ ?_⟩
  have hle : Submodule.span ℝ (Set.range (fun i ↦ X i y)) ≤ a.orbitTangent y :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact a.mem_orbitTangent y (Z i))
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i ↦ X i y))) =
      Module.finrank ℝ (a.orbitTangent y) := by
    rw [finrank_span_eq_card (hli_at y hy), Fintype.card_fin, hrank y]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- For any constant-rank infinitesimal action on a finite-dimensional manifold, the orbit
tangent distribution is `C^n` of rank `k` (`prop:2`) for `n ≤ ∞`. -/
theorem constantRankAction_isContMDiffDistribution {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M]
    (a : TauCeti.InfinitesimalAction 𝔤 I' M) {n : ℕ∞ω} (hn : n ≤ ∞) {k : ℕ}
    (hrank : ∀ x : M, Module.finrank ℝ (a.orbitTangent x) = k) :
    TauCeti.IsContMDiffDistribution I' n k a.orbitTangent :=
  TauCeti.isContMDiffDistribution_iff.2 fun x₀ ↦ by
    obtain ⟨U, hUopen, hx₀U, Z, hframe⟩ := exists_infinitesimalAction_frame a hrank x₀
    exact ⟨U, hUopen, hx₀U, fun i ↦ a (Z i), hframe.of_le hn⟩

/-- For any constant-rank infinitesimal action on a finite-dimensional `C²` manifold, the
orbit tangent distribution is involutive (`prop:2`). -/
theorem constantRankAction_isInvolutiveDistribution {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 2 M]
    (a : TauCeti.InfinitesimalAction 𝔤 I' M) {k : ℕ}
    (hrank : ∀ x : M, Module.finrank ℝ (a.orbitTangent x) = k) :
    TauCeti.IsInvolutiveDistribution I' a.orbitTangent := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I' 1 M := IsManifold.of_le (n := 2) (by norm_num)
  refine TauCeti.isInvolutiveDistribution_iff.2 fun U hU V W hV hW hVD hWD x hx ↦ ?_
  obtain ⟨U₀, hU₀open, hxU₀, Z, hframe⟩ := exists_infinitesimalAction_frame a hrank x
  let X : Fin k → Π y : M, TangentSpace I' y := fun i ↦ a (Z i)
  have hnb : U ∩ U₀ ∈ 𝓝 x := (hU.inter hU₀open).mem_nhds ⟨hx, hxU₀⟩
  obtain ⟨c, hc, hVc⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) (hU₀open.mem_nhds hxU₀)
    ((hV x hx).mdifferentiableAt (hU.mem_nhds hx))
    (Filter.eventually_of_mem hnb fun y hy ↦ hVD y hy.1)
  obtain ⟨d, hd, hWd⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) (hU₀open.mem_nhds hxU₀)
    ((hW x hx).mdifferentiableAt (hU.mem_nhds hx))
    (Filter.eventually_of_mem hnb fun y hy ↦ hWD y hy.1)
  have hsum (f : Fin k → M → ℝ) (y : M) : (∑ i, f i • X i) y = ∑ i, f i y • X i y :=
    Finset.sum_apply (M := TangentSpace I') y Finset.univ (fun i ↦ f i • X i)
  have hV' : V =ᶠ[𝓝 x] ∑ i, c i • X i := hVc.mono fun y hy ↦ hy.trans (hsum c y).symm
  have hW' : W =ᶠ[𝓝 x] ∑ j, d j • X j := hWd.mono fun y hy ↦ hy.trans (hsum d y).symm
  rw [hV'.mlieBracket_vectorField_eq hW']
  refine TauCeti.mlieBracket_sum_smul_mem
    (fun i _ ↦ (a.contMDiff (Z i)).mdifferentiableAt (by simp))
    (fun i _ ↦ a.mem_orbitTangent x (Z i)) (fun i _ j _ ↦ ?_) (fun i _ ↦ hc i) (fun j _ ↦ hd j)
  have hbr : VectorField.mlieBracket I' (X i) (X j) x = -a ⁅Z i, Z j⁆ x :=
    neg_eq_iff_eq_neg.mp (congrFun (a.map_lie (Z i) (Z j)) x).symm
  rw [hbr]
  exact (a.orbitTangent x).neg_mem (a.mem_orbitTangent x ⁅Z i, Z j⁆)

/-- **Orbit foliation of a constant-rank infinitesimal action** (`prop:2`). -/
def infinitesimalActionOrbitFoliation {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {n : ℕ∞ω}
    (hn : 1 ≤ n) (hn_le : n ≤ ∞) [IsManifold I' 1 M] [IsManifold I' (n + 1) M]
    (a : TauCeti.InfinitesimalAction 𝔤 I' M) {k : ℕ}
    (hrank : ∀ x : M, Module.finrank ℝ (a.orbitTangent x) = k) :
    TauCeti.Foliation I' n M k where
  one_le := hn
  distribution := a.orbitTangent
  isContMDiffDistribution := constantRankAction_isContMDiffDistribution a hn_le hrank
  isInvolutiveDistribution := by
    have : IsManifold I' 2 M := IsManifold.of_le (n := n + 1)
      (by simpa [one_add_one_eq_two] using add_le_add_left hn 1)
    exact constantRankAction_isInvolutiveDistribution a hrank

@[simp]
theorem infinitesimalActionOrbitFoliation_distribution {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {n : ℕ∞ω}
    (hn : 1 ≤ n) (hn_le : n ≤ ∞) [IsManifold I' 1 M] [IsManifold I' (n + 1) M]
    (a : TauCeti.InfinitesimalAction 𝔤 I' M) {k : ℕ}
    (hrank : ∀ x : M, Module.finrank ℝ (a.orbitTangent x) = k) (x : M) :
    (infinitesimalActionOrbitFoliation hn hn_le a hrank).distribution x = a.orbitTangent x :=
  (rfl)

/-- **Orbit foliation of a smooth constant-rank Lie group action** (`prop:2`). -/
def actionOrbitFoliation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [IsManifold I' (∞ + 1) M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {k : ℕ}
    (hrank : ∀ x : M,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental I G I' M).orbitTangent x) = k) :
    TauCeti.Foliation I' ∞ M k :=
  infinitesimalActionOrbitFoliation (n := ∞) (by simp) le_rfl
    (TauCeti.InfinitesimalAction.fundamental I G I' M) hrank

@[simp]
theorem actionOrbitFoliation_distribution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [IsManifold I' (∞ + 1) M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {k : ℕ}
    (hrank : ∀ x : M,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental I G I' M).orbitTangent x) = k)
    (x : M) :
    (actionOrbitFoliation I G hrank).distribution x =
      (TauCeti.InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  rw [actionOrbitFoliation, infinitesimalActionOrbitFoliation_distribution]

/-- One-parameter subgroup orbits of a constant-rank Lie group action stay inside the leaves of
`actionOrbitFoliation` as well as inside `MulAction.orbit G x` (`prop:2`). -/
theorem mulInvariantExp_mem_leaf_actionOrbitFoliation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [BoundarylessManifold I G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [IsManifold I' (∞ + 1) M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {k : ℕ}
    (hrank : ∀ x : M,
      Module.finrank ℝ ((TauCeti.InfinitesimalAction.fundamental I G I' M).orbitTangent x) = k)
    (ξ : GroupLieAlgebra I G) (x : M) (t : ℝ) :
    mulInvariantExp (I := I) (t • ξ) • x ∈ (actionOrbitFoliation I G hrank).leaf x ∧
      mulInvariantExp (I := I) (t • ξ) • x ∈ MulAction.orbit G x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcurve := TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul (I' := I') ξ x
  have hcont : ContMDiff 𝓘(ℝ, ℝ) I' ∞ (fun s : ℝ ↦ mulInvariantExp (I := I) (s • ξ) • x) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I')).comp
      ((contMDiff_mulInvariantExp_smul (I := I) (G := G) ξ).prodMk contMDiff_const)
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_smul, mulInvariantExp_zero, one_smul]
    exact ⟨TauCeti.Foliation.mem_leaf_self _ x, MulAction.mem_orbit_self x⟩
  let a0 : ℝ := min 0 t
  let b0 : ℝ := max 0 t
  have hab : a0 < b0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [a0, b0, ht.le, ht]
    · exact absurd rfl ht0
    · simp [a0, b0, ht.le, ht]
  have hsame :
      (actionOrbitFoliation I G hrank).SameLeaf
        (mulInvariantExp (I := I) ((0 : ℝ) • ξ) • x)
        (mulInvariantExp (I := I) (t • ξ) • x) := by
    refine TauCeti.Foliation.sameLeaf_of_contMDiffOn_of_tangent
      (F := actionOrbitFoliation I G hrank)
      (a := a0) (b := b0) (s := 0) (t := t) (hcont.of_le (by simp)).contMDiffOn ?_
      ⟨min_le_left 0 t, le_max_left 0 t⟩ ⟨min_le_right 0 t, le_max_right 0 t⟩
    intro u hu
    have hvel : TauCeti.Manifold.curveVelocityWithin I'
        (fun s : ℝ ↦ mulInvariantExp (I := I) (s • ξ) • x) (Icc a0 b0) u =
        TauCeti.fundamentalVectorField I' ξ (mulInvariantExp (I := I) (u • ξ) • x) :=
      TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
        ((hcurve u).hasMFDerivWithinAt) (uniqueDiffOn_Icc hab u hu)
    rw [hvel, actionOrbitFoliation_distribution, ← TauCeti.InfinitesimalAction.fundamental_apply]
    exact (TauCeti.InfinitesimalAction.fundamental I G I' M).mem_orbitTangent _ ξ
  simp only [zero_smul, mulInvariantExp_zero, one_smul] at hsame
  exact ⟨TauCeti.Foliation.mem_leaf.2 hsame, MulAction.mem_orbit x _⟩

end OrbitFoliation

end FoliationsAndOrbits

end Papers.arxiv_2609_30976
