module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2607_24295.Defs
import Mathlib.LinearAlgebra.Dimension.Domain

/-!
# Preliminaries on Bilinear Adjoints, Rank-Metric Codes, Duality, and Supports

Linear-algebraic and coding-theoretic preliminaries for rank-metric codes over homomorphism
spaces, matrix spaces, and field extensions, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24295».isOrthonormalBasis_orthonormalBilinForm`,
  `Papers.«arxiv-2607.24295».isPerfPair_orthonormalBilinForm`:
  standard orthonormal bilinear forms (`Module.Basis.orthonormalBilinForm`) and orthonormal bases.
* `Papers.«arxiv-2607.24295».homAdjoint_comp`, `Papers.«arxiv-2607.24295».homAdjoint_homAdjoint`,
  `Papers.«arxiv-2607.24295».ker_homAdjoint`, `Papers.«arxiv-2607.24295».range_homAdjoint`,
  `Papers.«arxiv-2607.24295».rankWeight_homAdjoint`,
  `Papers.«arxiv-2607.24295».surjective_iff_injective_homAdjoint`,
  `Papers.«arxiv-2607.24295».injective_iff_surjective_homAdjoint`,
  `Papers.«arxiv-2607.24295».toMatrix_homAdjoint`:
  adjoint functoriality, kernel/image orthogonal duality, rank preservation, and transpose matrix.
* `Papers.«arxiv-2607.24295».rankDist_triangle`,
  `Papers.«arxiv-2607.24295».isRankLinearIsometry_arrowCongr`,
  `Papers.«arxiv-2607.24295».isRankLinearIsometry_comp_homAdjoint`,
  `Papers.«arxiv-2607.24295».AreEquivalentRankCodes.finrank_eq`,
  `Papers.«arxiv-2607.24295».AreEquivalentRankCodes.minRankDist_eq`:
  rank metric, linear rank isometries, and code equivalence invariants.
* `Papers.«arxiv-2607.24295».homBilinForm_eq_trace_mul_transpose`,
  `Papers.«arxiv-2607.24295».isPerfPair_homBilinForm`,
  `Papers.«arxiv-2607.24295».finrank_dualRankCode`,
  `Papers.«arxiv-2607.24295».dualRankCode_dualRankCode`,
  `Papers.«arxiv-2607.24295».map_toMatrix_dualRankCode`:
  trace bilinear form nondegeneracy, symmetry, and Delsarte matrix duality.
* `Papers.«arxiv-2607.24295».rank_vecToMatrix`, `Papers.«arxiv-2607.24295».prop_vec_to_mat`,
  `Papers.«arxiv-2607.24295».vecCodeToMatrixCode_euclideanDual`:
  matrix expansion of vector rank-metric codes and Ravagnani's trace-dual formula.
* `Papers.«arxiv-2607.24295».colSupp_comp_le`,
  `Papers.«arxiv-2607.24295».colSupp_comp_eq_of_surjective`,
  `Papers.«arxiv-2607.24295».rowSupp_comp_le`,
  `Papers.«arxiv-2607.24295».rowSupp_comp_eq_of_injective`:
  column and row supports and their behaviour under composition.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Section 2 (`\label{thm:properties_adjoint}`,
  `\label{lem:adjoint_matrices}`, `\label{rk:isometries}`, `\label{eq: trace_prod}`,
  `\label{prop:vec_to_mat}`, `\label{rmk: diff dual}`, `\label{lem:supports_composition}`).
-/

public section

namespace Papers.arxiv_2607_24295

open LinearMap (BilinForm)
open Module Matrix TauCeti

/-! ### Section 2.1: Orthonormal bilinear forms and adjoints -/

section OrthonormalAndAdjoint

variable {F S U V : Type*} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

private theorem nondegenerate_of_isPerfPair (B : BilinForm F U) [B.IsPerfPair] :
    B.Nondegenerate := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B
  exact BilinForm.isPerfPair_iff_nondegenerate.mp inferInstance

/-- Any basis `b` is orthonormal with respect to `b.orthonormalBilinForm`. -/
theorem isOrthonormalBasis_orthonormalBilinForm {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι F U) : IsOrthonormalBasis b.orthonormalBilinForm b :=
  isOrthonormalBasis_iff.mpr fun i j ↦ b.orthonormalBilinForm_basis i j

/-- The Gram matrix of a bilinear form in a finite orthonormal basis is the identity matrix. -/
theorem IsOrthonormalBasis.toMatrix_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) :
    BilinForm.toMatrix b B = 1 := by
  rw [isOrthonormalBasis_iff] at hb; ext i j
  simp [BilinForm.toMatrix_apply, hb i j, Matrix.one_apply]

/-- A bilinear form admitting a finite orthonormal basis coincides with `b.orthonormalBilinForm`. -/
theorem IsOrthonormalBasis.eq_orthonormalBilinForm {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) :
    B = b.orthonormalBilinForm := by
  cases nonempty_fintype ι
  exact (BilinForm.toMatrix b).injective <|
    hb.toMatrix_eq_one.trans (isOrthonormalBasis_orthonormalBilinForm b).toMatrix_eq_one.symm

/-- Uniqueness characterization of `b.orthonormalBilinForm` via `IsOrthonormalBasis`. -/
theorem eq_orthonormalBilinForm_iff_isOrthonormalBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} :
    B = b.orthonormalBilinForm ↔ IsOrthonormalBasis B b :=
  ⟨fun h ↦ h ▸ isOrthonormalBasis_orthonormalBilinForm b,
    IsOrthonormalBasis.eq_orthonormalBilinForm⟩

/-- Any bilinear form admitting a finite orthonormal basis is symmetric. -/
theorem IsOrthonormalBasis.isSymm {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) : B.IsSymm := by
  exact hb.eq_orthonormalBilinForm ▸ ⟨fun u w ↦ b.isSymm_orthonormalBilinForm.eq u w⟩

/-- Any bilinear form admitting a finite orthonormal basis is a perfect pairing. -/
theorem IsOrthonormalBasis.isPerfPair {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) : B.IsPerfPair := by
  cases nonempty_fintype ι
  exact (BilinForm.isPerfPair_iff_isUnit_toMatrix b).mpr (hb.toMatrix_eq_one ▸ isUnit_one)

/-- Pairing on the right with `b i` extracts the `i`-th coordinate in an orthonormal basis. -/
theorem IsOrthonormalBasis.apply_right {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) (u : U) (i : ι) :
    B u (b i) = b.repr u i := by
  cases nonempty_fintype ι
  rw [hb.eq_orthonormalBilinForm, b.orthonormalBilinForm_apply]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Pairing on the left with `b i` extracts the `i`-th coordinate in an orthonormal basis. -/
theorem IsOrthonormalBasis.apply_left {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : BilinForm F U} {b : Module.Basis ι F U} (hb : IsOrthonormalBasis B b) (i : ι) (u : U) :
    B (b i) u = b.repr u i := by
  rw [hb.isSymm.eq, hb.apply_right]

/-- The standard bilinear form `b.orthonormalBilinForm` is a perfect pairing. -/
theorem isPerfPair_orthonormalBilinForm {ι : Type*} [Finite ι] (b : Module.Basis ι F U) :
    b.orthonormalBilinForm.IsPerfPair := by
  have _ : Module.Finite F U := Module.Finite.of_basis b
  have hflip : LinearMap.flip b.orthonormalBilinForm = b.orthonormalBilinForm :=
    (LinearMap.isSymm_iff_eq_flip.mp b.isSymm_orthonormalBilinForm).symm
  exact LinearMap.IsPerfPair.of_injective b.bijective_orthonormalBilinForm.injective
    (by rw [hflip]; exact b.bijective_orthonormalBilinForm.injective)

/-- The standard bilinear form `b.orthonormalBilinForm` is nondegenerate. -/
theorem nondegenerate_orthonormalBilinForm {ι : Type*} [Finite ι] (b : Module.Basis ι F U) :
    b.orthonormalBilinForm.Nondegenerate := by
  have := isPerfPair_orthonormalBilinForm b
  exact nondegenerate_of_isPerfPair b.orthonormalBilinForm

@[simp] theorem homAdjoint_id (B_U : BilinForm F U) [B_U.IsPerfPair] :
    homAdjoint B_U B_U LinearMap.id = LinearMap.id :=
  (eq_homAdjoint_iff.mpr fun _ _ ↦ rfl).symm

/-- Contravariant functoriality of `homAdjoint` under composition: `(f ∘ g)† = g† ∘ f†`. -/
theorem homAdjoint_comp (B_S : BilinForm F S) (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_S.IsPerfPair] [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) (g : S →ₗ[F] U) :
    homAdjoint B_S B_V (f ∘ₗ g) = homAdjoint B_S B_U g ∘ₗ homAdjoint B_U B_V f :=
  (eq_homAdjoint_iff.mpr fun s v ↦ by simp).symm

@[simp] theorem homAdjoint_flip_homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    homAdjoint B_V.flip B_U.flip (homAdjoint B_U B_V f) = f :=
  (eq_homAdjoint_iff.mpr fun v u ↦ apply_homAdjoint_right B_U B_V f u v).symm

/-- For symmetric perfect pairings `B_U` and `B_V`, taking the adjoint twice recovers `f`. -/
theorem homAdjoint_homAdjoint {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm) (f : U →ₗ[F] V) :
    homAdjoint B_V B_U (homAdjoint B_U B_V f) = f :=
  (eq_homAdjoint_iff.mpr fun v u ↦ by rw [hU.eq, apply_homAdjoint_right, hV.eq]).symm

theorem apply_homAdjoint_left {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm)
    (f : U →ₗ[F] V) (v : V) (u : U) : B_U (homAdjoint B_U B_V f v) u = B_V v (f u) := by
  rw [hU.eq, apply_homAdjoint_right, hV.eq]

theorem homAdjoint_bijective (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] : Function.Bijective (homAdjoint B_U B_V) :=
  ⟨Function.LeftInverse.injective (homAdjoint_flip_homAdjoint B_U B_V),
    Function.RightInverse.surjective (homAdjoint_flip_homAdjoint B_V.flip B_U.flip)⟩

@[simp] theorem homAdjoint_eq_zero_iff {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] {f : U →ₗ[F] V} : homAdjoint B_U B_V f = 0 ↔ f = 0 :=
  map_eq_zero_iff (homAdjoint B_U B_V) (homAdjoint_bijective B_U B_V).injective

/-- General kernel formula `ker(f†) = orthCompl B_V.flip (im f)` without symmetry assumptions. -/
theorem ker_homAdjoint_flip (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    LinearMap.ker (homAdjoint B_U B_V f) = orthCompl B_V.flip (LinearMap.range f) := by
  ext v; simp only [LinearMap.mem_ker, mem_orthCompl_iff, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun hv u ↦ ?_, fun hv ↦ B_U.flip.toPerfPair.injective ?_⟩
  · change B_V (f u) v = 0; rw [← apply_homAdjoint_right B_U B_V, hv, map_zero]
  · ext u; simpa [apply_homAdjoint_right] using hv u

/-- Kernel of the adjoint equals `(im f)^⊥` when `B_V` is symmetric. -/
theorem ker_homAdjoint {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hV : B_V.IsSymm) (f : U →ₗ[F] V) :
    LinearMap.ker (homAdjoint B_U B_V f) = orthCompl B_V (LinearMap.range f) := by
  rw [ker_homAdjoint_flip]; ext v; simp only [mem_orthCompl_iff]
  exact forall₂_congr fun w _ ↦ by change B_V w v = 0 ↔ B_V v w = 0; rw [hV.eq w v]

theorem orthCompl_antitone (B_U : BilinForm F U) {W₁ W₂ : Submodule F U} (h : W₁ ≤ W₂) :
    orthCompl B_U W₂ ≤ orthCompl B_U W₁ := by
  rw [orthCompl_def, orthCompl_def]; exact BilinForm.orthogonal_le h

@[simp] theorem orthCompl_bot (B_U : BilinForm F U) : orthCompl B_U ⊥ = ⊤ := by
  rw [orthCompl_def, BilinForm.orthogonal_bot]

@[simp] theorem orthCompl_top (B_U : BilinForm F U) [B_U.IsPerfPair] : orthCompl B_U ⊤ = ⊥ := by
  rw [orthCompl_def, BilinForm.orthogonal_top_eq_bot (nondegenerate_of_isPerfPair B_U.flip)]

/-- Dimension of the orthogonal complement: `dim_F(W^⊥) = dim_F(U) - dim_F(W)`. -/
theorem finrank_orthCompl (B_U : BilinForm F U) [B_U.IsPerfPair] (W : Submodule F U) :
    Module.finrank F (orthCompl B_U W) = Module.finrank F U - Module.finrank F W := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  rw [orthCompl_def]; exact BilinForm.finrank_orthogonal (nondegenerate_of_isPerfPair B_U.flip) W

/-- Double orthogonal complement identity `(W^⊥)^⊥ = W` for a symmetric perfect pairing. -/
theorem orthCompl_orthCompl {B_U : BilinForm F U} [B_U.IsPerfPair] (hU : B_U.IsSymm)
    (W : Submodule F U) : orthCompl B_U (orthCompl B_U W) = W := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  rw [orthCompl_eq_orthogonal hU, orthCompl_eq_orthogonal hU]
  exact BilinForm.orthogonal_orthogonal (nondegenerate_of_isPerfPair B_U) hU.isRefl W

/-- General image formula `im(f†) = orthCompl B_U.flip (ker f)` without symmetry assumptions. -/
theorem range_homAdjoint_flip (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    LinearMap.range (homAdjoint B_U B_V f) = orthCompl B_U.flip (LinearMap.ker f) := by
  ext u
  rw [homAdjoint_def, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator, LinearEquiv.coe_toLinearMap,
    mem_orthCompl_iff]
  refine ⟨?_, fun hu ↦ ⟨B_U.flip.toPerfPair u, fun w hw ↦ hu w hw,
    B_U.flip.toPerfPair.symm_apply_apply u⟩⟩
  rintro ⟨φ, hφ, rfl⟩ w hw
  change (B_U.flip (B_U.flip.toPerfPair.symm φ)) w = 0
  rw [LinearMap.apply_symm_toPerfPair_self]; exact hφ w hw

/-- Image of the adjoint equals `(ker f)^⊥` when `B_U` is symmetric. -/
theorem range_homAdjoint {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (f : U →ₗ[F] V) :
    LinearMap.range (homAdjoint B_U B_V f) = orthCompl B_U (LinearMap.ker f) := by
  rw [range_homAdjoint_flip]; ext u; simp only [mem_orthCompl_iff]
  exact forall₂_congr fun w _ ↦ by change B_U w u = 0 ↔ B_U u w = 0; rw [hU.eq w u]

/-- The adjoint of a linear map has the same rank weight as the map itself: `rk(f†) = rk(f)`. -/
@[simp]
theorem rankWeight_homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    rankWeight (homAdjoint B_U B_V f) = rankWeight f := by
  rw [rankWeight_def, rankWeight_def, homAdjoint_def, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq,
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- `f` is surjective if and only if its adjoint `f†` is injective. -/
theorem surjective_iff_injective_homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    Function.Surjective f ↔ Function.Injective (homAdjoint B_U B_V f) := by
  rw [homAdjoint_def]
  change Function.Surjective f ↔
    Function.Injective (B_U.flip.toPerfPair.symm ∘ f.dualMap ∘ B_V.flip.toPerfPair)
  rw [EquivLike.comp_injective, EquivLike.injective_comp, LinearMap.dualMap_injective_iff]

/-- `f` is injective if and only if its adjoint `f†` is surjective. -/
theorem injective_iff_surjective_homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    Function.Injective f ↔ Function.Surjective (homAdjoint B_U B_V f) := by
  rw [homAdjoint_def]
  change Function.Injective f ↔
    Function.Surjective (B_U.flip.toPerfPair.symm ∘ f.dualMap ∘ B_V.flip.toPerfPair)
  rw [EquivLike.comp_surjective, EquivLike.surjective_comp, LinearMap.dualMap_surjective_iff]

/-- In finite orthonormal bases `bU` and `bV`, the matrix of `f†` is the transpose of the matrix
of `f`. -/
theorem toMatrix_homAdjoint {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    {bU : Module.Basis ν F U} {bV : Module.Basis μ F V}
    (hbU : IsOrthonormalBasis B_U bU) (hbV : IsOrthonormalBasis B_V bV) (f : U →ₗ[F] V) :
    LinearMap.toMatrix bV bU (homAdjoint B_U B_V f) = (LinearMap.toMatrix bU bV f)ᵀ := by
  ext j i
  rw [LinearMap.toMatrix_apply, ← hbU.apply_left, apply_homAdjoint_right, hbV.apply_right,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]

end OrthonormalAndAdjoint

/-! ### Section 2.2.1: Rank metric, code equivalence, and trace duality -/

section RankMetricAndDuality

variable {F S U V U' V' : Type*} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V']

@[simp] theorem rankWeight_zero : rankWeight (0 : U →ₗ[F] V) = 0 := by
  rw [rankWeight_def, LinearMap.range_zero, finrank_bot]

@[simp] theorem rankWeight_eq_zero_iff [FiniteDimensional F U] {f : U →ₗ[F] V} :
    rankWeight f = 0 ↔ f = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem rankWeight_pos_iff [FiniteDimensional F U] {f : U →ₗ[F] V} : 0 < rankWeight f ↔ f ≠ 0 :=
  Nat.pos_iff_ne_zero.trans rankWeight_eq_zero_iff.not

@[simp] theorem rankWeight_neg (f : U →ₗ[F] V) : rankWeight (-f) = rankWeight f := by
  rw [rankWeight_def, rankWeight_def, LinearMap.range_neg]

theorem rankWeight_le_finrank_left [FiniteDimensional F U] (f : U →ₗ[F] V) :
    rankWeight f ≤ Module.finrank F U := by rw [rankWeight_def]; exact LinearMap.finrank_range_le f

theorem rankWeight_le_finrank_right [FiniteDimensional F V] (f : U →ₗ[F] V) :
    rankWeight f ≤ Module.finrank F V := by
  rw [rankWeight_def]; exact Submodule.finrank_le (LinearMap.range f)

theorem rankWeight_comp_le_left [FiniteDimensional F U] (f : U →ₗ[F] V) (g : S →ₗ[F] U) :
    rankWeight (f ∘ₗ g) ≤ rankWeight f := by
  rw [rankWeight_def, rankWeight_def]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range g f)

theorem rankWeight_comp_le_right [FiniteDimensional F S] (f : U →ₗ[F] V) (g : S →ₗ[F] U) :
    rankWeight (f ∘ₗ g) ≤ rankWeight g := by
  rw [rankWeight_def, rankWeight_def, LinearMap.range_comp]
  exact Submodule.finrank_map_le f (LinearMap.range g)

/-- Subadditivity of rank weight: `w_R(f + g) ≤ w_R(f) + w_R(g)`. -/
theorem rankWeight_add_le [FiniteDimensional F U] (f g : U →ₗ[F] V) :
    rankWeight (f + g) ≤ rankWeight f + rankWeight g := by
  rw [rankWeight_def, rankWeight_def, rankWeight_def]
  exact (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range f) (LinearMap.range g))

@[simp] theorem rankDist_self (f : U →ₗ[F] V) : rankDist f f = 0 := by
  rw [rankDist_def, sub_self, rankWeight_zero]

theorem rankDist_eq_zero_iff [FiniteDimensional F U] {f g : U →ₗ[F] V} :
    rankDist f g = 0 ↔ f = g := by rw [rankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- Symmetry of the rank distance: `d_R(f, g) = d_R(g, f)`. -/
theorem rankDist_comm (f g : U →ₗ[F] V) : rankDist f g = rankDist g f := by
  rw [rankDist_def, rankDist_def, ← neg_sub g f, rankWeight_neg]

/-- Triangle inequality for the rank distance: `d_R(f, h) ≤ d_R(f, g) + d_R(g, h)`. -/
theorem rankDist_triangle [FiniteDimensional F U] (f g h : U →ₗ[F] V) :
    rankDist f h ≤ rankDist f g + rankDist g h := by
  rw [rankDist_def, rankDist_def, rankDist_def, ← sub_add_sub_cancel f g h]
  exact rankWeight_add_le (f - g) (g - h)

@[simp] theorem minRankDist_bot : minRankDist (⊥ : RankMetricCode F U V) = 0 := by
  have h : {w : ℕ | ∃ f ∈ (⊥ : RankMetricCode F U V), f ≠ 0 ∧ rankWeight f = w} = ∅ := by
    ext w; simp
  rw [minRankDist_def, h, Nat.sInf_empty]

/-- Every nonzero codeword of `C` has rank weight at least `minRankDist C`. -/
theorem minRankDist_le_rankWeight {C : RankMetricCode F U V} {f : U →ₗ[F] V}
    (hfC : f ∈ C) (hf0 : f ≠ 0) : minRankDist C ≤ rankWeight f := by
  rw [minRankDist_def]; exact Nat.sInf_le ⟨f, hfC, hf0, rfl⟩

/-- Any nonzero rank-metric code `C ≠ ⊥` contains a nonzero codeword attaining `minRankDist C`. -/
theorem exists_mem_minRankDist {C : RankMetricCode F U V} (hC : C ≠ ⊥) :
    ∃ f ∈ C, f ≠ 0 ∧ rankWeight f = minRankDist C := by
  obtain ⟨f₀, hf₀C, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hne : {w : ℕ | ∃ f ∈ C, f ≠ 0 ∧ rankWeight f = w}.Nonempty :=
    ⟨rankWeight f₀, f₀, hf₀C, hf₀, rfl⟩
  have hmem := Nat.sInf_mem hne
  rwa [← minRankDist_def, Set.mem_ofPred] at hmem

/-- Lower-bound characterization of `minRankDist C` for a nonzero code `C ≠ ⊥`. -/
theorem le_minRankDist_iff {C : RankMetricCode F U V} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDist C ↔ ∀ f ∈ C, f ≠ 0 → d ≤ rankWeight f := by
  refine ⟨fun hd f hfC hf0 ↦ hd.trans (minRankDist_le_rankWeight hfC hf0), fun h ↦ ?_⟩
  obtain ⟨f, hfC, hf0, hfw⟩ := exists_mem_minRankDist hC; exact hfw ▸ h f hfC hf0

theorem one_le_minRankDist [FiniteDimensional F U] {C : RankMetricCode F U V} (hC : C ≠ ⊥) :
    1 ≤ minRankDist C := (le_minRankDist_iff hC).mpr fun _ _ hf0 ↦ rankWeight_pos_iff.mpr hf0

theorem minRankDist_le_finrank_left [FiniteDimensional F U] {C : RankMetricCode F U V} :
    minRankDist C ≤ Module.finrank F U := by
  by_cases hC : C = ⊥; · simp [hC]
  obtain ⟨f, _, _, hfw⟩ := exists_mem_minRankDist hC; exact hfw ▸ rankWeight_le_finrank_left f

theorem minRankDist_le_finrank_right [FiniteDimensional F V] {C : RankMetricCode F U V} :
    minRankDist C ≤ Module.finrank F V := by
  by_cases hC : C = ⊥; · simp [hC]
  obtain ⟨f, _, _, hfw⟩ := exists_mem_minRankDist hC; exact hfw ▸ rankWeight_le_finrank_right f

/-- Every `F`-linear rank isometry on a finite-dimensional domain space is injective. -/
theorem IsRankLinearIsometry.injective [FiniteDimensional F U]
    {φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V')} (hφ : IsRankLinearIsometry φ) :
    Function.Injective φ := by
  rw [isRankLinearIsometry_iff] at hφ; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf; rw [LinearMap.mem_ker] at hf
  have hw := hφ f; rw [hf, rankWeight_zero, eq_comm, rankWeight_eq_zero_iff] at hw; exact hw

@[simp] theorem rankWeight_comp_linearEquiv (f : U →ₗ[F] V) (α : U' ≃ₗ[F] U) :
    rankWeight (f ∘ₗ α.toLinearMap) = rankWeight f := by
  rw [rankWeight_def, rankWeight_def, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

@[simp] theorem rankWeight_linearEquiv_comp (β : V ≃ₗ[F] V') (f : U →ₗ[F] V) :
    rankWeight (β.toLinearMap ∘ₗ f) = rankWeight f := by
  rw [rankWeight_def, rankWeight_def, LinearMap.range_comp, β.finrank_map_eq]

/-- Composition `f ↦ β ∘ f ∘ α` with linear equivalences is an `F`-linear rank isometry. -/
theorem isRankLinearIsometry_arrowCongr (α : U' ≃ₗ[F] U) (β : V ≃ₗ[F] V') :
    IsRankLinearIsometry (LinearEquiv.arrowCongr α.symm β).toLinearMap := by
  rw [isRankLinearIsometry_iff]; intro f
  change rankWeight (β.toLinearMap ∘ₗ (f ∘ₗ α.toLinearMap)) = rankWeight f
  rw [rankWeight_linearEquiv_comp, rankWeight_comp_linearEquiv]

/-- Transposed composition `f ↦ α ∘ f† ∘ β` with linear equivalences is a rank isometry. -/
theorem isRankLinearIsometry_comp_homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (β : U' ≃ₗ[F] V) (α : U ≃ₗ[F] V') :
    IsRankLinearIsometry
      ((LinearEquiv.arrowCongr β.symm α).toLinearMap ∘ₗ homAdjoint B_U B_V) := by
  rw [isRankLinearIsometry_iff]; intro f
  rw [LinearMap.comp_apply,
    isRankLinearIsometry_iff.mp (isRankLinearIsometry_arrowCongr β α) (homAdjoint B_U B_V f),
    rankWeight_homAdjoint]

theorem AreLeftRightEquivalent.refl (C : RankMetricCode F U V) : AreLeftRightEquivalent C C := by
  rw [areLeftRightEquivalent_def]; refine ⟨LinearEquiv.refl F U, LinearEquiv.refl F V, ?_⟩
  have hid : (LinearEquiv.arrowCongr (LinearEquiv.refl F U).symm
      (LinearEquiv.refl F V)).toLinearMap =
      (LinearMap.id : (U →ₗ[F] V) →ₗ[F] (U →ₗ[F] V)) := by ext f u; rfl
  rw [hid, Submodule.map_id]

theorem AreLeftRightEquivalent.symm {C : RankMetricCode F U V} {D : RankMetricCode F U' V'}
    (h : AreLeftRightEquivalent C D) : AreLeftRightEquivalent D C := by
  rw [areLeftRightEquivalent_def] at h ⊢; rcases h with ⟨α, β, rfl⟩
  refine ⟨α.symm, β.symm, ?_⟩; rw [← Submodule.map_comp]
  have hcomp : (LinearEquiv.arrowCongr α.symm.symm β.symm).toLinearMap ∘ₗ
      (LinearEquiv.arrowCongr α.symm β).toLinearMap =
      (LinearMap.id : (U →ₗ[F] V) →ₗ[F] (U →ₗ[F] V)) := by ext f u; simp [LinearEquiv.arrowCongr]
  rw [hcomp, Submodule.map_id]

/-- Left-right equivalent rank-metric codes are equivalent rank-metric codes. -/
theorem AreLeftRightEquivalent.areEquivalentRankCodes {C : RankMetricCode F U V}
    {D : RankMetricCode F U' V'} (h : AreLeftRightEquivalent C D) :
    AreEquivalentRankCodes C D := by
  rw [areLeftRightEquivalent_def] at h; rw [areEquivalentRankCodes_def]
  rcases h with ⟨α, β, hCD⟩
  exact ⟨(LinearEquiv.arrowCongr α.symm β).toLinearMap, isRankLinearIsometry_arrowCongr α β, hCD⟩

/-- Equivalent rank-metric codes have the same `F`-dimension. -/
theorem AreEquivalentRankCodes.finrank_eq [FiniteDimensional F U]
    {C : RankMetricCode F U V} {D : RankMetricCode F U' V'} (h : AreEquivalentRankCodes C D) :
    Module.finrank F C = Module.finrank F D := by
  rw [areEquivalentRankCodes_def] at h; rcases h with ⟨φ, hφ, rfl⟩
  exact (C.equivMapOfInjective φ hφ.injective).finrank_eq

/-- Equivalent rank-metric codes have the same minimum rank distance. -/
theorem AreEquivalentRankCodes.minRankDist_eq [FiniteDimensional F U]
    {C : RankMetricCode F U V} {D : RankMetricCode F U' V'} (h : AreEquivalentRankCodes C D) :
    minRankDist C = minRankDist D := by
  rw [areEquivalentRankCodes_def] at h; rcases h with ⟨φ, hφ, rfl⟩
  have hφw := isRankLinearIsometry_iff.mp hφ
  rw [minRankDist_def, minRankDist_def]; congr 1; ext w
  simp only [Set.mem_ofPred, Submodule.mem_map]
  refine ⟨fun ⟨f, hfC, hf0, hfw⟩ ↦
      ⟨φ f, ⟨f, hfC, rfl⟩, fun h0 ↦ hf0 (hφ.injective (h0.trans (map_zero φ).symm)),
        (hφw f).trans hfw⟩, ?_⟩
  rintro ⟨_, ⟨f, hfC, rfl⟩, hφf0, hfw⟩
  exact ⟨f, hfC, fun hf0 ↦ hφf0 (hf0 ▸ map_zero φ), (hφw f).symm.trans hfw⟩

/-- The matrix rank of `LinearMap.toMatrix bU bV f` equals `rankWeight f` independently of bases. -/
theorem toMatrix_rank_eq_rankWeight {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq ν]
    (bU : Module.Basis ν F U) (bV : Module.Basis μ F V) (f : U →ₗ[F] V) :
    (LinearMap.toMatrix bU bV f).rank = rankWeight f := by
  rw [Matrix.rank_eq_finrank_range_toLin _ bV bU, Matrix.toLin_toMatrix, rankWeight_def]

/-- In finite orthonormal bases `bU` and `bV`, `homBilinForm B_U B_V f g` equals `Tr(F Gᵀ)`. -/
theorem homBilinForm_eq_trace_mul_transpose {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    {bU : Module.Basis ν F U} {bV : Module.Basis μ F V}
    (hbU : IsOrthonormalBasis B_U bU) (hbV : IsOrthonormalBasis B_V bV) (f g : U →ₗ[F] V) :
    homBilinForm B_U B_V f g =
      Matrix.trace (LinearMap.toMatrix bU bV f * (LinearMap.toMatrix bU bV g)ᵀ) := by
  rw [homBilinForm_apply, LinearMap.trace_eq_matrix_trace F bV, LinearMap.toMatrix_comp bV bU bV,
    toMatrix_homAdjoint hbU hbV]

private theorem trace_homAdjoint_end (B_V : BilinForm F V) [B_V.IsPerfPair] (h : V →ₗ[F] V) :
    LinearMap.trace F V (homAdjoint B_V B_V h) = LinearMap.trace F V h := by
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  have hconj : homAdjoint B_V B_V h = B_V.flip.toPerfPair.symm.conj h.dualMap := by
    ext v; simp [homAdjoint_def, LinearEquiv.conj_apply]
  rw [hconj, LinearMap.trace_conj']; exact LinearMap.trace_transpose' h

/-- When `B_U` and `B_V` are symmetric perfect pairings, `homBilinForm B_U B_V` is symmetric. -/
theorem isSymm_homBilinForm {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm) :
    (homBilinForm B_U B_V).IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  rw [homBilinForm_apply, ← trace_homAdjoint_end B_V (f ∘ₗ homAdjoint B_U B_V g),
    homAdjoint_comp B_V B_U B_V f (homAdjoint B_U B_V g), homAdjoint_homAdjoint hU hV g,
    ← homBilinForm_apply]

private theorem exists_trace_comp_ne_zero_left [FiniteDimensional F V] {f : U →ₗ[F] V}
    (hf : f ≠ 0) : ∃ h : V →ₗ[F] U, LinearMap.trace F V (f ∘ₗ h) ≠ 0 := by
  have hf' : ∃ u₀ : U, f u₀ ≠ 0 := by by_contra! h0; exact hf (LinearMap.ext h0)
  obtain ⟨u₀, hu₀⟩ := hf'
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F hu₀
  refine ⟨φ.smulRight u₀, ?_⟩
  have hcomp : f ∘ₗ φ.smulRight u₀ = φ.smulRight (f u₀) := by ext v; simp
  rw [hcomp, LinearMap.trace_smulRight, hφ]; exact one_ne_zero

instance instIsPerfPairHomBilinForm (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] : (homBilinForm B_U B_V).IsPerfPair := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; by_contra hf0
    obtain ⟨h, hh⟩ := exists_trace_comp_ne_zero_left hf0
    obtain ⟨g, rfl⟩ := (homAdjoint_bijective B_U B_V).surjective h
    exact hh (by simpa [homBilinForm_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp hf) g)
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro g hg; by_contra hg0
    obtain ⟨f, hf⟩ := exists_trace_comp_ne_zero_left
      ((homAdjoint_eq_zero_iff (B_U := B_U) (B_V := B_V)).not.mpr hg0)
    rw [LinearMap.trace_comp_comm'] at hf
    exact hf (by simpa [homBilinForm_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp hg) f)

/-- The trace bilinear form `homBilinForm B_U B_V` on `U →ₗ[F] V` is a perfect pairing. -/
theorem isPerfPair_homBilinForm (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] : (homBilinForm B_U B_V).IsPerfPair := inferInstance

/-- Dimension of `U →ₗ[F] V` equals `dim_F(U) * dim_F(V)` for finite-dimensional spaces. -/
theorem finrank_hom [FiniteDimensional F U] [FiniteDimensional F V] :
    Module.finrank F (U →ₗ[F] V) = Module.finrank F U * Module.finrank F V := by
  classical
  let bU := Basis.ofVectorSpace F U; let bV := Basis.ofVectorSpace F V
  rw [(LinearMap.toMatrix bU bV).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one,
    ← Module.finrank_eq_card_basis bV, ← Module.finrank_eq_card_basis bU, mul_comm]

/-- Dimension of the dual rank-metric code: `dim_F(C^⊥) = dim_F(U) * dim_F(V) - dim_F(C)`. -/
theorem finrank_dualRankCode (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) :
    Module.finrank F (dualRankCode B_U B_V C) =
      Module.finrank F U * Module.finrank F V - Module.finrank F C := by
  have : IsReflexive F U := Module.IsReflexive.of_isPerfPair B_U
  have : IsReflexive F V := Module.IsReflexive.of_isPerfPair B_V
  rw [dualRankCode_def, finrank_orthCompl, finrank_hom]

/-- Double dual identity `(C^⊥)^⊥ = C` for symmetric perfect pairings `B_U` and `B_V`. -/
theorem dualRankCode_dualRankCode {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (hV : B_V.IsSymm)
    (C : RankMetricCode F U V) :
    dualRankCode B_U B_V (dualRankCode B_U B_V C) = C := by
  rw [dualRankCode_def, dualRankCode_def]
  exact orthCompl_orthCompl (isSymm_homBilinForm hU hV) C

/-- Under `LinearMap.toMatrix bU bV` for finite orthonormal bases, `dualRankCode` corresponds to
Delsarte's `matrixDualCode`. -/
theorem map_toMatrix_dualRankCode {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    {bU : Module.Basis ν F U} {bV : Module.Basis μ F V}
    (hbU : IsOrthonormalBasis B_U bU) (hbV : IsOrthonormalBasis B_V bV)
    (C : RankMetricCode F U V) :
    (dualRankCode B_U B_V C).map (LinearMap.toMatrix bU bV).toLinearMap =
      matrixDualCode (C.map (LinearMap.toMatrix bU bV).toLinearMap) := by
  ext H; obtain ⟨h, rfl⟩ := (LinearMap.toMatrix bU bV).surjective H
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_dualRankCode_iff, mem_matrixDualCode_iff, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun f _ ↦ by
    rw [← homBilinForm_apply, homBilinForm_eq_trace_mul_transpose hbU hbV]

end RankMetricAndDuality

/-! ### Section 2.2.1: Vector rank-metric codes and Ravagnani trace duality -/

section VectorRankCodes

variable {F K ι μ : Type*} [Field F] [Field K] [Algebra F K]

/-- Matrix expansion `vecToMatrix Γ` along an `F`-basis `Γ` of `K` is injective. -/
theorem vecToMatrix_injective (Γ : Module.Basis μ F K) :
    Function.Injective (vecToMatrix Γ : (ι → K) →ₗ[F] Matrix μ ι F) := by
  intro x y hxy; ext j; apply Γ.repr.injective; ext i
  simpa only [vecToMatrix_apply] using congr_fun (congr_fun hxy i) j

private theorem vecToMatrix_surjective [Finite μ] (Γ : Module.Basis μ F K) :
    Function.Surjective (vecToMatrix Γ : (ι → K) →ₗ[F] Matrix μ ι F) := by
  cases nonempty_fintype μ
  intro M; refine ⟨fun j ↦ Γ.equivFun.symm (fun i ↦ M i j), ?_⟩
  ext i j; rw [vecToMatrix_apply, ← Module.Basis.equivFun_apply]
  exact congr_fun (Γ.equivFun.apply_symm_apply (fun k ↦ M k j)) i

/-- The matrix rank of `vecToMatrix Γ c` equals the vector rank weight `vecRankWeight F c`. -/
theorem rank_vecToMatrix [Finite μ] [Fintype ι] (Γ : Module.Basis μ F K) (c : ι → K) :
    (vecToMatrix Γ c).rank = vecRankWeight F c := by
  cases nonempty_fintype μ
  rw [Matrix.rank_eq_finrank_span_cols, vecRankWeight_def]
  have hcol : (vecToMatrix Γ c).col = Γ.equivFun ∘ c := by
    ext j i; simp [Matrix.col_apply, vecToMatrix_apply, Module.Basis.equivFun_apply]
  rw [hcol, Set.range_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span,
    Γ.equivFun.finrank_map_eq]

/-- Matrix expansion of a `K`-linear vector rank-metric code `C` along a finite `F`-basis `Γ` of
`K` has `F`-dimension `[K : F] * dim_K(C)`. -/
theorem prop_vec_to_mat [Finite μ] (Γ : Module.Basis μ F K) (C : LinearCode K ι) :
    Module.finrank F (vecCodeToMatrixCode Γ (C.restrictScalars F)) =
      Module.finrank F K * Module.finrank K C := by
  have : FiniteDimensional F K := Γ.finiteDimensional_of_finite
  have heq :=
    ((C.restrictScalars F).equivMapOfInjective (vecToMatrix Γ) (vecToMatrix_injective Γ)).finrank_eq
  rw [vecCodeToMatrixCode_def, heq.symm]
  change Module.finrank F C = Module.finrank F K * Module.finrank K C
  exact (Module.IsTorsionFree.finrank_mul_finrank F K C).symm

/-- The minimum matrix rank of `vecCodeToMatrixCode Γ (C.restrictScalars F)` coincides with
`vecMinRankDist F C`. -/
theorem minMatrixRank_vecCodeToMatrixCode [Finite μ] [Fintype ι]
    (Γ : Module.Basis μ F K) (C : LinearCode K ι) :
    sInf {w : ℕ | ∃ M ∈ vecCodeToMatrixCode Γ (C.restrictScalars F), M ≠ 0 ∧ M.rank = w} =
      vecMinRankDist F C := by
  rw [vecMinRankDist_def]; congr 1; ext w
  simp only [Set.mem_ofPred, mem_vecCodeToMatrixCode_iff, Submodule.restrictScalars_mem]
  refine ⟨?_, fun ⟨c, hcC, hc0, hcw⟩ ↦
      ⟨vecToMatrix Γ c, ⟨c, hcC, rfl⟩,
        (map_ne_zero_iff (vecToMatrix Γ) (vecToMatrix_injective Γ)).mpr hc0,
        (rank_vecToMatrix Γ c).trans hcw⟩⟩
  rintro ⟨_, ⟨c, hcC, rfl⟩, hMc, hMw⟩
  exact ⟨c, hcC, (map_ne_zero_iff (vecToMatrix Γ) (vecToMatrix_injective Γ)).mp hMc,
    (rank_vecToMatrix Γ c).symm.trans hMw⟩

private theorem trace_vecToMatrix_mul_transpose_eq_trace_dotProduct [Fintype μ] [Fintype ι]
    [DecidableEq μ] {Γ Γ' : Module.Basis μ F K}
    (hdual : ∀ i j : μ, Algebra.trace F K (Γ i * Γ' j) = if i = j then 1 else 0)
    (x c : ι → K) :
    Matrix.trace (vecToMatrix Γ x * (vecToMatrix Γ' c)ᵀ) = Algebra.trace F K (x ⬝ᵥ c) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecToMatrix_apply, dotProduct, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← Γ.sum_repr (x k), ← Γ'.sum_repr (c k)]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    hdual]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Ravagnani's trace-dual correspondence: if `Γ` and `Γ'` are `F`-bases of `K` dual with respect
to `Algebra.trace F K`, then the `Γ`-matrix expansion of `C^⊥` equals the Delsarte matrix dual of
the `Γ'`-matrix expansion of `C`. -/
theorem vecCodeToMatrixCode_euclideanDual [Fintype μ] [Fintype ι] [DecidableEq μ]
    {Γ Γ' : Module.Basis μ F K}
    (hdual : ∀ i j : μ, Algebra.trace F K (Γ i * Γ' j) = if i = j then 1 else 0)
    (C : LinearCode K ι) :
    vecCodeToMatrixCode Γ ((Submodule.euclideanDual C).restrictScalars F) =
      matrixDualCode (vecCodeToMatrixCode Γ' (C.restrictScalars F)) := by
  ext H; obtain ⟨x, rfl⟩ := vecToMatrix_surjective Γ H
  simp only [mem_vecCodeToMatrixCode_iff, Submodule.restrictScalars_mem,
    (vecToMatrix_injective Γ).eq_iff, exists_eq_right, Submodule.mem_euclideanDual',
    mem_matrixDualCode_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hx c hcC ↦ ?_, fun hx c hcC ↦ ?_⟩
  · rw [trace_vecToMatrix_mul_transpose_eq_trace_dotProduct hdual, hx c hcC, map_zero]
  · by_contra hxc
    have ⟨i₀⟩ : Nonempty μ := Γ.index_nonempty
    let z : K := Γ i₀ * Γ' i₀ * (x ⬝ᵥ c)⁻¹
    have htr := hx (z • c) (C.smul_mem z hcC)
    have hzc : z * (x ⬝ᵥ c) = Γ i₀ * Γ' i₀ := by
      dsimp [z]; rw [mul_assoc, inv_mul_cancel₀ hxc, mul_one]
    rw [trace_vecToMatrix_mul_transpose_eq_trace_dotProduct hdual, dotProduct_smul, smul_eq_mul,
      hzc, hdual i₀ i₀] at htr
    simp at htr

end VectorRankCodes

/-! ### Section 2.2.2: Column and row supports and composition -/

section Supports

variable {F S U V : Type*} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

@[simp] theorem finrank_colSupp (f : U →ₗ[F] V) : Module.finrank F (colSupp f) = rankWeight f := by
  rw [colSupp_def, rankWeight_def]

/-- For a symmetric perfect pairing `B_U`, the row support of `f` equals `(ker f)^⊥`. -/
theorem rowSupp_eq_orthCompl_ker {B_U : BilinForm F U} (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (hU : B_U.IsSymm) (f : U →ₗ[F] V) :
    rowSupp B_U B_V f = orthCompl B_U (LinearMap.ker f) := by
  rw [rowSupp_def, range_homAdjoint hU f]

@[simp] theorem finrank_rowSupp (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    Module.finrank F (rowSupp B_U B_V f) = rankWeight f := by
  rw [rowSupp_def, ← rankWeight_def, rankWeight_homAdjoint]

/-- Column support under composition: `colsupp(f ∘ g) ≤ colsupp(f)`. -/
theorem colSupp_comp_le (f : U →ₗ[F] V) (g : S →ₗ[F] U) : colSupp (f ∘ₗ g) ≤ colSupp f := by
  rw [colSupp_def, colSupp_def]; exact LinearMap.range_comp_le_range g f

/-- Column support is preserved under right-composition with a surjective map `g`. -/
theorem colSupp_comp_eq_of_surjective (f : U →ₗ[F] V) {g : S →ₗ[F] U}
    (hg : Function.Surjective g) : colSupp (f ∘ₗ g) = colSupp f := by
  rw [colSupp_def, colSupp_def, LinearMap.range_comp, LinearMap.range_eq_top.mpr hg,
    Submodule.map_top]

/-- Row support under composition: `rowsupp(f ∘ g) ≤ rowsupp(g)`. -/
theorem rowSupp_comp_le (B_S : BilinForm F S) (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_S.IsPerfPair] [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) (g : S →ₗ[F] U) :
    rowSupp B_S B_V (f ∘ₗ g) ≤ rowSupp B_S B_U g := by
  rw [rowSupp_def, rowSupp_def, homAdjoint_comp B_S B_U B_V f g]
  exact LinearMap.range_comp_le_range _ _

/-- Row support is preserved under left-composition with an injective map `f`. -/
theorem rowSupp_comp_eq_of_injective (B_S : BilinForm F S) (B_U : BilinForm F U)
    (B_V : BilinForm F V) [B_S.IsPerfPair] [B_U.IsPerfPair] [B_V.IsPerfPair]
    {f : U →ₗ[F] V} (hf : Function.Injective f) (g : S →ₗ[F] U) :
    rowSupp B_S B_V (f ∘ₗ g) = rowSupp B_S B_U g := by
  rw [rowSupp_def, rowSupp_def, homAdjoint_comp B_S B_U B_V f g, ← colSupp_def, ← colSupp_def]
  exact colSupp_comp_eq_of_surjective _ ((injective_iff_surjective_homAdjoint B_U B_V f).mp hf)

/-- Under `bV.equivFun`, the column support of `f` corresponds to the column space of its matrix. -/
theorem map_equivFun_colSupp {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq ν]
    (bU : Module.Basis ν F U) (bV : Module.Basis μ F V) (f : U →ₗ[F] V) :
    (colSupp f).map bV.equivFun.toLinearMap =
      Submodule.span F (Set.range (LinearMap.toMatrix bU bV f).col) := by
  cases nonempty_fintype μ
  rw [colSupp_def, ← Submodule.map_top f, ← bU.span_eq, Submodule.map_span, Submodule.map_span]
  have hcol : (LinearMap.toMatrix bU bV f).col = bV.equivFun ∘ f ∘ bU := by
    ext j i; simp [Matrix.col_apply, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
  rw [hcol, Set.range_comp, Set.range_comp]; rfl

/-- Under `bU.equivFun` for finite orthonormal bases `bU` and `bV`, the row support of `f`
corresponds to the row space of its matrix. -/
theorem map_equivFun_rowSupp {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    {B_U : BilinForm F U} {B_V : BilinForm F V} [B_U.IsPerfPair] [B_V.IsPerfPair]
    {bU : Module.Basis ν F U} {bV : Module.Basis μ F V}
    (hbU : IsOrthonormalBasis B_U bU) (hbV : IsOrthonormalBasis B_V bV) (f : U →ₗ[F] V) :
    (rowSupp B_U B_V f).map bU.equivFun.toLinearMap =
      Submodule.span F (Set.range (LinearMap.toMatrix bU bV f).row) := by
  cases nonempty_fintype μ
  rw [rowSupp_def, ← colSupp_def, map_equivFun_colSupp bV bU (homAdjoint B_U B_V f),
    toMatrix_homAdjoint hbU hbV]; rfl

end Supports

end Papers.arxiv_2607_24295
