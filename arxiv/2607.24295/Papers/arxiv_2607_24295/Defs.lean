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

public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.SelfDual
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Core Definitions for Rank-Metric Codes, Supports, Puncturing, and Shortening

Foundational definitions and basic evaluation lemmas for rank-metric codes in homomorphism, matrix,
and extension-field vector representations, including bilinear adjoints, orthogonal complements,
trace duality, column and row supports, and rank puncturing and shortening (Sections 2 and 3).

## Main declarations

* `Papers.«arxiv-2607.24295».IsOrthonormalBasis`,
  `Papers.«arxiv-2607.24295».homAdjoint`, `Papers.«arxiv-2607.24295».orthCompl`:
  orthonormal basis predicates (paired with `Module.Basis.orthonormalBilinForm`), bilinear adjoints,
  and orthogonal complements.
* `Papers.«arxiv-2607.24295».rankWeight`, `Papers.«arxiv-2607.24295».rankDist`,
  `Papers.«arxiv-2607.24295».RankMetricCode`, `Papers.«arxiv-2607.24295».minRankDist`,
  `Papers.«arxiv-2607.24295».dualRankCode`, `Papers.«arxiv-2607.24295».colSupp`,
  `Papers.«arxiv-2607.24295».rowSupp`, `Papers.«arxiv-2607.24295».IsNondegenerateRankCode`:
  homomorphism rank-metric codes, equivalence, trace duality, and support subspaces.
* `Papers.«arxiv-2607.24295».vecRankWeight`, `Papers.«arxiv-2607.24295».vecMinRankDist`,
  `Papers.«arxiv-2607.24295».vecToMatrix`, `Papers.«arxiv-2607.24295».vecCodeToMatrixCode`,
  `Papers.«arxiv-2607.24295».vecRowSupp`:
  extension-field vector rank-metric codes and matrix expansion.
* `Papers.«arxiv-2607.24295».rankPuncture`, `Papers.«arxiv-2607.24295».subspacePuncture`,
  `Papers.«arxiv-2607.24295».rankShorten`, `Papers.«arxiv-2607.24295».subspaceShorten`,
  `Papers.«arxiv-2607.24295».matrixPuncture`, `Papers.«arxiv-2607.24295».matrixShorten`,
  `Papers.«arxiv-2607.24295».vecMatrixPuncture`, `Papers.«arxiv-2607.24295».vecMatrixShorten`:
  puncturing and shortening for homomorphism, matrix, and vector codes.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Sections 2--3 (`\label{def:rank-puncturing}`,
  `\label{not:inclusion}`, `\label{def:rank-shortening}`).
-/

public section

namespace Papers.arxiv_2607_24295

open LinearMap (BilinForm)
open Module Matrix TauCeti

/-! ### Section 2.1: Orthonormal bilinear forms, adjoints, and orthogonal complements -/

section BilinearAdjoint

variable {F U V : Type*} [Field F]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

/-- Predicate asserting that a basis `b` of `U` is orthonormal with respect to a bilinear form
`B`, i.e., `B (b i) (b j) = δ_{i,j}` for all indices `i, j`. -/
def IsOrthonormalBasis {ι : Type*} [DecidableEq ι] (B : BilinForm F U)
    (b : Module.Basis ι F U) : Prop :=
  ∀ i j : ι, B (b i) (b j) = if i = j then 1 else 0

theorem isOrthonormalBasis_def {ι : Type*} [DecidableEq ι] (B : BilinForm F U)
    (b : Module.Basis ι F U) :
    IsOrthonormalBasis B b = ∀ i j : ι, B (b i) (b j) = if i = j then 1 else 0 := by rfl

@[simp]
theorem isOrthonormalBasis_iff {ι : Type*} [DecidableEq ι] {B : BilinForm F U}
    {b : Module.Basis ι F U} :
    IsOrthonormalBasis B b ↔ ∀ i j : ι, B (b i) (b j) = if i = j then 1 else 0 := by rfl

/-- The adjoint linear map `f† : V →ₗ[F] U` of `f : U →ₗ[F] V` with respect to perfect pairings
`B_U` on `U` and `B_V` on `V`, characterized by `B_V (f u) v = B_U u (f† v)`. -/
noncomputable def homAdjoint (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] : (U →ₗ[F] V) →ₗ[F] (V →ₗ[F] U) where
  toFun f := B_U.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B_V.flip.toPerfPair.toLinearMap
  map_add' f g := by
    have h : (f + g).dualMap = f.dualMap + g.dualMap := by ext; simp
    ext v
    simp [h]
  map_smul' c f := by
    have h : (c • f).dualMap = c • f.dualMap := by ext; simp
    ext v
    simp [h]

theorem homAdjoint_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    homAdjoint B_U B_V f =
      B_U.flip.toPerfPair.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ B_V.flip.toPerfPair.toLinearMap := by
  rfl

/-- Defining adjunction identity `B_U u (homAdjoint B_U B_V f v) = B_V (f u) v`. -/
@[simp]
theorem apply_homAdjoint_right (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) (u : U) (v : V) :
    B_U u (homAdjoint B_U B_V f v) = B_V (f u) v := by
  change B_U.flip (B_U.flip.toPerfPair.symm (f.dualMap (B_V.flip.toPerfPair v))) u = B_V (f u) v
  simp

/-- Uniqueness characterization of `homAdjoint B_U B_V f` by `B_V (f u) v = B_U u (g v)`. -/
theorem eq_homAdjoint_iff {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] {g : V →ₗ[F] U} {f : U →ₗ[F] V} :
    g = homAdjoint B_U B_V f ↔ ∀ u v, B_V (f u) v = B_U u (g v) := by
  constructor
  · rintro rfl u v
    exact (apply_homAdjoint_right B_U B_V f u v).symm
  · intro h
    ext v
    apply B_U.flip.toPerfPair.injective
    ext u
    change B_U u (g v) = B_U u (homAdjoint B_U B_V f v)
    rw [apply_homAdjoint_right, h]

/-- Right orthogonal complement `W^⊥ = {u ∈ U | ∀ w ∈ W, B u w = 0}` of a submodule `W` with
respect to a bilinear form `B`. -/
def orthCompl (B : BilinForm F U) (W : Submodule F U) : Submodule F U :=
  B.flip.orthogonal W

theorem orthCompl_def (B : BilinForm F U) (W : Submodule F U) :
    orthCompl B W = B.flip.orthogonal W := by rfl

@[simp]
theorem mem_orthCompl_iff {B : BilinForm F U} {W : Submodule F U} {u : U} :
    u ∈ orthCompl B W ↔ ∀ w ∈ W, B u w = 0 := by
  simp [orthCompl, BilinForm.mem_orthogonal_iff]

theorem orthCompl_eq_orthogonal {B : BilinForm F U} (hB : B.IsSymm) (W : Submodule F U) :
    orthCompl B W = B.orthogonal W := by
  ext u
  simp only [mem_orthCompl_iff, BilinForm.mem_orthogonal_iff]
  exact forall₂_congr fun w _ ↦ by rw [hB.eq]

end BilinearAdjoint

/-! ### Section 2.2: Rank-metric codes, equivalence, trace duality, and supports -/

/-- An `F`-linear rank-metric code in `Hom(U, V)` is an `F`-linear subspace of `U →ₗ[F] V`. -/
abbrev RankMetricCode (F U V : Type*) [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] :=
  Submodule F (U →ₗ[F] V)

section RankMetricCodes

variable {F U V U' V' : Type*} [Field F]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U']
  [AddCommGroup V'] [Module F V']

/-- Rank weight `w_R(f) = dim_F(im f)` of an `F`-linear map `f : U →ₗ[F] V`. -/
noncomputable def rankWeight (f : U →ₗ[F] V) : ℕ :=
  Module.finrank F (LinearMap.range f)

theorem rankWeight_def (f : U →ₗ[F] V) :
    rankWeight f = Module.finrank F (LinearMap.range f) := by rfl

/-- Rank distance `d_R(f, g) = w_R(f - g)` between two `F`-linear maps `f, g : U →ₗ[F] V`. -/
noncomputable def rankDist (f g : U →ₗ[F] V) : ℕ :=
  rankWeight (f - g)

theorem rankDist_def (f g : U →ₗ[F] V) :
    rankDist f g = rankWeight (f - g) := by rfl

@[simp]
theorem rankDist_zero_right (f : U →ₗ[F] V) : rankDist f 0 = rankWeight f := by
  simp [rankDist]

/-- Minimum rank distance `d_R(C) = min_{f ∈ C \ {0}} w_R(f)` of a rank-metric code `C`. -/
noncomputable def minRankDist (C : RankMetricCode F U V) : ℕ :=
  sInf {w : ℕ | ∃ f ∈ C, f ≠ 0 ∧ rankWeight f = w}

theorem minRankDist_def (C : RankMetricCode F U V) :
    minRankDist C = sInf {w : ℕ | ∃ f ∈ C, f ≠ 0 ∧ rankWeight f = w} := by rfl

/-- Predicate that a linear map `φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V')` preserves rank weight. -/
def IsRankLinearIsometry (φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V')) : Prop :=
  ∀ f : U →ₗ[F] V, rankWeight (φ f) = rankWeight f

theorem isRankLinearIsometry_def (φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V')) :
    IsRankLinearIsometry φ = ∀ f : U →ₗ[F] V, rankWeight (φ f) = rankWeight f := by rfl

@[simp]
theorem isRankLinearIsometry_iff {φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V')} :
    IsRankLinearIsometry φ ↔ ∀ f : U →ₗ[F] V, rankWeight (φ f) = rankWeight f := by rfl

/-- Two rank-metric codes `C ⊆ Hom(U, V)` and `D ⊆ Hom(U', V')` are equivalent if an `F`-linear
rank isometry maps `C` onto `D`. -/
def AreEquivalentRankCodes (C : RankMetricCode F U V) (D : RankMetricCode F U' V') : Prop :=
  ∃ φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V'), IsRankLinearIsometry φ ∧ C.map φ = D

theorem areEquivalentRankCodes_def (C : RankMetricCode F U V) (D : RankMetricCode F U' V') :
    AreEquivalentRankCodes C D =
      ∃ φ : (U →ₗ[F] V) →ₗ[F] (U' →ₗ[F] V'), IsRankLinearIsometry φ ∧ C.map φ = D := by rfl

/-- Left-right equivalence of rank-metric codes `C ⊆ Hom(U, V)` and `D ⊆ Hom(U', V')` via linear
isomorphisms `α : U' ≃ₗ[F] U` and `β : V ≃ₗ[F] V'` acting as `f ↦ β ∘ f ∘ α`. -/
def AreLeftRightEquivalent (C : RankMetricCode F U V) (D : RankMetricCode F U' V') : Prop :=
  ∃ (α : U' ≃ₗ[F] U) (β : V ≃ₗ[F] V'),
    C.map (LinearEquiv.arrowCongr α.symm β).toLinearMap = D

theorem areLeftRightEquivalent_def (C : RankMetricCode F U V) (D : RankMetricCode F U' V') :
    AreLeftRightEquivalent C D =
      ∃ (α : U' ≃ₗ[F] U) (β : V ≃ₗ[F] V'),
        C.map (LinearEquiv.arrowCongr α.symm β).toLinearMap = D := by rfl

/-- Trace bilinear form `β_{Hom(U,V)}(f, g) = Tr(f ∘ g†)` on `U →ₗ[F] V`. -/
noncomputable def homBilinForm (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] : BilinForm F (U →ₗ[F] V) where
  toFun f :=
    { toFun := fun g ↦ LinearMap.trace F V (f ∘ₗ homAdjoint B_U B_V g)
      map_add' := fun g₁ g₂ ↦ by simp [LinearMap.comp_add]
      map_smul' := fun c g ↦ by simp [LinearMap.comp_smul] }
  map_add' f₁ f₂ := by ext g; simp [LinearMap.add_comp]
  map_smul' c f := by ext g; simp [LinearMap.smul_comp]

@[simp]
theorem homBilinForm_apply (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f g : U →ₗ[F] V) :
    homBilinForm B_U B_V f g = LinearMap.trace F V (f ∘ₗ homAdjoint B_U B_V g) := by rfl

/-- Dual code `C^⊥ = {h ∈ Hom(U, V) | ∀ f ∈ C, Tr(h ∘ f†) = 0}` of a rank-metric code `C`. -/
noncomputable def dualRankCode (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) : RankMetricCode F U V :=
  orthCompl (homBilinForm B_U B_V) C

theorem dualRankCode_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) :
    dualRankCode B_U B_V C = orthCompl (homBilinForm B_U B_V) C := by rfl

@[simp]
theorem mem_dualRankCode_iff {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] {C : RankMetricCode F U V} {h : U →ₗ[F] V} :
    h ∈ dualRankCode B_U B_V C ↔
      ∀ f ∈ C, LinearMap.trace F V (h ∘ₗ homAdjoint B_U B_V f) = 0 := by
  simp [dualRankCode]

/-- Delsarte trace dual `C^⊥ = {H ∈ F^{m×n} | ∀ M ∈ C, Tr(H Mᵀ) = 0}` of a matrix code. -/
def matrixDualCode {μ ν : Type*} [Fintype μ] [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) : Submodule F (Matrix μ ν F) where
  carrier := {H | ∀ M ∈ C, Matrix.trace (H * Mᵀ) = 0}
  add_mem' {H₁ H₂} h₁ h₂ M hM := by
    rw [Matrix.add_mul, Matrix.trace_add, h₁ M hM, h₂ M hM, add_zero]
  zero_mem' M _ := by simp
  smul_mem' c {H} h M hM := by rw [Matrix.smul_mul, Matrix.trace_smul, h M hM, smul_zero]

@[simp]
theorem mem_matrixDualCode_iff {μ ν : Type*} [Fintype μ] [Fintype ν]
    {C : Submodule F (Matrix μ ν F)} {H : Matrix μ ν F} :
    H ∈ matrixDualCode C ↔ ∀ M ∈ C, Matrix.trace (H * Mᵀ) = 0 := by rfl

/-- Column support `colsupp(f) = im(f) ⊆ V` of a linear map `f : U →ₗ[F] V`. -/
def colSupp (f : U →ₗ[F] V) : Submodule F V :=
  LinearMap.range f

theorem colSupp_def (f : U →ₗ[F] V) : colSupp f = LinearMap.range f := by rfl

@[simp]
theorem mem_colSupp_iff {f : U →ₗ[F] V} {v : V} : v ∈ colSupp f ↔ v ∈ LinearMap.range f := by rfl

/-- Row support `rowsupp(f) = im(f†) ⊆ U` of a linear map `f : U →ₗ[F] V`. -/
noncomputable def rowSupp (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) : Submodule F U :=
  LinearMap.range (homAdjoint B_U B_V f)

theorem rowSupp_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (f : U →ₗ[F] V) :
    rowSupp B_U B_V f = LinearMap.range (homAdjoint B_U B_V f) := by rfl

@[simp]
theorem mem_rowSupp_iff {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] {f : U →ₗ[F] V} {u : U} :
    u ∈ rowSupp B_U B_V f ↔ u ∈ LinearMap.range (homAdjoint B_U B_V f) := by rfl

/-- Column support `colsupp(C) = ∑_{f ∈ C} colsupp(f)` of a rank-metric code `C`. -/
def codeColSupp (C : RankMetricCode F U V) : Submodule F V :=
  ⨆ f ∈ C, colSupp f

theorem codeColSupp_def (C : RankMetricCode F U V) :
    codeColSupp C = ⨆ f ∈ C, colSupp f := by rfl

/-- Row support `rowsupp(C) = ∑_{f ∈ C} rowsupp(f)` of a rank-metric code `C`. -/
noncomputable def codeRowSupp (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) : Submodule F U :=
  ⨆ f ∈ C, rowSupp B_U B_V f

theorem codeRowSupp_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) :
    codeRowSupp B_U B_V C = ⨆ f ∈ C, rowSupp B_U B_V f := by rfl

/-- A rank-metric code `C ⊆ Hom(U, V)` is row-degenerated if `rowsupp(C) ≠ ⊤`. -/
def IsRowDegenerate (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) : Prop :=
  codeRowSupp B_U B_V C ≠ ⊤

theorem isRowDegenerate_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) :
    IsRowDegenerate B_U B_V C = (codeRowSupp B_U B_V C ≠ ⊤) := by rfl

/-- A rank-metric code `C ⊆ Hom(U, V)` is column-degenerated if `colsupp(C) ≠ ⊤`. -/
def IsColDegenerate (C : RankMetricCode F U V) : Prop :=
  codeColSupp C ≠ ⊤

theorem isColDegenerate_def (C : RankMetricCode F U V) :
    IsColDegenerate C = (codeColSupp C ≠ ⊤) := by rfl

/-- A rank-metric code `C ⊆ Hom(U, V)` is nondegenerate if `rowsupp(C) = ⊤` and
`colsupp(C) = ⊤`. -/
def IsNondegenerateRankCode (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) : Prop :=
  codeRowSupp B_U B_V C = ⊤ ∧ codeColSupp C = ⊤

theorem isNondegenerateRankCode_def (B_U : BilinForm F U) (B_V : BilinForm F V)
    [B_U.IsPerfPair] [B_V.IsPerfPair] (C : RankMetricCode F U V) :
    IsNondegenerateRankCode B_U B_V C =
      (codeRowSupp B_U B_V C = ⊤ ∧ codeColSupp C = ⊤) := by rfl

@[simp]
theorem isNondegenerateRankCode_iff {B_U : BilinForm F U} {B_V : BilinForm F V}
    [B_U.IsPerfPair] [B_V.IsPerfPair] {C : RankMetricCode F U V} :
    IsNondegenerateRankCode B_U B_V C ↔
      codeRowSupp B_U B_V C = ⊤ ∧ codeColSupp C = ⊤ := by rfl

end RankMetricCodes

/-! ### Vector rank-metric codes over an extension field -/

section VectorRankCodes

variable (F : Type*) {K ι μ : Type*} [Field F] [Field K] [Algebra F K]

/-- Rank weight `w_R(c) = dim_F ⟨c_1, ..., c_n⟩_F` of a vector `c : ι → K` over `F`. -/
noncomputable def vecRankWeight (c : ι → K) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range c))

theorem vecRankWeight_def (c : ι → K) :
    vecRankWeight F c = Module.finrank F (Submodule.span F (Set.range c)) := by rfl

/-- Minimum rank distance `d_R(C) = min_{c ∈ C \ {0}} w_R(c)` of a `K`-vector rank-metric code. -/
noncomputable def vecMinRankDist (C : LinearCode K ι) : ℕ :=
  sInf {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = w}

theorem vecMinRankDist_def (C : LinearCode K ι) :
    vecMinRankDist F C = sInf {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ vecRankWeight F c = w} := by rfl

variable {F}

/-- Matrix expansion `Γ(x) ∈ F^{μ×ι}` of a vector `x : ι → K` whose `j`-th column gives the
coordinates of `x j` in the `F`-basis `Γ` of `K`. -/
noncomputable def vecToMatrix (Γ : Module.Basis μ F K) : (ι → K) →ₗ[F] Matrix μ ι F where
  toFun x := Matrix.of fun i j ↦ Γ.repr (x j) i
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp

@[simp]
theorem vecToMatrix_apply (Γ : Module.Basis μ F K) (x : ι → K) (i : μ) (j : ι) :
    vecToMatrix Γ x i j = Γ.repr (x j) i := by rfl

/-- The `F`-linear matrix rank-metric code `Γ(C) ⊆ F^{μ×ι}` associated to an `F`-submodule (or
`K`-linear code via `restrictScalars F`) of `ι → K`. -/
noncomputable def vecCodeToMatrixCode (Γ : Module.Basis μ F K)
    (C : Submodule F (ι → K)) : Submodule F (Matrix μ ι F) :=
  C.map (vecToMatrix Γ)

theorem vecCodeToMatrixCode_def (Γ : Module.Basis μ F K) (C : Submodule F (ι → K)) :
    vecCodeToMatrixCode Γ C = C.map (vecToMatrix Γ) := by rfl

@[simp]
theorem mem_vecCodeToMatrixCode_iff {Γ : Module.Basis μ F K} {C : Submodule F (ι → K)}
    {M : Matrix μ ι F} :
    M ∈ vecCodeToMatrixCode Γ C ↔ ∃ c ∈ C, vecToMatrix Γ c = M := by rfl

variable (F)

/-- Linear map sending a functional `φ : K →ₗ[F] F` to `fun j ↦ φ (x j)` for `x : ι → K`. -/
def vecRowEval (x : ι → K) : (K →ₗ[F] F) →ₗ[F] (ι → F) where
  toFun φ j := φ (x j)
  map_add' φ₁ φ₂ := by ext j; simp
  map_smul' c φ := by ext j; simp

@[simp]
theorem vecRowEval_apply (x : ι → K) (φ : K →ₗ[F] F) (j : ι) :
    vecRowEval F x φ j = φ (x j) := by rfl

/-- Row support of a vector `x : ι → K` over `F`, defined as the `F`-subspace of `ι → F` spanned
by the rows of `Γ(x)` — equivalently `{fun j ↦ φ (x j) | φ : K →ₗ[F] F}`. -/
def vecRowSupp (x : ι → K) : Submodule F (ι → F) :=
  LinearMap.range (vecRowEval F x)

theorem vecRowSupp_def (x : ι → K) :
    vecRowSupp F x = LinearMap.range (vecRowEval F x) := by rfl

variable {F}

@[simp]
theorem mem_vecRowSupp_iff {x : ι → K} {v : ι → F} :
    v ∈ vecRowSupp F x ↔ ∃ φ : K →ₗ[F] F, (fun j ↦ φ (x j)) = v := by
  simp [vecRowSupp, vecRowEval]

end VectorRankCodes

/-! ### Section 3: Rank puncturing and shortening -/

section PunctureAndShorten

variable {F U V S : Type*} [Field F]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]
  [AddCommGroup S] [Module F S]

/-- Puncturing homomorphism `π_g : Hom(U, V) →ₗ[F] Hom(S, V)` sending `f` to `f ∘ g`. -/
def punctureHom (g : S →ₗ[F] U) : (U →ₗ[F] V) →ₗ[F] (S →ₗ[F] V) where
  toFun f := f ∘ₗ g
  map_add' f₁ f₂ := by ext s; simp
  map_smul' c f := by ext s; simp

@[simp]
theorem punctureHom_apply (g : S →ₗ[F] U) (f : U →ₗ[F] V) :
    punctureHom g f = f ∘ₗ g := by rfl

/-- Rank puncturing `π_g(C) = {f ∘ g | f ∈ C} ⊆ Hom(S, V)` of `C` along `g : S →ₗ[F] U`. -/
def rankPuncture (g : S →ₗ[F] U) (C : RankMetricCode F U V) : RankMetricCode F S V :=
  C.map (punctureHom g)

theorem rankPuncture_def (g : S →ₗ[F] U) (C : RankMetricCode F U V) :
    rankPuncture g C = C.map (punctureHom g) := by rfl

@[simp]
theorem mem_rankPuncture_iff {g : S →ₗ[F] U} {C : RankMetricCode F U V} {φ : S →ₗ[F] V} :
    φ ∈ rankPuncture g C ↔ ∃ f ∈ C, f ∘ₗ g = φ := by rfl

/-- Canonical subspace puncturing `π_W(C) = π_{ι_W}(C) = {f|_W | f ∈ C}` for `W ≤ U`. -/
def subspacePuncture (W : Submodule F U) (C : RankMetricCode F U V) : RankMetricCode F W V :=
  rankPuncture W.subtype C

theorem subspacePuncture_def (W : Submodule F U) (C : RankMetricCode F U V) :
    subspacePuncture W C = rankPuncture W.subtype C := by rfl

@[simp]
theorem mem_subspacePuncture_iff {W : Submodule F U} {C : RankMetricCode F U V} {φ : W →ₗ[F] V} :
    φ ∈ subspacePuncture W C ↔ ∃ f ∈ C, f.domRestrict W = φ := by rfl

/-- Domain rank shortening `Short(C, g, S') = π_g(ker(π_{S'}) ∩ C)` of `C` along `g : S →ₗ[F] U`
and a complementary subspace `S' ≤ U`. -/
def rankShorten (C : RankMetricCode F U V) (g : S →ₗ[F] U)
    (S' : Submodule F U) : RankMetricCode F S V :=
  rankPuncture g (LinearMap.ker (punctureHom (V := V) S'.subtype) ⊓ C)

theorem rankShorten_def (C : RankMetricCode F U V) (g : S →ₗ[F] U)
    (S' : Submodule F U) :
    rankShorten C g S' =
      rankPuncture g (LinearMap.ker (punctureHom (V := V) S'.subtype) ⊓ C) := by rfl

@[simp]
theorem mem_rankShorten_iff {C : RankMetricCode F U V} {g : S →ₗ[F] U} {S' : Submodule F U}
    {φ : S →ₗ[F] V} :
    φ ∈ rankShorten C g S' ↔ ∃ f ∈ C, f.domRestrict S' = 0 ∧ f ∘ₗ g = φ := by
  simp only [rankShorten, mem_rankPuncture_iff, Submodule.mem_inf, LinearMap.mem_ker,
    punctureHom_apply]
  exact ⟨fun ⟨f, ⟨hfS', hfC⟩, hfg⟩ ↦ ⟨f, hfC, hfS', hfg⟩,
    fun ⟨f, hfC, hfS', hfg⟩ ↦ ⟨f, ⟨hfS', hfC⟩, hfg⟩⟩

/-- Canonical subspace shortening `Short(C, W, S') = Short(C, ι_W, S')` for subspaces `W, S' ≤ U`.
-/
def subspaceShorten (C : RankMetricCode F U V) (W S' : Submodule F U) : RankMetricCode F W V :=
  rankShorten C W.subtype S'

theorem subspaceShorten_def (C : RankMetricCode F U V) (W S' : Submodule F U) :
    subspaceShorten C W S' = rankShorten C W.subtype S' := by rfl

@[simp]
theorem mem_subspaceShorten_iff {C : RankMetricCode F U V} {W S' : Submodule F U}
    {φ : W →ₗ[F] V} :
    φ ∈ subspaceShorten C W S' ↔ ∃ f ∈ C, f.domRestrict S' = 0 ∧ f.domRestrict W = φ :=
  mem_rankShorten_iff

/-- Matrix right-multiplication linear map `M ↦ M * B`. -/
def matrixRightMul {μ ν σ : Type*} [Fintype ν] (B : Matrix ν σ F) :
    Matrix μ ν F →ₗ[F] Matrix μ σ F where
  toFun M := M * B
  map_add' M₁ M₂ := Matrix.add_mul M₁ M₂ B
  map_smul' c M := by simp [Matrix.smul_mul]

@[simp]
theorem matrixRightMul_apply {μ ν σ : Type*} [Fintype ν] (B : Matrix ν σ F)
    (M : Matrix μ ν F) :
    matrixRightMul B M = M * B := by rfl

/-- Matrix right puncturing `π_B(C) = {M * B | M ∈ C}` along `B ∈ F^{ν×σ}`. -/
def matrixPuncture {μ ν σ : Type*} [Fintype ν] (B : Matrix ν σ F)
    (C : Submodule F (Matrix μ ν F)) : Submodule F (Matrix μ σ F) :=
  C.map (matrixRightMul B)

theorem matrixPuncture_def {μ ν σ : Type*} [Fintype ν] (B : Matrix ν σ F)
    (C : Submodule F (Matrix μ ν F)) :
    matrixPuncture B C = C.map (matrixRightMul B) := by rfl

@[simp]
theorem mem_matrixPuncture_iff {μ ν σ : Type*} [Fintype ν] {B : Matrix ν σ F}
    {C : Submodule F (Matrix μ ν F)} {N : Matrix μ σ F} :
    N ∈ matrixPuncture B C ↔ ∃ M ∈ C, M * B = N := by rfl

/-- Matrix right shortening `Short(C, B, B') = {M * B | M ∈ C, M * B' = 0}`. -/
def matrixShorten {μ ν σ τ : Type*} [Fintype ν] (C : Submodule F (Matrix μ ν F))
    (B : Matrix ν σ F) (B' : Matrix ν τ F) : Submodule F (Matrix μ σ F) where
  carrier := {N | ∃ M ∈ C, M * B' = 0 ∧ M * B = N}
  add_mem' := by
    rintro _ _ ⟨M₁, hM₁, hB'₁, rfl⟩ ⟨M₂, hM₂, hB'₂, rfl⟩
    exact ⟨M₁ + M₂, C.add_mem hM₁ hM₂,
      by rw [Matrix.add_mul, hB'₁, hB'₂, add_zero], Matrix.add_mul M₁ M₂ B⟩
  zero_mem' := ⟨0, C.zero_mem, Matrix.zero_mul B', Matrix.zero_mul B⟩
  smul_mem' := by
    rintro c _ ⟨M, hM, hB', rfl⟩
    exact ⟨c • M, C.smul_mem c hM,
      by rw [Matrix.smul_mul, hB', smul_zero], Matrix.smul_mul c M B⟩

@[simp]
theorem mem_matrixShorten_iff {μ ν σ τ : Type*} [Fintype ν] {C : Submodule F (Matrix μ ν F)}
    {B : Matrix ν σ F} {B' : Matrix ν τ F} {N : Matrix μ σ F} :
    N ∈ matrixShorten C B B' ↔ ∃ M ∈ C, M * B' = 0 ∧ M * B = N := by rfl

/-- Vector puncturing `π_B(c) = (∑ i, B_{i,j} • c_i)_j` of a vector `c : ν → K` by a base-field
matrix `B ∈ F^{ν×σ}`. -/
def vecMatrixMul (S_ring : Type*) {K ν σ : Type*} [Field K] [Algebra F K] [Semiring S_ring]
    [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    (B : Matrix ν σ F) : (ν → K) →ₗ[S_ring] (σ → K) where
  toFun c j := ∑ i : ν, B i j • c i
  map_add' c₁ c₂ := by ext j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact smul_comm (B i j) a (c i)

@[simp]
theorem vecMatrixMul_apply (S_ring : Type*) {K ν σ : Type*} [Field K] [Algebra F K]
    [Semiring S_ring] [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    (B : Matrix ν σ F) (c : ν → K) (j : σ) :
    vecMatrixMul S_ring B c j = ∑ i : ν, B i j • c i := by rfl

/-- Vector code puncturing `π_B(C) = {c B | c ∈ C}` along `B ∈ F^{ν×σ}` (over `F` or `K`). -/
def vecMatrixPuncture {K S_ring ν σ : Type*} [Field K] [Algebra F K] [Semiring S_ring]
    [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    (B : Matrix ν σ F) (C : Submodule S_ring (ν → K)) : Submodule S_ring (σ → K) :=
  C.map (vecMatrixMul S_ring B)

theorem vecMatrixPuncture_def {K S_ring ν σ : Type*} [Field K] [Algebra F K] [Semiring S_ring]
    [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    (B : Matrix ν σ F) (C : Submodule S_ring (ν → K)) :
    vecMatrixPuncture B C = C.map (vecMatrixMul S_ring B) := by rfl

@[simp]
theorem mem_vecMatrixPuncture_iff {K S_ring ν σ : Type*} [Field K] [Algebra F K]
    [Semiring S_ring] [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    {B : Matrix ν σ F} {C : Submodule S_ring (ν → K)} {y : σ → K} :
    y ∈ vecMatrixPuncture B C ↔ ∃ c ∈ C, vecMatrixMul S_ring B c = y := by rfl

/-- Vector code shortening `Short(C, B, B') = {c B | c ∈ C, c B' = 0}` along `B` and `B'`. -/
def vecMatrixShorten {K S_ring ν σ τ : Type*} [Field K] [Algebra F K] [Semiring S_ring]
    [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    (C : Submodule S_ring (ν → K)) (B : Matrix ν σ F) (B' : Matrix ν τ F) :
    Submodule S_ring (σ → K) where
  carrier := {y | ∃ c ∈ C, vecMatrixMul S_ring B' c = 0 ∧ vecMatrixMul S_ring B c = y}
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, hB'₁, rfl⟩ ⟨c₂, hc₂, hB'₂, rfl⟩
    exact ⟨c₁ + c₂, C.add_mem hc₁ hc₂, by rw [map_add, hB'₁, hB'₂, add_zero], map_add _ c₁ c₂⟩
  zero_mem' := ⟨0, C.zero_mem, map_zero _, map_zero _⟩
  smul_mem' := by
    rintro a _ ⟨c, hc, hB', rfl⟩
    exact ⟨a • c, C.smul_mem a hc, by rw [map_smul, hB', smul_zero], map_smul _ a c⟩

@[simp]
theorem mem_vecMatrixShorten_iff {K S_ring ν σ τ : Type*} [Field K] [Algebra F K]
    [Semiring S_ring] [Module S_ring K] [SMulCommClass F S_ring K] [Fintype ν]
    {C : Submodule S_ring (ν → K)} {B : Matrix ν σ F} {B' : Matrix ν τ F} {y : σ → K} :
    y ∈ vecMatrixShorten C B B' ↔
      ∃ c ∈ C, vecMatrixMul S_ring B' c = 0 ∧ vecMatrixMul S_ring B c = y := by rfl

end PunctureAndShorten

end Papers.arxiv_2607_24295
