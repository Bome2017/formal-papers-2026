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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2607_24295.Defs

/-!
# Rank Locality, Information Spaces, MRD Codes, and Singleton-Like Bound Definitions

Definitions and basic evaluation lemmas for rank locality, helper spaces, rank-one operators,
direct sums, pairings, copairings, diagonal rank codes, column-wise Kadhe locality, information
spaces, Maximum Rank Distance (MRD) codes, uniform local subspace coverings, and Singleton-like
optimality for homomorphism, matrix, and extension-field vector rank-metric codes (Sections 4--5).

## Main declarations

* `Papers.«arxiv-2607.24295».IsHelperSpace`, `Papers.«arxiv-2607.24295».HasRankLocality`,
  `Papers.«arxiv-2607.24295».IsRankLRC`, `Papers.«arxiv-2607.24295».HasMatrixRankLocality`,
  `Papers.«arxiv-2607.24295».IsMatrixRankLRC`, `Papers.«arxiv-2607.24295».IsKadheColumnLRC`:
  coordinate-free homomorphism/matrix rank locality and basis-dependent Kadhe column locality.
* `Papers.«arxiv-2607.24295».rankOneOp`, `Papers.«arxiv-2607.24295».codeDirectSum`,
  `Papers.«arxiv-2607.24295».codePairing`, `Papers.«arxiv-2607.24295».codeCopairing`,
  `Papers.«arxiv-2607.24295».diagRankCode`:
  rank-one dual operators and algebraic constructions of rank LRCs.
* `Papers.«arxiv-2607.24295».IsInformationSpace`, `Papers.«arxiv-2607.24295».IsMRDCode`,
  `Papers.«arxiv-2607.24295».HasUniformLocalSubspaces`,
  `Papers.«arxiv-2607.24295».HasIndependentRepairBlocks`,
  `Papers.«arxiv-2607.24295».rankSingletonLRCBound`, `Papers.«arxiv-2607.24295».IsOptimalRankLRC`:
  information spaces, MRD codes, repair subspace hypotheses, and Singleton-like optimality.
* `Papers.«arxiv-2607.24295».HasVecRankLocality`, `Papers.«arxiv-2607.24295».IsVecRankLRC`,
  `Papers.«arxiv-2607.24295».IsVecInformationSpace`, `Papers.«arxiv-2607.24295».IsVecMRDCode`,
  `Papers.«arxiv-2607.24295».HasVecUniformLocalSubspaces`:
  locality, information spaces, and MRD properties for `K`-linear vector rank-metric codes.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Sections 4--5 (`\label{def:localite-matrices}`,
  `\label{nota:rank-one-operators}`, `\label{def: localite vecteurs}`, `\label{def lrc rank}`,
  `\label{def:information_space_Fqm_linear}`, `\label{thm:singleton-lrc}`).
-/

public section

namespace Papers.arxiv_2607_24295

open LinearMap (BilinForm)
open Module Matrix TauCeti

/-! ### Horizontal block concatenation `(M₁ | M₂)` of matrices -/

/-- Horizontal block matrix `(M₁ | M₂) ∈ R^{μ × (ν₁ ⊕ ν₂)}` concatenating columns of `M₁` and `M₂`.
-/
def matrixAppendCols {R μ ν₁ ν₂ : Type*} (M₁ : Matrix μ ν₁ R) (M₂ : Matrix μ ν₂ R) :
    Matrix μ (ν₁ ⊕ ν₂) R :=
  Matrix.of fun i ↦ Sum.elim (M₁ i) (M₂ i)

@[simp]
theorem matrixAppendCols_inl {R μ ν₁ ν₂ : Type*} (M₁ : Matrix μ ν₁ R) (M₂ : Matrix μ ν₂ R)
    (i : μ) (j : ν₁) :
    matrixAppendCols M₁ M₂ i (Sum.inl j) = M₁ i j := by rfl

@[simp]
theorem matrixAppendCols_inr {R μ ν₁ ν₂ : Type*} (M₁ : Matrix μ ν₁ R) (M₂ : Matrix μ ν₂ R)
    (i : μ) (j : ν₂) :
    matrixAppendCols M₁ M₂ i (Sum.inr j) = M₂ i j := by rfl

/-- Augmentation `(B | u) ∈ R^{ν × (σ ⊕ Unit)}` appending a single column vector `u : ν → R`. -/
def matrixAppendVec {R ν σ : Type*} (B : Matrix ν σ R) (u : ν → R) :
    Matrix ν (σ ⊕ Unit) R :=
  matrixAppendCols B (Matrix.of fun i (_ : Unit) ↦ u i)

@[simp]
theorem matrixAppendVec_inl {R ν σ : Type*} (B : Matrix ν σ R) (u : ν → R) (i : ν) (j : σ) :
    matrixAppendVec B u i (Sum.inl j) = B i j := by rfl

@[simp]
theorem matrixAppendVec_inr {R ν σ : Type*} (B : Matrix ν σ R) (u : ν → R) (i : ν) (p : Unit) :
    matrixAppendVec B u i (Sum.inr p) = u i := by rfl

/-! ### Section 4 & 5: Locality, constructions, information spaces, MRD & optimal LRCs -/

section LocalityAndMRD

variable {F U V U₁ V₁ U₂ V₂ : Type*} [Field F]
  [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U₁] [Module F U₁]
  [AddCommGroup V₁] [Module F V₁]
  [AddCommGroup U₂] [Module F U₂]
  [AddCommGroup V₂] [Module F V₂]

/-- A subspace `S ≤ U` is a helper space for `u ∈ U` in `C ⊆ Hom(U, V)` if `u ∉ S` and
`dim_F π_S(C) = dim_F π_{S ⊕ ⟨u⟩}(C)`. -/
def IsHelperSpace (C : RankMetricCode F U V) (u : U) (S : Submodule F U) : Prop :=
  u ∉ S ∧
    Module.finrank F (subspacePuncture S C) =
      Module.finrank F (subspacePuncture (S ⊔ Submodule.span F {u}) C)

theorem isHelperSpace_def (C : RankMetricCode F U V) (u : U) (S : Submodule F U) :
    IsHelperSpace C u S =
      (u ∉ S ∧
        Module.finrank F (subspacePuncture S C) =
          Module.finrank F (subspacePuncture (S ⊔ Submodule.span F {u}) C)) := by rfl

@[simp]
theorem isHelperSpace_iff {C : RankMetricCode F U V} {u : U} {S : Submodule F U} :
    IsHelperSpace C u S ↔
      u ∉ S ∧
        Module.finrank F (subspacePuncture S C) =
          Module.finrank F (subspacePuncture (S ⊔ Submodule.span F {u}) C) := by rfl

/-- An element `u ∈ U` has rank locality `r` in `C ⊆ Hom(U, V)` if there exists a helper space
`S ≤ U` of dimension at most `r` for `u` in `C`. -/
def HasRankLocality (C : RankMetricCode F U V) (r : ℕ) (u : U) : Prop :=
  ∃ S : Submodule F U, Module.finrank F S ≤ r ∧ IsHelperSpace C u S

theorem hasRankLocality_def (C : RankMetricCode F U V) (r : ℕ) (u : U) :
    HasRankLocality C r u =
      ∃ S : Submodule F U, Module.finrank F S ≤ r ∧ IsHelperSpace C u S := by rfl

@[simp]
theorem hasRankLocality_iff {C : RankMetricCode F U V} {r : ℕ} {u : U} :
    HasRankLocality C r u ↔
      ∃ S : Submodule F U, Module.finrank F S ≤ r ∧ IsHelperSpace C u S := by rfl

/-- A rank-metric code `C ⊆ Hom(U, V)` is `r`-rank locally recoverable if every nonzero `u ∈ U`
has rank locality `r` in `C`. -/
def IsRankLRC (C : RankMetricCode F U V) (r : ℕ) : Prop :=
  ∀ u : U, u ≠ 0 → HasRankLocality C r u

theorem isRankLRC_def (C : RankMetricCode F U V) (r : ℕ) :
    IsRankLRC C r = ∀ u : U, u ≠ 0 → HasRankLocality C r u := by rfl

@[simp]
theorem isRankLRC_iff {C : RankMetricCode F U V} {r : ℕ} :
    IsRankLRC C r ↔ ∀ u : U, u ≠ 0 → HasRankLocality C r u := by rfl

/-- Matrix-code locality: `u ∈ F^ν \ {0}` has rank locality `r` in `C ⊆ F^{μ×ν}` if there exist
`r' ≤ r` and `B ∈ F^{ν×Fin r'}` of rank `r'` with `u ∉ colspace(B)` such that
`dim_F π_B(C) = dim_F π_{(B | u)}(C)`. -/
def HasMatrixRankLocality {μ ν : Type*} [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (r : ℕ) (u : ν → F) : Prop :=
  ∃ r' ≤ r, ∃ B : Matrix ν (Fin r') F, B.rank = r' ∧
    u ∉ Submodule.span F (Set.range B.transpose) ∧
    Module.finrank F (matrixPuncture B C) =
      Module.finrank F (matrixPuncture (matrixAppendVec B u) C)

theorem hasMatrixRankLocality_def {μ ν : Type*} [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (r : ℕ) (u : ν → F) :
    HasMatrixRankLocality C r u =
      (∃ r' ≤ r, ∃ B : Matrix ν (Fin r') F, B.rank = r' ∧
        u ∉ Submodule.span F (Set.range B.transpose) ∧
        Module.finrank F (matrixPuncture B C) =
          Module.finrank F (matrixPuncture (matrixAppendVec B u) C)) := by rfl

/-- A matrix code `C ⊆ F^{μ×ν}` is `r`-rank locally recoverable if every nonzero `u ∈ F^ν` has
matrix rank locality `r` in `C`. -/
def IsMatrixRankLRC {μ ν : Type*} [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (r : ℕ) : Prop :=
  ∀ u : ν → F, u ≠ 0 → HasMatrixRankLocality C r u

theorem isMatrixRankLRC_def {μ ν : Type*} [Fintype ν]
    (C : Submodule F (Matrix μ ν F)) (r : ℕ) :
    IsMatrixRankLRC C r = ∀ u : ν → F, u ≠ 0 → HasMatrixRankLocality C r u := by rfl

/-- Column-wise locality in the sense of Kadhe et al. (Subsection 4.3): every column `j : ν` of
codewords `M ∈ C ⊆ F^{μ×ν}` is determined by at most `r` other columns `I ⊆ ν \ {j}` (meaning any
`M ∈ C` whose columns in `I` all vanish also has `j`-th column equal to `0`). -/
def IsKadheColumnLRC {μ ν : Type*} (C : Submodule F (Matrix μ ν F)) (r : ℕ) : Prop :=
  ∀ j : ν, ∃ I : Finset ν, j ∉ I ∧ I.card ≤ r ∧
    ∀ M ∈ C, (∀ k ∈ I, (fun i ↦ M i k) = 0) → (fun i ↦ M i j) = 0

theorem isKadheColumnLRC_def {μ ν : Type*} (C : Submodule F (Matrix μ ν F)) (r : ℕ) :
    IsKadheColumnLRC C r =
      (∀ j : ν, ∃ I : Finset ν, j ∉ I ∧ I.card ≤ r ∧
        ∀ M ∈ C, (∀ k ∈ I, (fun i ↦ M i k) = 0) → (fun i ↦ M i j) = 0) := by rfl

/-- Rank-one operator `φ_ℓ[u] ∈ Hom(U, V)` sending `x` to `B_U u x • bV ℓ`. -/
noncomputable def rankOneOp {μ : Type*} (B_U : BilinForm F U) (bV : Module.Basis μ F V)
    (l : μ) (u : U) : U →ₗ[F] V :=
  LinearMap.toSpanSingleton F V (bV l) ∘ₗ B_U u

theorem rankOneOp_def {μ : Type*} (B_U : BilinForm F U) (bV : Module.Basis μ F V)
    (l : μ) (u : U) :
    rankOneOp B_U bV l u = LinearMap.toSpanSingleton F V (bV l) ∘ₗ B_U u := by rfl

@[simp]
theorem rankOneOp_apply {μ : Type*} (B_U : BilinForm F U) (bV : Module.Basis μ F V)
    (l : μ) (u x : U) :
    rankOneOp B_U bV l u x = B_U u x • bV l := by rfl

/-- Direct sum `f₁ ⊕ f₂ : U₁ × U₂ →ₗ[F] V₁ × V₂` of two linear maps. -/
def homDirectSum (f₁ : U₁ →ₗ[F] V₁) (f₂ : U₂ →ₗ[F] V₂) : (U₁ × U₂) →ₗ[F] (V₁ × V₂) :=
  LinearMap.prodMap f₁ f₂

theorem homDirectSum_def (f₁ : U₁ →ₗ[F] V₁) (f₂ : U₂ →ₗ[F] V₂) :
    homDirectSum f₁ f₂ = LinearMap.prodMap f₁ f₂ := by rfl

@[simp]
theorem homDirectSum_apply (f₁ : U₁ →ₗ[F] V₁) (f₂ : U₂ →ₗ[F] V₂) (u : U₁ × U₂) :
    homDirectSum f₁ f₂ u = (f₁ u.1, f₂ u.2) := by rfl

private def homDirectSumLinear :
    ((U₁ →ₗ[F] V₁) × (U₂ →ₗ[F] V₂)) →ₗ[F] ((U₁ × U₂) →ₗ[F] (V₁ × V₂)) where
  toFun p := homDirectSum p.1 p.2
  map_add' p q := by
    apply LinearMap.ext
    rintro ⟨u₁, u₂⟩
    simp
  map_smul' c p := by
    apply LinearMap.ext
    rintro ⟨u₁, u₂⟩
    simp

/-- Pairing `(f₁, f₂) : U →ₗ[F] V₁ × V₂` of two linear maps sharing domain `U`. -/
def homPairing (f₁ : U →ₗ[F] V₁) (f₂ : U →ₗ[F] V₂) : U →ₗ[F] (V₁ × V₂) :=
  LinearMap.prod f₁ f₂

theorem homPairing_def (f₁ : U →ₗ[F] V₁) (f₂ : U →ₗ[F] V₂) :
    homPairing f₁ f₂ = LinearMap.prod f₁ f₂ := by rfl

@[simp]
theorem homPairing_apply (f₁ : U →ₗ[F] V₁) (f₂ : U →ₗ[F] V₂) (u : U) :
    homPairing f₁ f₂ u = (f₁ u, f₂ u) := by rfl

private def homPairingLinear :
    ((U →ₗ[F] V₁) × (U →ₗ[F] V₂)) →ₗ[F] (U →ₗ[F] (V₁ × V₂)) where
  toFun p := homPairing p.1 p.2
  map_add' p q := by
    ext u <;> simp
  map_smul' c p := by
    ext u <;> simp

/-- Copairing `f₁ + f₂ : U₁ × U₂ →ₗ[F] V` sending `(u₁, u₂)` to `f₁ u₁ + f₂ u₂`. -/
def homCopairing (f₁ : U₁ →ₗ[F] V) (f₂ : U₂ →ₗ[F] V) : (U₁ × U₂) →ₗ[F] V :=
  LinearMap.coprod f₁ f₂

theorem homCopairing_def (f₁ : U₁ →ₗ[F] V) (f₂ : U₂ →ₗ[F] V) :
    homCopairing f₁ f₂ = LinearMap.coprod f₁ f₂ := by rfl

@[simp]
theorem homCopairing_apply (f₁ : U₁ →ₗ[F] V) (f₂ : U₂ →ₗ[F] V) (u : U₁ × U₂) :
    homCopairing f₁ f₂ u = f₁ u.1 + f₂ u.2 := by rfl

private def homCopairingLinear :
    ((U₁ →ₗ[F] V) × (U₂ →ₗ[F] V)) →ₗ[F] ((U₁ × U₂) →ₗ[F] V) where
  toFun p := homCopairing p.1 p.2
  map_add' p q := by
    apply LinearMap.ext
    rintro ⟨u₁, u₂⟩
    simp [add_add_add_comm]
  map_smul' c p := by
    apply LinearMap.ext
    rintro ⟨u₁, u₂⟩
    simp [smul_add]

/-- Direct sum `C₁ ⊕ C₂ ⊆ Hom(U₁ × U₂, V₁ × V₂)` of two rank-metric codes. -/
def codeDirectSum (C₁ : RankMetricCode F U₁ V₁) (C₂ : RankMetricCode F U₂ V₂) :
    RankMetricCode F (U₁ × U₂) (V₁ × V₂) :=
  (C₁.prod C₂).map homDirectSumLinear

@[simp]
theorem mem_codeDirectSum_iff {C₁ : RankMetricCode F U₁ V₁} {C₂ : RankMetricCode F U₂ V₂}
    {f : (U₁ × U₂) →ₗ[F] (V₁ × V₂)} :
    f ∈ codeDirectSum C₁ C₂ ↔ ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, homDirectSum f₁ f₂ = f := by
  simp only [codeDirectSum, homDirectSumLinear, Submodule.mem_map, Prod.exists, Submodule.mem_prod,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩ ↦ ⟨f₁, h₁, f₂, h₂, hf⟩,
    fun ⟨f₁, h₁, f₂, h₂, hf⟩ ↦ ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩⟩

/-- Pairing `(C₁, C₂) ⊆ Hom(U, V₁ × V₂)` of two rank-metric codes sharing domain `U`. -/
def codePairing (C₁ : RankMetricCode F U V₁) (C₂ : RankMetricCode F U V₂) :
    RankMetricCode F U (V₁ × V₂) :=
  (C₁.prod C₂).map homPairingLinear

@[simp]
theorem mem_codePairing_iff {C₁ : RankMetricCode F U V₁} {C₂ : RankMetricCode F U V₂}
    {f : U →ₗ[F] (V₁ × V₂)} :
    f ∈ codePairing C₁ C₂ ↔ ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, homPairing f₁ f₂ = f := by
  simp only [codePairing, homPairingLinear, Submodule.mem_map, Prod.exists, Submodule.mem_prod,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩ ↦ ⟨f₁, h₁, f₂, h₂, hf⟩,
    fun ⟨f₁, h₁, f₂, h₂, hf⟩ ↦ ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩⟩

/-- Copairing `C₁ + C₂ ⊆ Hom(U₁ × U₂, V)` of two rank-metric codes sharing codomain `V`. -/
def codeCopairing (C₁ : RankMetricCode F U₁ V) (C₂ : RankMetricCode F U₂ V) :
    RankMetricCode F (U₁ × U₂) V :=
  (C₁.prod C₂).map homCopairingLinear

@[simp]
theorem mem_codeCopairing_iff {C₁ : RankMetricCode F U₁ V} {C₂ : RankMetricCode F U₂ V}
    {f : (U₁ × U₂) →ₗ[F] V} :
    f ∈ codeCopairing C₁ C₂ ↔ ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, homCopairing f₁ f₂ = f := by
  simp only [codeCopairing, homCopairingLinear, Submodule.mem_map, Prod.exists, Submodule.mem_prod,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩ ↦ ⟨f₁, h₁, f₂, h₂, hf⟩,
    fun ⟨f₁, h₁, f₂, h₂, hf⟩ ↦ ⟨f₁, f₂, ⟨h₁, h₂⟩, hf⟩⟩

/-- Diagonal endomorphism `f_c ∈ End_F(U)` associated to a basis `bU` and vector `c : ι → F`,
mapping `u ↦ ∑ i, (c i * bU.repr u i) • bU i` (so `bU i ↦ c i • bU i`). -/
noncomputable def diagEnd {ι : Type*} [Fintype ι] (bU : Module.Basis ι F U) :
    (ι → F) →ₗ[F] (U →ₗ[F] U) where
  toFun c :=
    { toFun := fun u ↦ ∑ i : ι, (c i * bU.repr u i) • bU i
      map_add' := fun u₁ u₂ ↦ by
        simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        ring_nf }
  map_add' c₁ c₂ := by
    ext u
    simp [add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_assoc]

theorem diagEnd_apply {ι : Type*} [Fintype ι] (bU : Module.Basis ι F U)
    (c : ι → F) (u : U) :
    diagEnd bU c u = ∑ i : ι, (c i * bU.repr u i) • bU i := by rfl

@[simp]
theorem diagEnd_apply_basis {ι : Type*} [Fintype ι] (bU : Module.Basis ι F U)
    (c : ι → F) (i : ι) :
    diagEnd bU c (bU i) = c i • bU i := by
  classical
  simp [diagEnd, Module.Basis.repr_self, Finsupp.single_apply]

/-- Diagonal rank-metric code `Diag(C_H) = {f_c | c ∈ C_H} ⊆ Hom(U, U)` built from a Hamming
linear code `C_H : LinearCode F ι`. -/
noncomputable def diagRankCode {ι : Type*} [Fintype ι] (bU : Module.Basis ι F U)
    (CH : LinearCode F ι) : RankMetricCode F U U :=
  CH.map (diagEnd bU)

theorem diagRankCode_def {ι : Type*} [Fintype ι] (bU : Module.Basis ι F U)
    (CH : LinearCode F ι) :
    diagRankCode bU CH = CH.map (diagEnd bU) := by rfl

@[simp]
theorem mem_diagRankCode_iff {ι : Type*} [Fintype ι] {bU : Module.Basis ι F U}
    {CH : LinearCode F ι} {f : U →ₗ[F] U} :
    f ∈ diagRankCode bU CH ↔ ∃ c ∈ CH, diagEnd bU c = f := by rfl

/-- A subspace `S ≤ U` is an information space for a rank-metric code `C ⊆ Hom(U, V)` if
`dim_F π_S(C) = dim_F C` and every proper subspace `S' < S` satisfies `dim_F π_{S'}(C) < dim_F C`.
-/
def IsInformationSpace (C : RankMetricCode F U V) (S : Submodule F U) : Prop :=
  Module.finrank F (subspacePuncture S C) = Module.finrank F C ∧
    ∀ S' : Submodule F U, S' < S → Module.finrank F (subspacePuncture S' C) < Module.finrank F C

theorem isInformationSpace_def (C : RankMetricCode F U V) (S : Submodule F U) :
    IsInformationSpace C S =
      (Module.finrank F (subspacePuncture S C) = Module.finrank F C ∧
        ∀ S' : Submodule F U, S' < S →
          Module.finrank F (subspacePuncture S' C) < Module.finrank F C) := by rfl

@[simp]
theorem isInformationSpace_iff {C : RankMetricCode F U V} {S : Submodule F U} :
    IsInformationSpace C S ↔
      Module.finrank F (subspacePuncture S C) = Module.finrank F C ∧
        ∀ S' : Submodule F U, S' < S →
          Module.finrank F (subspacePuncture S' C) < Module.finrank F C := by rfl

/-- A nonzero rank-metric code `C ⊆ Hom(U, V)` is Maximum Rank Distance (MRD) if it attains the
Singleton bound `dim_F C = max(m, n) * (min(m, n) - d_R(C) + 1)`. -/
def IsMRDCode (C : RankMetricCode F U V) : Prop :=
  C ≠ ⊥ ∧
    Module.finrank F C =
      max (Module.finrank F V) (Module.finrank F U) *
        (min (Module.finrank F V) (Module.finrank F U) - minRankDist C + 1)

theorem isMRDCode_def (C : RankMetricCode F U V) :
    IsMRDCode C =
      (C ≠ ⊥ ∧
        Module.finrank F C =
          max (Module.finrank F V) (Module.finrank F U) *
            (min (Module.finrank F V) (Module.finrank F U) - minRankDist C + 1)) := by rfl

@[simp]
theorem isMRDCode_iff {C : RankMetricCode F U V} :
    IsMRDCode C ↔
      C ≠ ⊥ ∧
        Module.finrank F C =
          max (Module.finrank F V) (Module.finrank F U) *
            (min (Module.finrank F V) (Module.finrank F U) - minRankDist C + 1) := by rfl

/-- Uniform local subspace covering property: every nonzero `u ∈ U` belongs to a subspace
`U_u ≤ U` of dimension at most `r + 1` in which every hyperplane `S ≤ U_u` (with
`S ≤ U_u` and `dim_F S + 1 = dim_F U_u`) recovers `U_u` (`dim_F π_S(C) = dim_F π_{U_u}(C)`). -/
def HasUniformLocalSubspaces (C : RankMetricCode F U V) (r : ℕ) : Prop :=
  ∀ u : U, u ≠ 0 → ∃ W : Submodule F U, u ∈ W ∧ Module.finrank F W ≤ r + 1 ∧
    ∀ S : Submodule F U, S ≤ W → Module.finrank F S + 1 = Module.finrank F W →
      Module.finrank F (subspacePuncture S C) = Module.finrank F (subspacePuncture W C)

theorem hasUniformLocalSubspaces_def (C : RankMetricCode F U V) (r : ℕ) :
    HasUniformLocalSubspaces C r =
      (∀ u : U, u ≠ 0 → ∃ W : Submodule F U, u ∈ W ∧ Module.finrank F W ≤ r + 1 ∧
        ∀ S : Submodule F U, S ≤ W → Module.finrank F S + 1 = Module.finrank F W →
          Module.finrank F (subspacePuncture S C) = Module.finrank F (subspacePuncture W C)) := by
  rfl

/-- Independent local repair blocks of length `t`: there exist `t` independent subspaces
`W_i ⊕ ⟨u_i⟩` in `U` where `W_i` is a helper space of dimension at most `r` for `u_i ≠ 0`. -/
def HasIndependentRepairBlocks (C : RankMetricCode F U V) (r t : ℕ) : Prop :=
  ∃ (W : Fin t → Submodule F U) (u : Fin t → U),
    (∀ i, u i ≠ 0 ∧ Module.finrank F (W i) ≤ r ∧ IsHelperSpace C (u i) (W i)) ∧
    iSupIndep fun i ↦ W i ⊔ Submodule.span F {u i}

theorem hasIndependentRepairBlocks_def (C : RankMetricCode F U V) (r t : ℕ) :
    HasIndependentRepairBlocks C r t =
      (∃ (W : Fin t → Submodule F U) (u : Fin t → U),
        (∀ i, u i ≠ 0 ∧ Module.finrank F (W i) ≤ r ∧ IsHelperSpace C (u i) (W i)) ∧
        iSupIndep fun i ↦ W i ⊔ Submodule.span F {u i}) := by rfl

/-- Singleton-like upper bound expression `n - ⌈k/m⌉ + 2 - ⌈k/(rm)⌉` in `ℤ` for rank LRCs. -/
def rankSingletonLRCBound (n m k r : ℕ) : ℤ :=
  (n : ℤ) - ⌈(k : ℚ) / (m : ℚ)⌉ + 2 - ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉

theorem rankSingletonLRCBound_def (n m k r : ℕ) :
    rankSingletonLRCBound n m k r =
      (n : ℤ) - ⌈(k : ℚ) / (m : ℚ)⌉ + 2 - ⌈(k : ℚ) / ((r * m : ℕ) : ℚ)⌉ := by rfl

/-- A nonzero `r`-rank locally recoverable code `C ⊆ Hom(U, V)` is optimal if its minimum rank
distance attains `rankSingletonLRCBound (dim U) (dim V) (dim C) r` with equality. -/
def IsOptimalRankLRC (C : RankMetricCode F U V) (r : ℕ) : Prop :=
  C ≠ ⊥ ∧ 1 ≤ r ∧ IsRankLRC C r ∧
    (minRankDist C : ℤ) =
      rankSingletonLRCBound (Module.finrank F U) (Module.finrank F V) (Module.finrank F C) r

theorem isOptimalRankLRC_def (C : RankMetricCode F U V) (r : ℕ) :
    IsOptimalRankLRC C r =
      (C ≠ ⊥ ∧ 1 ≤ r ∧ IsRankLRC C r ∧
        (minRankDist C : ℤ) =
          rankSingletonLRCBound (Module.finrank F U) (Module.finrank F V)
            (Module.finrank F C) r) := by rfl

end LocalityAndMRD

/-! ### Subsection 4.6: Locality, information spaces, and MRD for extension-field vector codes -/

section VectorLocality

variable (F : Type*) {K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]

/-- An element `u ∈ F^ι` has `K`-vector rank locality `r` in `C : LinearCode K ι` if there exist
`r' ≤ r` and `B ∈ F^{ι×Fin r'}` of rank `r'` with `u ∉ colspace(B)` such that
`dim_K π_B(C) = dim_K π_{(B | u)}(C)`. -/
def HasVecRankLocality (C : LinearCode K ι) (r : ℕ) (u : ι → F) : Prop :=
  ∃ r' ≤ r, ∃ B : Matrix ι (Fin r') F, B.rank = r' ∧
    u ∉ Submodule.span F (Set.range B.transpose) ∧
    Module.finrank K (vecMatrixPuncture B C) =
      Module.finrank K (vecMatrixPuncture (matrixAppendVec B u) C)

theorem hasVecRankLocality_def (C : LinearCode K ι) (r : ℕ) (u : ι → F) :
    HasVecRankLocality F C r u =
      (∃ r' ≤ r, ∃ B : Matrix ι (Fin r') F, B.rank = r' ∧
        u ∉ Submodule.span F (Set.range B.transpose) ∧
        Module.finrank K (vecMatrixPuncture B C) =
          Module.finrank K (vecMatrixPuncture (matrixAppendVec B u) C)) := by rfl

/-- A `K`-linear code `C : LinearCode K ι` is `r`-rank locally recoverable over `F` if every
nonzero `u ∈ F^ι` has `K`-vector rank locality `r` in `C`. -/
def IsVecRankLRC (C : LinearCode K ι) (r : ℕ) : Prop :=
  ∀ u : ι → F, u ≠ 0 → HasVecRankLocality F C r u

theorem isVecRankLRC_def (C : LinearCode K ι) (r : ℕ) :
    IsVecRankLRC F C r = ∀ u : ι → F, u ≠ 0 → HasVecRankLocality F C r u := by rfl

@[simp]
theorem isVecRankLRC_iff {C : LinearCode K ι} {r : ℕ} :
    IsVecRankLRC F C r ↔ ∀ u : ι → F, u ≠ 0 → HasVecRankLocality F C r u := by rfl

/-- A subspace `S ≤ F^ι` of dimension `k = dim_K C` is an information space for `C : LinearCode K ι`
if `π_B(C) = ⊤` for every `B ∈ F^{ι×Fin k}` whose columns span `S`. -/
def IsVecInformationSpace (C : LinearCode K ι) (S : Submodule F (ι → F)) : Prop :=
  Module.finrank F S = Module.finrank K C ∧
    ∀ B : Matrix ι (Fin (Module.finrank K C)) F,
      Submodule.span F (Set.range B.transpose) = S →
      vecMatrixPuncture B C = ⊤

theorem isVecInformationSpace_def (C : LinearCode K ι) (S : Submodule F (ι → F)) :
    IsVecInformationSpace F C S =
      (Module.finrank F S = Module.finrank K C ∧
        ∀ B : Matrix ι (Fin (Module.finrank K C)) F,
          Submodule.span F (Set.range B.transpose) = S →
          vecMatrixPuncture B C = ⊤) := by rfl

/-- A nonzero vector code `C : LinearCode K ι` is MRD if `dim_K C = |ι| - d_R(C) + 1`. -/
def IsVecMRDCode (C : LinearCode K ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank K C = Fintype.card ι - vecMinRankDist F C + 1

theorem isVecMRDCode_def (C : LinearCode K ι) :
    IsVecMRDCode F C =
      (C ≠ ⊥ ∧ Module.finrank K C = Fintype.card ι - vecMinRankDist F C + 1) := by rfl

@[simp]
theorem isVecMRDCode_iff {C : LinearCode K ι} :
    IsVecMRDCode F C ↔
      C ≠ ⊥ ∧ Module.finrank K C = Fintype.card ι - vecMinRankDist F C + 1 := by rfl

/-- Uniform local subspace covering property for `K`-linear vector codes `C : LinearCode K ι`. -/
def HasVecUniformLocalSubspaces (C : LinearCode K ι) (r : ℕ) : Prop :=
  ∀ u : ι → F, u ≠ 0 → ∃ W : Submodule F (ι → F), u ∈ W ∧ Module.finrank F W ≤ r + 1 ∧
    ∀ (s w : ℕ) (BS : Matrix ι (Fin s) F) (BW : Matrix ι (Fin w) F),
      Submodule.span F (Set.range BS.transpose) ≤ W →
      Submodule.span F (Set.range BW.transpose) = W →
      BS.rank = s → BW.rank = w → s + 1 = Module.finrank F W →
      Module.finrank K (vecMatrixPuncture BS C) = Module.finrank K (vecMatrixPuncture BW C)

theorem hasVecUniformLocalSubspaces_def (C : LinearCode K ι) (r : ℕ) :
    HasVecUniformLocalSubspaces F C r =
      (∀ u : ι → F, u ≠ 0 → ∃ W : Submodule F (ι → F), u ∈ W ∧ Module.finrank F W ≤ r + 1 ∧
        ∀ (s w : ℕ) (BS : Matrix ι (Fin s) F) (BW : Matrix ι (Fin w) F),
          Submodule.span F (Set.range BS.transpose) ≤ W →
          Submodule.span F (Set.range BW.transpose) = W →
          BS.rank = s → BW.rank = w → s + 1 = Module.finrank F W →
          Module.finrank K (vecMatrixPuncture BS C) =
            Module.finrank K (vecMatrixPuncture BW C)) := by rfl

end VectorLocality

end Papers.arxiv_2607_24295
