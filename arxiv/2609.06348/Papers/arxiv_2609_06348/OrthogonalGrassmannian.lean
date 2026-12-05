module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary

/-!
# Indefinite Orthogonal Grassmannian and Affine Chart Dictionary

Indefinite Hermitian Grassmannian geometry and standard affine chart characterizations
underlying Section 1 and Section 2 of Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded Symmetric
Domains* (`arXiv:2609.06348`):

1. **Indefinite Hermitian signature `I_{r, s}` and row-graph `r`-planes `V_Z`**:
   modeling `ℂ^{r + s}` by row vectors `Fin r ⊕ Fin s → ℂ`, the Hermitian pairing
   `⟨ξ, η⟩_{r, s} = ξ I_{r, s} ηᴴ`, the linear graph embedding `u ↦ (u, u Z)`, and its
   `r`-dimensional image `rowGraphSubspace Z`.
2. **Orthogonal Grassmannian representatives and intrinsic subspace predicates**:
   full-row-rank representative matrices `IsGrassmannRep`, representative and subspace
   orthogonality, positivity, semi-positivity, and nullity, invariance under `GL_r(ℂ)` row changes,
   null-subspace dimension bound `finrank ≤ min r s`, triviality of null subspaces inside positive
   subspaces, and dictionary in the standard affine chart `[I_r, Z]` matching `typeIDomain`,
   `closure (typeIDomain r s)`, and `shilovBoundary r s`.

## Main declarations

* `Papers.arxiv_2609_06348.indefiniteSignature`,
  `Papers.arxiv_2609_06348.indefinitePairing`,
  `Papers.arxiv_2609_06348.graphVec`,
  `Papers.arxiv_2609_06348.rowGraphSubspace`,
  `Papers.arxiv_2609_06348.finrank_rowGraphSubspace`,
  `Papers.arxiv_2609_06348.indefinitePairing_graphVec`.
* `Papers.arxiv_2609_06348.IsGrassmannRep`,
  `Papers.arxiv_2609_06348.exists_isGrassmannRep_iff`,
  `Papers.arxiv_2609_06348.exists_isUnit_det_mul_eq_of_isGrassmannRep`.
* `Papers.arxiv_2609_06348.IsRepOrthogonal`,
  `Papers.arxiv_2609_06348.IsRepPositive`,
  `Papers.arxiv_2609_06348.IsRepSemiPositive`,
  `Papers.arxiv_2609_06348.IsRepNull`,
  `Papers.arxiv_2609_06348.IsNullSubspace`,
  `Papers.arxiv_2609_06348.IsSubspaceOrthogonal`,
  `Papers.arxiv_2609_06348.IsPositiveSubspace`,
  `Papers.arxiv_2609_06348.IsSemiPositiveSubspace`.
* `Papers.arxiv_2609_06348.finrank_le_min_of_isNullSubspace`,
  `Papers.arxiv_2609_06348.eq_bot_of_le_of_isNullSubspace_of_isPositiveSubspace`,
  `Papers.arxiv_2609_06348.eq_rowGraphSubspace_of_le_of_isNullSubspace`.
* `Papers.arxiv_2609_06348.affineChartRep`,
  `Papers.arxiv_2609_06348.isGrassmannRep_affineChartRep`,
  `Papers.arxiv_2609_06348.affineChartRep_gram`,
  `Papers.arxiv_2609_06348.isRepPositive_affineChartRep_iff`,
  `Papers.arxiv_2609_06348.isRepSemiPositive_affineChartRep_iff`,
  `Papers.arxiv_2609_06348.isRepNull_affineChartRep_iff`,
  `Papers.arxiv_2609_06348.isRepOrthogonal_affineChartRep_iff`.

## Source correspondence

* Section 1, indefinite Hermitian form `I_{r, s}` and graph `r`-plane `V_Z`:
  `indefiniteSignature`, `indefinitePairing`, `graphVec`, `rowGraphSubspace`,
  `finrank_le_min_of_isNullSubspace`, `eq_bot_of_le_of_isNullSubspace_of_isPositiveSubspace`.
* Section 2, Definition and standard affine chart `[I_r, Z]`:
  `IsGrassmannRep`, `IsRepOrthogonal`, `IsRepPositive`, `IsRepSemiPositive`, `IsRepNull`,
  `IsNullSubspace`, `IsSubspaceOrthogonal`, `IsPositiveSubspace`, `IsSemiPositiveSubspace`,
  `affineChartRep`, `affineChartRep_gram`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2609_06348

/-! ### Part 1: Indefinite Hermitian Form `I_{r, s}` and Row-Graph `r`-Planes `V_Z` -/

section IndefiniteFormAndGraph

/-- Block diagonal signature matrix `I_{r, s} = diag(I_r, -I_s)` on `Fin r ⊕ Fin s`. -/
def indefiniteSignature (r s : ℕ) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 (-1 : Matrix (Fin s) (Fin s) ℂ)

/-- Definitional unfolding of `indefiniteSignature`. -/
theorem indefiniteSignature_def (r s : ℕ) :
    indefiniteSignature r s =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 (-1 : Matrix (Fin s) (Fin s) ℂ) := by
  rfl

@[simp]
theorem indefiniteSignature_conjTranspose (r s : ℕ) :
    (indefiniteSignature r s)ᴴ = indefiniteSignature r s := by
  simp [indefiniteSignature_def, Matrix.fromBlocks_conjTranspose]

/-- `indefiniteSignature r s` is Hermitian. -/
theorem isHermitian_indefiniteSignature (r s : ℕ) :
    (indefiniteSignature r s).IsHermitian :=
  indefiniteSignature_conjTranspose r s

@[simp]
theorem indefiniteSignature_mul_self (r s : ℕ) :
    indefiniteSignature r s * indefiniteSignature r s = 1 := by
  simp [indefiniteSignature_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Row-vector indefinite Hermitian pairing `⟨ξ, η⟩_{r, s} = ξ I_{r, s} ηᴴ` on `Fin r ⊕ Fin s → ℂ`,
linear in `ξ` and conjugate-linear in `η`. -/
def indefinitePairing (r s : ℕ) (ξ η : Fin r ⊕ Fin s → ℂ) : ℂ :=
  (ξ ᵥ* indefiniteSignature r s) ⬝ᵥ star η

/-- Definitional unfolding of `indefinitePairing`. -/
theorem indefinitePairing_def (r s : ℕ) (ξ η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s ξ η = (ξ ᵥ* indefiniteSignature r s) ⬝ᵥ star η := by
  rfl

/-- Explicit block decomposition of `indefinitePairing` on arbitrary vectors in
`Fin r ⊕ Fin s → ℂ`. -/
theorem indefinitePairing_eq (r s : ℕ) (ξ η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s ξ η =
      (ξ ∘ Sum.inl) ⬝ᵥ star (η ∘ Sum.inl) - (ξ ∘ Sum.inr) ⬝ᵥ star (η ∘ Sum.inr) := by
  have hη : star η = Sum.elim (star (η ∘ Sum.inl)) (star (η ∘ Sum.inr)) := by
    ext x
    cases x <;> rfl
  rw [indefinitePairing_def, indefiniteSignature_def, Matrix.vecMul_fromBlocks, hη]
  simp [sumElim_dotProduct_sumElim, Matrix.vecMul_neg, neg_dotProduct, sub_eq_add_neg]

@[simp, grind =]
theorem indefinitePairing_sum_elim (r s : ℕ) (u₁ u₂ : Fin r → ℂ) (v₁ v₂ : Fin s → ℂ) :
    indefinitePairing r s (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) =
      u₁ ⬝ᵥ star u₂ - v₁ ⬝ᵥ star v₂ := by
  rw [indefinitePairing_eq]
  rfl

@[simp]
theorem indefinitePairing_zero_left (r s : ℕ) (η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s 0 η = 0 := by
  simp [indefinitePairing_def]

@[simp]
theorem indefinitePairing_zero_right (r s : ℕ) (ξ : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s ξ 0 = 0 := by
  simp [indefinitePairing_def]

/-- Additivity of `indefinitePairing` in its first argument. -/
theorem indefinitePairing_add_left (r s : ℕ) (ξ₁ ξ₂ η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s (ξ₁ + ξ₂) η =
      indefinitePairing r s ξ₁ η + indefinitePairing r s ξ₂ η := by
  simp [indefinitePairing_def, Matrix.add_vecMul, add_dotProduct]

/-- Complex linearity of `indefinitePairing` in its first argument. -/
theorem indefinitePairing_smul_left (r s : ℕ) (c : ℂ) (ξ η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s (c • ξ) η = c * indefinitePairing r s ξ η := by
  simp [indefinitePairing_def, Matrix.smul_vecMul, smul_dotProduct]

/-- Additivity of `indefinitePairing` in its second argument. -/
theorem indefinitePairing_add_right (r s : ℕ) (ξ η₁ η₂ : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s ξ (η₁ + η₂) =
      indefinitePairing r s ξ η₁ + indefinitePairing r s ξ η₂ := by
  simp [indefinitePairing_def, dotProduct_add]

/-- Conjugate-linearity of `indefinitePairing` in its second argument. -/
theorem indefinitePairing_smul_right (r s : ℕ) (c : ℂ) (ξ η : Fin r ⊕ Fin s → ℂ) :
    indefinitePairing r s ξ (c • η) = star c * indefinitePairing r s ξ η := by
  simp [indefinitePairing_def, star_smul, dotProduct_smul]

/-- Conjugate symmetry `conj ⟨ξ, η⟩_{r, s} = ⟨η, ξ⟩_{r, s}` of `indefinitePairing`. -/
theorem indefinitePairing_conj_symm (r s : ℕ) (ξ η : Fin r ⊕ Fin s → ℂ) :
    star (indefinitePairing r s ξ η) = indefinitePairing r s η ξ := by
  rw [indefinitePairing_eq, indefinitePairing_eq]
  simp [dotProduct, mul_comm]

/-- Linear graph embedding `u ↦ (u, u Z)` from `Fin r → ℂ` into `Fin r ⊕ Fin s → ℂ` associated to
a rectangular matrix `Z : Matrix (Fin r) (Fin s) ℂ`. -/
def graphVec {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin s → ℂ) where
  toFun u := Sum.elim u (u ᵥ* Z)
  map_add' u₁ u₂ := by ext x; cases x <;> simp [Matrix.add_vecMul]
  map_smul' c u := by ext x; cases x <;> simp [Matrix.smul_vecMul]

/-- Definitional unfolding of `graphVec`. -/
theorem graphVec_def {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) (u : Fin r → ℂ) :
    graphVec Z u = Sum.elim u (u ᵥ* Z) := by
  rfl

@[simp, grind =]
theorem graphVec_apply {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) (u : Fin r → ℂ) :
    graphVec Z u = Sum.elim u (u ᵥ* Z) := by
  rfl

/-- `graphVec Z` is injective for every `Z : Matrix (Fin r) (Fin s) ℂ`. -/
theorem injective_graphVec {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    Function.Injective (graphVec Z) := by
  intro u₁ u₂ h
  ext i
  exact congrFun h (Sum.inl i)

/-- The `r`-dimensional row-graph subspace `V_Z = {(u, u Z) : u ∈ ℂ^r}` in `Fin r ⊕ Fin s → ℂ`. -/
def rowGraphSubspace {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    Submodule ℂ (Fin r ⊕ Fin s → ℂ) :=
  LinearMap.range (graphVec Z)

/-- Definitional unfolding of `rowGraphSubspace`. -/
theorem rowGraphSubspace_def {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    rowGraphSubspace Z = LinearMap.range (graphVec Z) := by
  rfl

/-- Existential membership characterization for `rowGraphSubspace Z`. -/
theorem mem_rowGraphSubspace_iff_exists {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    {ξ : Fin r ⊕ Fin s → ℂ} :
    ξ ∈ rowGraphSubspace Z ↔ ∃ u : Fin r → ℂ, Sum.elim u (u ᵥ* Z) = ξ := by
  rw [rowGraphSubspace_def, LinearMap.mem_range]
  simp only [graphVec_apply]

@[simp, grind =]
theorem mem_rowGraphSubspace_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ}
    {ξ : Fin r ⊕ Fin s → ℂ} :
    ξ ∈ rowGraphSubspace Z ↔ (ξ ∘ Sum.inl) ᵥ* Z = ξ ∘ Sum.inr := by
  rw [mem_rowGraphSubspace_iff_exists]
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro h
    refine ⟨ξ ∘ Sum.inl, ?_⟩
    ext x
    cases x with
    | inl _ => rfl
    | inr j => exact congrFun h j

/-- Every graph vector `graphVec Z u` belongs to `rowGraphSubspace Z`. -/
theorem graphVec_mem_rowGraphSubspace {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) (u : Fin r → ℂ) :
    graphVec Z u ∈ rowGraphSubspace Z := by
  rw [rowGraphSubspace_def]
  exact LinearMap.mem_range_self (graphVec Z) u

@[simp]
theorem finrank_rowGraphSubspace {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    Module.finrank ℂ (rowGraphSubspace Z) = r := by
  rw [rowGraphSubspace_def, LinearMap.finrank_range_of_inj (injective_graphVec Z),
    Module.finrank_pi, Fintype.card_fin]

/-- On graph vectors `graphVec Z u` and `graphVec W w`, the indefinite pairing equals
`(u ᵥ* (1 - Z * Wᴴ)) ⬝ᵥ star w`. -/
@[grind =]
theorem indefinitePairing_graphVec {r s : ℕ} (Z W : Matrix (Fin r) (Fin s) ℂ)
    (u w : Fin r → ℂ) :
    indefinitePairing r s (graphVec Z u) (graphVec W w) = (u ᵥ* (1 - Z * Wᴴ)) ⬝ᵥ star w := by
  rw [graphVec_apply, graphVec_apply, indefinitePairing_sum_elim, star_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMul,
    sub_dotProduct]

end IndefiniteFormAndGraph

/-! ### Part 2: Orthogonal Grassmannian Representatives, Subspaces, and Affine Chart `[I_r, Z]` -/

section OrthogonalGrassmannian

/-- `IsGrassmannRep r s V A` states that `A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ` has
full-rank rows spanning the subspace `V ⊆ Fin r ⊕ Fin s → ℂ`. -/
def IsGrassmannRep (r s : ℕ) (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ))
    (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) : Prop :=
  LinearMap.range A.vecMulLinear = V ∧ Function.Injective A.vecMulLinear

/-- Definitional unfolding of `IsGrassmannRep`. -/
theorem isGrassmannRep_def (r s : ℕ) (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ))
    (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsGrassmannRep r s V A ↔
      LinearMap.range A.vecMulLinear = V ∧ Function.Injective A.vecMulLinear := by
  rfl

@[simp, grind =]
theorem isGrassmannRep_iff {r s : ℕ} {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)}
    {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ} :
    IsGrassmannRep r s V A ↔
      LinearMap.range A.vecMulLinear = V ∧ Function.Injective A.vecMulLinear := by
  rfl

private lemma vecMul_of_row_linear {m : Type*} {r : ℕ}
    (f : (Fin r → ℂ) →ₗ[ℂ] (m → ℂ)) (u : Fin r → ℂ) :
    u ᵥ* Matrix.of (fun i j ↦ f (Pi.single i 1) j) = f u := by
  have hu : u = ∑ i : Fin r, u i • Pi.single i (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  ext j
  conv_rhs => rw [hu, map_sum]
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- A subspace `V ⊆ Fin r ⊕ Fin s → ℂ` admits a Grassmannian representative matrix if and only if
`Module.finrank ℂ V = r`. -/
theorem exists_isGrassmannRep_iff {r s : ℕ} {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} :
    (∃ A, IsGrassmannRep r s V A) ↔ Module.finrank ℂ V = r := by
  constructor
  · rintro ⟨A, hA⟩
    rw [isGrassmannRep_def] at hA
    rw [← hA.1, LinearMap.finrank_range_of_inj hA.2, Module.finrank_pi, Fintype.card_fin]
  · intro hdim
    have hfr : Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ V := by
      rw [Module.finrank_pi, Fintype.card_fin, hdim]
    let e : (Fin r → ℂ) ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq (Fin r → ℂ) V hfr
    let f : (Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin s → ℂ) := V.subtype.comp e.toLinearMap
    let A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ := Matrix.of fun i j ↦ f (Pi.single i 1) j
    have hAf : A.vecMulLinear = f := LinearMap.ext (vecMul_of_row_linear f)
    refine ⟨A, isGrassmannRep_def r s V A |>.mpr ⟨?_, ?_⟩⟩
    · rw [hAf]
      ext ξ
      simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hξ ↦ ⟨e.symm ⟨ξ, hξ⟩, by simp⟩⟩
    · rw [hAf]
      exact Subtype.val_injective.comp e.injective

/-- Two Grassmannian representative matrices `A` and `B` of the same `r`-plane `V` differ on the
left by an invertible `r × r` matrix `X` (`IsUnit X.det` and `B = X * A`). -/
theorem exists_isUnit_det_mul_eq_of_isGrassmannRep {r s : ℕ}
    {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} {A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ}
    (hA : IsGrassmannRep r s V A) (hB : IsGrassmannRep r s V B) :
    ∃ X : Matrix (Fin r) (Fin r) ℂ, IsUnit X.det ∧ B = X * A := by
  rw [isGrassmannRep_def] at hA hB
  let eA : (Fin r → ℂ) ≃ₗ[ℂ] V :=
    (LinearEquiv.ofInjective A.vecMulLinear hA.2).trans (LinearEquiv.ofEq _ _ hA.1)
  let eB : (Fin r → ℂ) ≃ₗ[ℂ] V :=
    (LinearEquiv.ofInjective B.vecMulLinear hB.2).trans (LinearEquiv.ofEq _ _ hB.1)
  let ψ : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) := eB.trans eA.symm
  let X : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ ψ (Pi.single i 1) k
  have hXvec : ∀ u : Fin r → ℂ, u ᵥ* X = ψ u := vecMul_of_row_linear ψ.toLinearMap
  have hXinj : Function.Injective X.vecMul := fun u₁ u₂ h ↦
    ψ.injective ((hXvec u₁).symm.trans (h.trans (hXvec u₂)))
  have hXunit : IsUnit X.det :=
    (Matrix.isUnit_iff_isUnit_det X).mp (Matrix.vecMul_injective_iff_isUnit.mp hXinj)
  refine ⟨X, hXunit, ?_⟩
  ext i j
  have hrow : ∀ (M : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ),
      (Pi.single i (1 : ℂ) ᵥ* M) j = M i j := fun M ↦ by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← hrow B, ← hrow (X * A), ← Matrix.vecMul_vecMul, hXvec]
  have hψA : (ψ (Pi.single i 1)) ᵥ* A = Pi.single i 1 ᵥ* B :=
    congrArg Subtype.val (eA.apply_symm_apply (eB (Pi.single i 1)))
  exact (congrFun hψA j).symm

/-- Orthogonality `A * I_{r, s} * Bᴴ = 0` of representative matrices in `𝒢(r, s)`. -/
def IsRepOrthogonal {r s : ℕ} (A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) : Prop :=
  A * indefiniteSignature r s * Bᴴ = 0

/-- Definitional unfolding of `IsRepOrthogonal`. -/
theorem isRepOrthogonal_def {r s : ℕ} (A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepOrthogonal A B ↔ A * indefiniteSignature r s * Bᴴ = 0 := by rfl

@[grind =]
theorem isRepOrthogonal_iff {r s : ℕ} {A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ} :
    IsRepOrthogonal A B ↔ A * indefiniteSignature r s * Bᴴ = 0 := by rfl

/-- Positivity `(A * I_{r, s} * Aᴴ).PosDef` of a representative matrix in `𝒢(r, s)`. -/
def IsRepPositive {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) : Prop :=
  (A * indefiniteSignature r s * Aᴴ).PosDef

/-- Definitional unfolding of `IsRepPositive`. -/
theorem isRepPositive_def {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepPositive A ↔ (A * indefiniteSignature r s * Aᴴ).PosDef := by rfl

@[grind =]
theorem isRepPositive_iff {r s : ℕ} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ} :
    IsRepPositive A ↔ (A * indefiniteSignature r s * Aᴴ).PosDef := by rfl

/-- Semi-positivity `(A * I_{r, s} * Aᴴ).PosSemidef` of a representative matrix in `𝒢(r, s)`. -/
def IsRepSemiPositive {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) : Prop :=
  (A * indefiniteSignature r s * Aᴴ).PosSemidef

/-- Definitional unfolding of `IsRepSemiPositive`. -/
theorem isRepSemiPositive_def {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepSemiPositive A ↔ (A * indefiniteSignature r s * Aᴴ).PosSemidef := by rfl

@[grind =]
theorem isRepSemiPositive_iff {r s : ℕ} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ} :
    IsRepSemiPositive A ↔ (A * indefiniteSignature r s * Aᴴ).PosSemidef := by rfl

/-- Nullity `A * I_{r, s} * Aᴴ = 0` of a representative matrix in `𝒢(r, s)`. -/
def IsRepNull {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) : Prop :=
  A * indefiniteSignature r s * Aᴴ = 0

/-- Definitional unfolding of `IsRepNull`. -/
theorem isRepNull_def {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepNull A ↔ A * indefiniteSignature r s * Aᴴ = 0 := by rfl

@[grind =]
theorem isRepNull_iff {r s : ℕ} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ} :
    IsRepNull A ↔ A * indefiniteSignature r s * Aᴴ = 0 := by rfl

/-- A subspace `K ⊆ Fin r ⊕ Fin s → ℂ` is null if `indefinitePairing` vanishes identically
on `K × K`. -/
def IsNullSubspace {r s : ℕ} (K : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) : Prop :=
  ∀ ξ ∈ K, ∀ η ∈ K, indefinitePairing r s ξ η = 0

/-- Definitional unfolding of `IsNullSubspace`. -/
theorem isNullSubspace_def {r s : ℕ} (K : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) :
    IsNullSubspace K ↔ ∀ ξ ∈ K, ∀ η ∈ K, indefinitePairing r s ξ η = 0 := by rfl

@[grind =]
theorem isNullSubspace_iff {r s : ℕ} {K : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} :
    IsNullSubspace K ↔ ∀ ξ ∈ K, ∀ η ∈ K, indefinitePairing r s ξ η = 0 := by rfl

/-- Intrinsic orthogonality of two subspaces `V, W ⊆ Fin r ⊕ Fin s → ℂ` with respect to
`indefinitePairing`. -/
def IsSubspaceOrthogonal {r s : ℕ} (V W : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) : Prop :=
  ∀ ξ ∈ V, ∀ η ∈ W, indefinitePairing r s ξ η = 0

/-- Definitional unfolding of `IsSubspaceOrthogonal`. -/
theorem isSubspaceOrthogonal_def {r s : ℕ} (V W : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) :
    IsSubspaceOrthogonal V W ↔ ∀ ξ ∈ V, ∀ η ∈ W, indefinitePairing r s ξ η = 0 := by rfl

@[grind =]
theorem isSubspaceOrthogonal_iff {r s : ℕ} {V W : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} :
    IsSubspaceOrthogonal V W ↔ ∀ ξ ∈ V, ∀ η ∈ W, indefinitePairing r s ξ η = 0 := by rfl

/-- Intrinsic positivity of a subspace `V ⊆ Fin r ⊕ Fin s → ℂ`: every nonzero vector `ξ ∈ V` has
strictly positive pairing `(indefinitePairing r s ξ ξ).re > 0`. -/
def IsPositiveSubspace {r s : ℕ} (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) : Prop :=
  ∀ ξ ∈ V, ξ ≠ 0 → 0 < (indefinitePairing r s ξ ξ).re

/-- Definitional unfolding of `IsPositiveSubspace`. -/
theorem isPositiveSubspace_def {r s : ℕ} (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) :
    IsPositiveSubspace V ↔ ∀ ξ ∈ V, ξ ≠ 0 → 0 < (indefinitePairing r s ξ ξ).re := by rfl

@[grind =]
theorem isPositiveSubspace_iff {r s : ℕ} {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} :
    IsPositiveSubspace V ↔ ∀ ξ ∈ V, ξ ≠ 0 → 0 < (indefinitePairing r s ξ ξ).re := by rfl

/-- Intrinsic semi-positivity of a subspace `V ⊆ Fin r ⊕ Fin s → ℂ`: every `ξ ∈ V` satisfies
`0 ≤ (indefinitePairing r s ξ ξ).re`. -/
def IsSemiPositiveSubspace {r s : ℕ} (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) : Prop :=
  ∀ ξ ∈ V, 0 ≤ (indefinitePairing r s ξ ξ).re

/-- Definitional unfolding of `IsSemiPositiveSubspace`. -/
theorem isSemiPositiveSubspace_def {r s : ℕ} (V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)) :
    IsSemiPositiveSubspace V ↔ ∀ ξ ∈ V, 0 ≤ (indefinitePairing r s ξ ξ).re := by rfl

@[grind =]
theorem isSemiPositiveSubspace_iff {r s : ℕ} {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} :
    IsSemiPositiveSubspace V ↔ ∀ ξ ∈ V, 0 ≤ (indefinitePairing r s ξ ξ).re := by rfl

private lemma mul_gram_mul_conjTranspose {r s : ℕ}
    (X Y : Matrix (Fin r) (Fin r) ℂ) (A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    (X * A) * indefiniteSignature r s * (Y * B)ᴴ =
      X * (A * indefiniteSignature r s * Bᴴ) * Yᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Left multiplication by invertible `X, Y ∈ GL_r(ℂ)` preserves `IsRepOrthogonal`. -/
theorem isRepOrthogonal_mul_left_right_iff {r s : ℕ} {X Y : Matrix (Fin r) (Fin r) ℂ}
    (hX : IsUnit X.det) (hY : IsUnit Y.det) (A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepOrthogonal (X * A) (Y * B) ↔ IsRepOrthogonal A B := by
  rw [isRepOrthogonal_def, isRepOrthogonal_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [mul_gram_mul_conjTranspose, h, Matrix.mul_zero, Matrix.zero_mul]⟩
  have hYH : IsUnit Yᴴ.det := by rw [det_conjTranspose]; exact hY.star
  calc A * indefiniteSignature r s * Bᴴ
      = (X⁻¹ * X) * (A * indefiniteSignature r s * Bᴴ) * (Yᴴ * Yᴴ⁻¹) := by
        rw [nonsing_inv_mul _ hX, mul_nonsing_inv _ hYH, Matrix.one_mul, Matrix.mul_one]
    _ = X⁻¹ * ((X * A) * indefiniteSignature r s * (Y * B)ᴴ) * Yᴴ⁻¹ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Left multiplication by an invertible `X ∈ GL_r(ℂ)` preserves `IsRepPositive`. -/
theorem isRepPositive_mul_left_iff {r s : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : IsUnit X.det) (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepPositive (X * A) ↔ IsRepPositive A := by
  have hXH : IsUnit Xᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det X).mpr hX).star
  rw [isRepPositive_def, isRepPositive_def, mul_gram_mul_conjTranspose]
  have heq : X * (A * indefiniteSignature r s * Aᴴ) * Xᴴ =
      star Xᴴ * (A * indefiniteSignature r s * Aᴴ) * Xᴴ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [heq, Matrix.IsUnit.posDef_star_left_conjugate_iff hXH]

/-- Left multiplication by an invertible `X ∈ GL_r(ℂ)` preserves `IsRepSemiPositive`. -/
theorem isRepSemiPositive_mul_left_iff {r s : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : IsUnit X.det) (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepSemiPositive (X * A) ↔ IsRepSemiPositive A := by
  have hXH : IsUnit Xᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det X).mpr hX).star
  rw [isRepSemiPositive_def, isRepSemiPositive_def, mul_gram_mul_conjTranspose]
  have heq : X * (A * indefiniteSignature r s * Aᴴ) * Xᴴ =
      star Xᴴ * (A * indefiniteSignature r s * Aᴴ) * Xᴴ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [heq, Matrix.IsUnit.posSemidef_star_left_conjugate_iff hXH]

/-- Left multiplication by an invertible `X ∈ GL_r(ℂ)` preserves `IsRepNull`. -/
theorem isRepNull_mul_left_iff {r s : ℕ} {X : Matrix (Fin r) (Fin r) ℂ}
    (hX : IsUnit X.det) (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    IsRepNull (X * A) ↔ IsRepNull A := by
  rw [isRepNull_def, isRepNull_def, ← isRepOrthogonal_def, ← isRepOrthogonal_def]
  exact isRepOrthogonal_mul_left_right_iff hX hX A A

private lemma indefinitePairing_vecMul {r s : ℕ}
    (A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) (u w : Fin r → ℂ) :
    indefinitePairing r s (u ᵥ* A) (w ᵥ* B) =
      (u ᵥ* (A * indefiniteSignature r s * Bᴴ)) ⬝ᵥ star w := by
  rw [indefinitePairing_def, star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

private lemma isHermitian_repGram {r s : ℕ} (A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ) :
    (A * indefiniteSignature r s * Aᴴ).IsHermitian := by
  simp [IsHermitian, Matrix.mul_assoc]

private lemma im_star_dotProduct_mulVec_eq_zero {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    (hG : G.IsHermitian) (x : Fin r → ℂ) :
    (star x ⬝ᵥ (G *ᵥ x)).im = 0 := by
  have hG_entry : ∀ i j, star (G i j) = G j i := fun i j ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hG j) i
  have hconj : star (star x ⬝ᵥ (G *ᵥ x)) = star x ⬝ᵥ (G *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, hG_entry,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  exact Complex.conj_eq_iff_im.mp hconj

private lemma matrix_eq_zero_iff_forall_vecMul_dotProduct_star {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) :
    M = 0 ↔ ∀ u w : Fin r → ℂ, (u ᵥ* M) ⬝ᵥ star w = 0 := by
  refine ⟨fun h _ _ ↦ by simp [h], fun h ↦ ?_⟩
  ext i j
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h (Pi.single i 1) (Pi.single j 1)

/-- Representative orthogonality `IsRepOrthogonal A B` coincides with intrinsic subspace
orthogonality `IsSubspaceOrthogonal V W` whenever `A` represents `V` and `B` represents `W`. -/
theorem isRepOrthogonal_iff_isSubspaceOrthogonal {r s : ℕ}
    {V W : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} {A B : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ}
    (hA : IsGrassmannRep r s V A) (hB : IsGrassmannRep r s W B) :
    IsRepOrthogonal A B ↔ IsSubspaceOrthogonal V W := by
  rw [isGrassmannRep_def] at hA hB
  rw [isRepOrthogonal_def, matrix_eq_zero_iff_forall_vecMul_dotProduct_star,
    isSubspaceOrthogonal_def, ← hA.1, ← hB.1]
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply, forall_exists_index,
    forall_apply_eq_imp_iff, indefinitePairing_vecMul]

/-- Representative nullity `IsRepNull A` coincides with intrinsic subspace nullity
`IsNullSubspace V` whenever `A` represents `V`. -/
theorem isRepNull_iff_isNullSubspace {r s : ℕ}
    {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ}
    (hA : IsGrassmannRep r s V A) :
    IsRepNull A ↔ IsNullSubspace V := by
  rw [isRepNull_def, isNullSubspace_def, ← isRepOrthogonal_def, ← isSubspaceOrthogonal_def]
  exact isRepOrthogonal_iff_isSubspaceOrthogonal hA hA

/-- Representative positivity `IsRepPositive A` coincides with intrinsic subspace positivity
`IsPositiveSubspace V` whenever `A` represents `V`. -/
theorem isRepPositive_iff_isPositiveSubspace {r s : ℕ}
    {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ}
    (hA : IsGrassmannRep r s V A) :
    IsRepPositive A ↔ IsPositiveSubspace V := by
  rw [isGrassmannRep_def] at hA
  set G := A * indefiniteSignature r s * Aᴴ
  have hGH : G.IsHermitian := isHermitian_repGram A
  rw [isRepPositive_def, Matrix.posDef_iff_dotProduct_mulVec, isPositiveSubspace_def, ← hA.1]
  constructor
  · rintro ⟨-, hpos⟩ _ ⟨u, rfl⟩ hne
    have hu : u ≠ 0 := fun hu0 ↦ hne (by simp [hu0])
    have hsu : star u ≠ 0 := star_ne_zero.mpr hu
    have hquad : indefinitePairing r s (u ᵥ* A) (u ᵥ* A) = star (star u) ⬝ᵥ (G *ᵥ star u) := by
      rw [indefinitePairing_vecMul, star_star, Matrix.dotProduct_mulVec]
    rw [Matrix.vecMulLinear_apply, hquad]
    exact (Complex.pos_iff.mp (hpos hsu)).1
  · intro hV
    refine ⟨hGH, fun x hx ↦ ?_⟩
    have hux : star x ≠ 0 := star_ne_zero.mpr hx
    have hAx : star x ᵥ* A ≠ 0 := fun h0 ↦ hux (hA.2 (by simpa using h0))
    have hquad : star x ⬝ᵥ (G *ᵥ x) = indefinitePairing r s (star x ᵥ* A) (star x ᵥ* A) := by
      rw [indefinitePairing_vecMul, star_star, Matrix.dotProduct_mulVec]
    have hre : 0 < (star x ⬝ᵥ (G *ᵥ x)).re := by
      rw [hquad]
      exact hV (star x ᵥ* A) ⟨star x, rfl⟩ hAx
    exact Complex.pos_iff.mpr ⟨hre, (im_star_dotProduct_mulVec_eq_zero hGH x).symm⟩

/-- Representative semi-positivity `IsRepSemiPositive A` coincides with intrinsic subspace
semi-positivity `IsSemiPositiveSubspace V` whenever `A` represents `V`. -/
theorem isRepSemiPositive_iff_isSemiPositiveSubspace {r s : ℕ}
    {V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} {A : Matrix (Fin r) (Fin r ⊕ Fin s) ℂ}
    (hA : IsGrassmannRep r s V A) :
    IsRepSemiPositive A ↔ IsSemiPositiveSubspace V := by
  rw [isGrassmannRep_def] at hA
  set G := A * indefiniteSignature r s * Aᴴ
  have hGH : G.IsHermitian := isHermitian_repGram A
  rw [isRepSemiPositive_def, Matrix.posSemidef_iff_dotProduct_mulVec,
    isSemiPositiveSubspace_def, ← hA.1]
  constructor
  · rintro ⟨-, hnn⟩ _ ⟨u, rfl⟩
    have hquad : indefinitePairing r s (u ᵥ* A) (u ᵥ* A) = star (star u) ⬝ᵥ (G *ᵥ star u) := by
      rw [indefinitePairing_vecMul, star_star, Matrix.dotProduct_mulVec]
    rw [Matrix.vecMulLinear_apply, hquad]
    exact (Complex.nonneg_iff.mp (hnn (star u))).1
  · intro hV
    refine ⟨hGH, fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ (G *ᵥ x) = indefinitePairing r s (star x ᵥ* A) (star x ᵥ* A) := by
      rw [indefinitePairing_vecMul, star_star, Matrix.dotProduct_mulVec]
    have hre : 0 ≤ (star x ⬝ᵥ (G *ᵥ x)).re := by
      rw [hquad]
      exact hV (star x ᵥ* A) ⟨star x, rfl⟩
    exact Complex.nonneg_iff.mpr ⟨hre, (im_star_dotProduct_mulVec_eq_zero hGH x).symm⟩

/-- Every null subspace `K ⊆ Fin r ⊕ Fin s → ℂ` has complex dimension at most `min r s`. -/
theorem finrank_le_min_of_isNullSubspace {r s : ℕ}
    {K : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} (hK : IsNullSubspace K) :
    Module.finrank ℂ K ≤ min r s := by
  rw [isNullSubspace_def] at hK
  have hnorm_eq : ∀ ξ : K,
      ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl) ⬝ᵥ star ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl) =
        ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr) ⬝ᵥ star ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr) := by
    intro ξ
    have h0 := hK ξ ξ.2 ξ ξ.2
    rw [indefinitePairing_eq, sub_eq_zero] at h0
    exact h0
  let π₁ : K →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun ξ ↦ (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π₂ : K →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun ξ ↦ (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj₁ : Function.Injective π₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    have hinl : (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl = 0 := LinearMap.mem_ker.mp hξ
    have hdot : star ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr) ⬝ᵥ
        ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr) = 0 := by
      rw [dotProduct_comm, ← hnorm_eq ξ, hinl, zero_dotProduct]
    have hinr : (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr = 0 := dotProduct_star_self_eq_zero.mp hdot
    ext x; cases x with | inl i => exact congrFun hinl i | inr j => exact congrFun hinr j
  have hinj₂ : Function.Injective π₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    have hinr : (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inr = 0 := LinearMap.mem_ker.mp hξ
    have hdot : star ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl) ⬝ᵥ
        ((ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl) = 0 := by
      rw [dotProduct_comm, hnorm_eq ξ, hinr, zero_dotProduct]
    have hinl : (ξ : Fin r ⊕ Fin s → ℂ) ∘ Sum.inl = 0 := dotProduct_star_self_eq_zero.mp hdot
    ext x; cases x with | inl i => exact congrFun hinl i | inr j => exact congrFun hinr j
  exact le_min
    (by simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj₁)
    (by simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj₂)

/-- A null subspace `K` contained in a positive subspace `V` is necessarily trivial (`K = ⊥`). -/
theorem eq_bot_of_le_of_isNullSubspace_of_isPositiveSubspace {r s : ℕ}
    {K V : Submodule ℂ (Fin r ⊕ Fin s → ℂ)} (hKV : K ≤ V)
    (hK : IsNullSubspace K) (hV : IsPositiveSubspace V) :
    K = ⊥ := by
  rw [isNullSubspace_def] at hK
  rw [isPositiveSubspace_def] at hV
  rw [Submodule.eq_bot_iff]
  intro ξ hξK
  by_contra hne
  have hpos := hV ξ (hKV hξK) hne
  rw [hK ξ hξK ξ hξK, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Standard affine chart representative `[I_r, Z]` in `Matrix (Fin r) (Fin r ⊕ Fin s) ℂ`. -/
def affineChartRep {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin r ⊕ Fin s) ℂ :=
  Matrix.of fun i ↦ Sum.elim ((1 : Matrix (Fin r) (Fin r) ℂ) i) (Z i)

/-- Definitional unfolding of `affineChartRep`. -/
theorem affineChartRep_def {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    affineChartRep Z = Matrix.of fun i ↦ Sum.elim ((1 : Matrix (Fin r) (Fin r) ℂ) i) (Z i) := by
  rfl

@[simp, grind =]
theorem affineChartRep_apply_inl {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) (i j : Fin r) :
    affineChartRep Z i (Sum.inl j) = (1 : Matrix (Fin r) (Fin r) ℂ) i j := by
  rfl

@[simp, grind =]
theorem affineChartRep_apply_inr {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ)
    (i : Fin r) (k : Fin s) :
    affineChartRep Z i (Sum.inr k) = Z i k := by
  rfl

@[simp]
theorem vecMul_affineChartRep {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) (u : Fin r → ℂ) :
    u ᵥ* affineChartRep Z = graphVec Z u := by
  ext x
  cases x with
  | inl j =>
    have h1 : (u ᵥ* affineChartRep Z) (Sum.inl j) =
        (u ᵥ* (1 : Matrix (Fin r) (Fin r) ℂ)) j := by
      simp [Matrix.vecMul, dotProduct]
    rw [h1, Matrix.vecMul_one, graphVec_apply]
    rfl
  | inr k =>
    simp [Matrix.vecMul, dotProduct]

/-- `affineChartRep Z` is a Grassmannian representative matrix of
`rowGraphSubspace Z`. -/
theorem isGrassmannRep_affineChartRep {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    IsGrassmannRep r s (rowGraphSubspace Z) (affineChartRep Z) := by
  have hlin : (affineChartRep Z).vecMulLinear = graphVec Z :=
    LinearMap.ext (vecMul_affineChartRep Z)
  rw [isGrassmannRep_def]
  exact ⟨by rw [hlin, rowGraphSubspace_def], by rw [hlin]; exact injective_graphVec Z⟩

private lemma affineChartRep_mul_indefiniteSignature {r s : ℕ} (Z : Matrix (Fin r) (Fin s) ℂ) :
    affineChartRep Z * indefiniteSignature r s =
      Matrix.of fun i ↦ Sum.elim ((1 : Matrix (Fin r) (Fin r) ℂ) i) (-(Z i)) := by
  ext i x
  cases x with
  | inl j =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, indefiniteSignature_def, Matrix.one_apply]
  | inr k =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, indefiniteSignature_def, Matrix.one_apply]

@[simp]
theorem affineChartRep_gram {r s : ℕ} (Z W : Matrix (Fin r) (Fin s) ℂ) :
    affineChartRep Z * indefiniteSignature r s * (affineChartRep W)ᴴ = 1 - Z * Wᴴ := by
  rw [affineChartRep_mul_indefiniteSignature]
  ext i l
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]

@[simp, grind =]
theorem isRepPositive_affineChartRep_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsRepPositive (affineChartRep Z) ↔ Z ∈ typeIDomain r s := by
  rw [isRepPositive_def, affineChartRep_gram, mem_typeIDomain_iff]

@[simp, grind =]
theorem isPositiveSubspace_rowGraphSubspace_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsPositiveSubspace (rowGraphSubspace Z) ↔ Z ∈ typeIDomain r s := by
  rw [← isRepPositive_iff_isPositiveSubspace (isGrassmannRep_affineChartRep Z),
    isRepPositive_affineChartRep_iff]

@[simp, grind =]
theorem isRepSemiPositive_affineChartRep_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsRepSemiPositive (affineChartRep Z) ↔ Z ∈ closure (typeIDomain r s) := by
  rw [isRepSemiPositive_def, affineChartRep_gram, mem_closure_typeIDomain_iff]

@[simp, grind =]
theorem isSemiPositiveSubspace_rowGraphSubspace_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsSemiPositiveSubspace (rowGraphSubspace Z) ↔ Z ∈ closure (typeIDomain r s) := by
  rw [← isRepSemiPositive_iff_isSemiPositiveSubspace (isGrassmannRep_affineChartRep Z),
    isRepSemiPositive_affineChartRep_iff]

@[simp, grind =]
theorem isRepNull_affineChartRep_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsRepNull (affineChartRep Z) ↔ Z ∈ shilovBoundary r s := by
  rw [isRepNull_def, affineChartRep_gram, sub_eq_zero, eq_comm, mem_shilovBoundary_iff]

@[simp, grind =]
theorem isNullSubspace_rowGraphSubspace_iff {r s : ℕ} {Z : Matrix (Fin r) (Fin s) ℂ} :
    IsNullSubspace (rowGraphSubspace Z) ↔ Z ∈ shilovBoundary r s := by
  rw [← isRepNull_iff_isNullSubspace (isGrassmannRep_affineChartRep Z),
    isRepNull_affineChartRep_iff]

/-- Maximality of `rowGraphSubspace Z` among null subspaces when `r ≤ s`: any null subspace
`K ⊆ Fin r ⊕ Fin s → ℂ` containing `rowGraphSubspace Z` equals `rowGraphSubspace Z`. -/
theorem eq_rowGraphSubspace_of_le_of_isNullSubspace {r s : ℕ} (hrs : r ≤ s)
    {Z : Matrix (Fin r) (Fin s) ℂ} {K : Submodule ℂ (Fin r ⊕ Fin s → ℂ)}
    (hZK : rowGraphSubspace Z ≤ K) (hK : IsNullSubspace K) :
    K = rowGraphSubspace Z := by
  have hle : Module.finrank ℂ K ≤ Module.finrank ℂ (rowGraphSubspace Z) := by
    rw [finrank_rowGraphSubspace]
    exact (finrank_le_min_of_isNullSubspace hK).trans_eq (min_eq_left hrs)
  exact (Submodule.eq_of_le_of_finrank_le hZK hle).symm

/-- For `r ≤ s` and `Z ∈ shilovBoundary r s`, `rowGraphSubspace Z` is a maximal null
`r`-plane in `Fin r ⊕ Fin s → ℂ`. -/
theorem isNullSubspace_and_maximal_of_mem_shilovBoundary {r s : ℕ} (hrs : r ≤ s)
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ shilovBoundary r s) :
    IsNullSubspace (rowGraphSubspace Z) ∧
      ∀ K : Submodule ℂ (Fin r ⊕ Fin s → ℂ),
        rowGraphSubspace Z ≤ K → IsNullSubspace K → K = rowGraphSubspace Z :=
  ⟨isNullSubspace_rowGraphSubspace_iff.mpr hZ,
    fun _ hZK hK ↦ eq_rowGraphSubspace_of_le_of_isNullSubspace hrs hZK hK⟩

@[simp, grind =]
theorem isRepOrthogonal_affineChartRep_iff {r s : ℕ} {Z W : Matrix (Fin r) (Fin s) ℂ} :
    IsRepOrthogonal (affineChartRep Z) (affineChartRep W) ↔ 1 - Z * Wᴴ = 0 := by
  rw [isRepOrthogonal_def, affineChartRep_gram]

@[simp, grind =]
theorem isSubspaceOrthogonal_rowGraphSubspace_iff {r s : ℕ} {Z W : Matrix (Fin r) (Fin s) ℂ} :
    IsSubspaceOrthogonal (rowGraphSubspace Z) (rowGraphSubspace W) ↔ 1 - Z * Wᴴ = 0 := by
  rw [← isRepOrthogonal_iff_isSubspaceOrthogonal (isGrassmannRep_affineChartRep Z)
    (isGrassmannRep_affineChartRep W), isRepOrthogonal_affineChartRep_iff]

end OrthogonalGrassmannian

end Papers.arxiv_2609_06348
