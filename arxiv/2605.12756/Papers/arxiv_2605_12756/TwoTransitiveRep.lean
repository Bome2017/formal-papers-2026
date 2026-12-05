module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2605_12756.GroupOrbits

/-!
# Two-Transitive Permutation Representations, Irreducibility, and Commutants

Representation-theoretic foundations for two-transitive permutation group actions in constrained
layer-peeled next-token prediction over `Fin m` (`2 ≤ m`):

1. **Permutation representation, orbit matrices, and subspaces**: `permRep`, `orbitMat`,
   `constOneSubspace`, `zeroSumSubspaceK`, `constOneSubspaceC`, `zeroSumSubspaceC`, and real
   bridges to `permMatrix` and `orbitMatrix`.
2. **Irreducibility of the zero-sum standard module**: direct-sum splitting
   $\mathbb{C}^m = \mathbb{C}\boldsymbol{1}_m \oplus \mathcal{V}_0$, $G$-invariance of both
   summands, and irreducibility of $\mathcal{V}_0$ under any $2$-transitive action.
3. **Two-orbit commutant characterization**: every matrix commuting with all `permRep g` has the
   form $(a - b) I_m + b \boldsymbol{1}_m \boldsymbol{1}_m^\top$ and acts as the scalar $(a - b)$
   on $\mathcal{V}_0$.
4. **Gram identities and zero-sum orthonormal extensions**: kernel and trace of
   `orbitMat v * (orbitMat v)ᴴ`, extended orthonormal basis `zeroSumExtendedBasis`, and projection
   identity `U * Uᵀ = 1 - m⁻¹ • allOnesMatrix`.

## Main declarations

- `permRep`, `permRep_def`, `permRep_apply`, `permRep_one`, `permRep_mul`, `permRep_inv`,
  `permRep_transpose`, `permRep_conjTranspose`, `permRep_mulVec`, `permRep_vec_const_one`,
  `permRep_real_eq_permMatrix`, `orbitMat`, `orbitMat_def`, `orbitMat_apply`,
  `orbitMat_real_eq_orbitMatrix`, `constOneSubspace`, `zeroSumSubspaceK`, `constOneSubspaceC`,
  `zeroSumSubspaceC`.
- `isCompl_constOneSubspace_zeroSumSubspaceK`, `isCompl_constOneSubspaceC_zeroSumSubspaceC`,
  `permRep_mulVec_mem_constOneSubspace`, `permRep_mulVec_mem_constOneSubspaceC`,
  `permRep_mulVec_mem_zeroSumSubspaceK`, `permRep_mulVec_mem_zeroSumSubspaceC`,
  `eq_top_of_invariant_zeroSumSubspaceK`, `eq_top_of_invariant_zeroSumSubspaceC`,
  `eq_bot_or_eq_top_of_invariant_zeroSumSubspaceC`.
- `two_orbit_matrix_form`, `two_orbit_matrix_form_conj`.
- `permRep_mul_gram_orbitMat`, `gram_orbitMat_mulVec_const_one`, `trace_gram_orbitMat`,
  `allOnesMatrix_mul_eq_zero_of_colSum`, `transpose_mul_allOnesMatrix_eq_zero_of_colSum`,
  `zeroSumExtendedBasis`, `zeroSumExtendedBasis_apply`, `mul_transpose_eq_sub_inv_allOnesMatrix`,
  `exists_zeroSum_orthonormal_cols`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):

- `\label{lem:irreducibility_2_transitive_action}`:
  `isCompl_constOneSubspaceC_zeroSumSubspaceC`,
  `permRep_mulVec_mem_constOneSubspaceC`,
  `permRep_mulVec_mem_zeroSumSubspaceC`,
  `eq_top_of_invariant_zeroSumSubspaceC`,
  `eq_bot_or_eq_top_of_invariant_zeroSumSubspaceC`.
- `\label{lem:two_orbit_matrix_form}`:
  `two_orbit_matrix_form`, `two_orbit_matrix_form_conj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped InnerProductSpace Matrix

/-! ### 1. Permutation Representation, Orbit Matrices, and Subspaces -/

section PermRepDefs

/-- Permutation matrix `permRep g` implementing the action `g • ·` on `Fin m` over `𝕜`, sending
the `j`-th standard basis vector to the `(g • j)`-th standard basis vector. -/
def permRep {G : Type*} {m : ℕ} [SMul G (Fin m)] {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (g : G) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ if i = g • j then 1 else 0

theorem permRep_def {G : Type*} {m : ℕ} [SMul G (Fin m)] {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) = Matrix.of fun i j ↦ if i = g • j then 1 else 0 := rfl

@[simp, grind =]
theorem permRep_apply {G : Type*} {m : ℕ} [SMul G (Fin m)] {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (g : G) (i j : Fin m) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) i j = if i = g • j then 1 else 0 := rfl

/-- Matrix whose `g`-th column is the action of `g` on `v : Fin m → 𝕜`, with `(i, g)` entry
`v (g⁻¹ • i)`. -/
def orbitMat {G : Type*} {m : ℕ} [Inv G] [SMul G (Fin m)] {𝕜 : Type*} (v : Fin m → 𝕜) :
    Matrix (Fin m) G 𝕜 :=
  Matrix.of fun i g ↦ v (g⁻¹ • i)

theorem orbitMat_def {G : Type*} {m : ℕ} [Inv G] [SMul G (Fin m)] {𝕜 : Type*} (v : Fin m → 𝕜) :
    (orbitMat v : Matrix (Fin m) G 𝕜) = Matrix.of fun i g ↦ v (g⁻¹ • i) := rfl

@[simp, grind =]
theorem orbitMat_apply {G : Type*} {m : ℕ} [Inv G] [SMul G (Fin m)] {𝕜 : Type*}
    (v : Fin m → 𝕜) (i : Fin m) (g : G) :
    (orbitMat v : Matrix (Fin m) G 𝕜) i g = v (g⁻¹ • i) := rfl

end PermRepDefs

section PermRepAlgebra

variable {G : Type*} {m : ℕ} [Group G] [MulAction G (Fin m)]

/-- The permutation matrix of the identity element is the identity matrix. -/
@[simp]
theorem permRep_one {𝕜 : Type*} [Zero 𝕜] [One 𝕜] :
    (permRep (1 : G) : Matrix (Fin m) (Fin m) 𝕜) = 1 := by ext i j; simp [Matrix.one_apply]

/-- The permutation representation is a multiplicative group homomorphism into `m × m` matrices. -/
@[simp]
theorem permRep_mul {𝕜 : Type*} [NonAssocSemiring 𝕜] (g h : G) :
    (permRep (g * h) : Matrix (Fin m) (Fin m) 𝕜) = permRep g * permRep h := by
  ext i j; rw [permRep_apply, Matrix.mul_apply, mul_smul]; symm
  exact (Finset.sum_eq_single (h • j) (fun _ _ hk ↦ by simp [permRep_apply, hk])
    fun hk ↦ absurd (Finset.mem_univ _) hk).trans (by simp [permRep_apply])

/-- Transposing `permRep g` yields `permRep g⁻¹`. -/
@[simp]
theorem permRep_transpose {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜)ᵀ = permRep g⁻¹ := by
  ext i j
  have hiff (a b : Fin m) : (a = g⁻¹ • b) ↔ (b = g • a) := by rw [eq_comm, inv_smul_eq_iff, eq_comm]
  simp only [Matrix.transpose_apply, permRep_apply, hiff]

/-- Conjugate-transposing `permRep g` yields `permRep g⁻¹`. -/
@[simp]
theorem permRep_conjTranspose {𝕜 : Type*} [NonAssocSemiring 𝕜] [StarRing 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜)ᴴ = permRep g⁻¹ := by
  ext i j
  have hiff (a b : Fin m) : (a = g⁻¹ • b) ↔ (b = g • a) := by rw [eq_comm, inv_smul_eq_iff, eq_comm]
  simp only [Matrix.conjTranspose_apply, permRep_apply, hiff]; split_ifs <;> simp

/-- Inverting `permRep g` over a commutative ring yields `permRep g⁻¹`. -/
@[simp]
theorem permRep_inv {𝕜 : Type*} [CommRing 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜)⁻¹ = permRep g⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← permRep_mul, mul_inv_cancel, permRep_one])

/-- Left multiplication by `permRep g` permutes coordinates by `i ↦ x (g⁻¹ • i)`. -/
@[simp]
theorem permRep_mulVec {𝕜 : Type*} [Semiring 𝕜] (g : G) (x : Fin m → 𝕜) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ x = fun i ↦ x (g⁻¹ • i) := by
  ext i; rw [Matrix.mulVec, dotProduct]
  exact (Finset.sum_eq_single (g⁻¹ • i)
    (fun _ _ hj ↦ by
      simp [permRep_apply, show i ≠ g • _ from fun h ↦ hj (by rw [h, inv_smul_smul])])
    fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp [permRep_apply])

/-- The all-ones vector is fixed by every permutation matrix `permRep g`. -/
theorem permRep_vec_const_one {𝕜 : Type*} [Semiring 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ (fun _ ↦ (1 : 𝕜)) = fun _ ↦ 1 := by simp

/-- Permutation matrices preserve the sum of coordinates of any vector. -/
theorem sum_permRep_mulVec {𝕜 : Type*} [Semiring 𝕜] (g : G) (x : Fin m → 𝕜) :
    ∑ i : Fin m, ((permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ x) i = ∑ i : Fin m, x i := by
  simp_rw [permRep_mulVec]; exact Equiv.sum_comp (MulAction.toPerm g⁻¹) x

/-- Commutation `permRep g * T = T * permRep g` holds if and only if `T` is diagonally invariant
under `g`: `T (g • i) (g • j) = T i j`. -/
theorem permRep_mul_comm_iff {𝕜 : Type*} [Semiring 𝕜] (g : G) (T : Matrix (Fin m) (Fin m) 𝕜) :
    permRep g * T = T * permRep g ↔ ∀ i j : Fin m, T (g • i) (g • j) = T i j := by
  have hL (i j : Fin m) : ((permRep g : Matrix (Fin m) (Fin m) 𝕜) * T) i j = T (g⁻¹ • i) j := by
    rw [Matrix.mul_apply]
    exact (Finset.sum_eq_single (g⁻¹ • i)
      (fun _ _ hk ↦ by
        simp [permRep_apply, show i ≠ g • _ from fun h ↦ hk (by rw [h, inv_smul_smul])])
      fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp [permRep_apply])
  have hR (i j : Fin m) : (T * (permRep g : Matrix (Fin m) (Fin m) 𝕜)) i j = T i (g • j) := by
    rw [Matrix.mul_apply]
    exact (Finset.sum_eq_single (g • j) (fun _ _ hk ↦ by simp [permRep_apply, hk])
      fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp [permRep_apply])
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ by
    rw [hL, hR, ← h (g⁻¹ • i) j, smul_inv_smul]⟩
  have hij := congrFun (congrFun h (g • i)) j
  rwa [hL, hR, inv_smul_smul, eq_comm] at hij

/-- Right-multiplying `Matrix.allOnesMatrix` by `permRep g` leaves it unchanged. -/
theorem allOnesMatrix_mul_permRep {𝕜 : Type*} [Semiring 𝕜] (g : G) :
    (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) 𝕜) * permRep g =
      Matrix.allOnesMatrix (Fin m) (Fin m) := by
  ext i j; rw [Matrix.mul_apply]
  exact (Finset.sum_eq_single (g • j) (fun _ _ hk ↦ by simp [permRep_apply, hk])
    fun h ↦ absurd (Finset.mem_univ _) h).trans
    (by simp [Matrix.allOnesMatrix_apply, permRep_apply])

/-- Left-multiplying `Matrix.allOnesMatrix` by `permRep g` leaves it unchanged. -/
theorem permRep_mul_allOnesMatrix {𝕜 : Type*} [Semiring 𝕜] (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) * Matrix.allOnesMatrix (Fin m) (Fin m) =
      Matrix.allOnesMatrix (Fin m) (Fin m) := by
  ext i j; rw [Matrix.mul_apply]
  exact (Finset.sum_eq_single (g⁻¹ • i)
    (fun _ _ hk ↦ by
      simp [permRep_apply, show i ≠ g • _ from fun h ↦ hk (by rw [h, inv_smul_smul])])
    fun h ↦ absurd (Finset.mem_univ _) h).trans
    (by simp [Matrix.allOnesMatrix_apply, permRep_apply])

/-- Over `ℝ`, `permRep g` coincides with `permMatrix g` from `GroupOrbits.lean`. -/
theorem permRep_real_eq_permMatrix (g : G) :
    (permRep g : Matrix (Fin m) (Fin m) ℝ) = permMatrix g := rfl

/-- Over `ℝ`, `orbitMat v` coincides with `orbitMatrix v` from `GroupOrbits.lean`. -/
theorem orbitMat_real_eq_orbitMatrix (v : Fin m → ℝ) :
    (orbitMat v : Matrix (Fin m) G ℝ) = orbitMatrix v := rfl

end PermRepAlgebra

section Subspaces

/-- The one-dimensional constant-vector subspace `𝕜 · 𝟏_m` in `Fin m → 𝕜`. -/
def constOneSubspace (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) : Submodule 𝕜 (Fin m → 𝕜) :=
  Submodule.span 𝕜 {fun _ ↦ 1}

theorem constOneSubspace_def (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) :
    constOneSubspace 𝕜 m = Submodule.span 𝕜 {fun _ ↦ 1} := rfl

@[simp, grind =]
theorem mem_constOneSubspace_iff {𝕜 : Type*} [Semiring 𝕜] {m : ℕ} {x : Fin m → 𝕜} :
    x ∈ constOneSubspace 𝕜 m ↔ ∃ c : 𝕜, x = fun _ ↦ c := by
  simp only [constOneSubspace, Submodule.mem_span_singleton, eq_comm]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [funext_iff] using hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by simpa [funext_iff] using hc⟩⟩

/-- The zero-sum subspace `{y : Fin m → 𝕜 | ∑ i, y i = 0}` in `Fin m → 𝕜`. -/
def zeroSumSubspaceK (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) : Submodule 𝕜 (Fin m → 𝕜) where
  carrier := {y : Fin m → 𝕜 | ∑ i, y i = 0}
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    rw [hx, mul_zero]

theorem zeroSumSubspaceK_def (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) :
    (zeroSumSubspaceK 𝕜 m : Set (Fin m → 𝕜)) = {y : Fin m → 𝕜 | ∑ i, y i = 0} := rfl

@[simp, grind =]
theorem mem_zeroSumSubspaceK_iff {𝕜 : Type*} [Semiring 𝕜] {m : ℕ} {y : Fin m → 𝕜} :
    y ∈ zeroSumSubspaceK 𝕜 m ↔ ∑ i, y i = 0 := Iff.rfl

/-- The complex constant-vector subspace `𝒲₁ = ℂ · 𝟏_m` in `Fin m → ℂ`. -/
def constOneSubspaceC (m : ℕ) : Submodule ℂ (Fin m → ℂ) := constOneSubspace ℂ m

theorem constOneSubspaceC_def (m : ℕ) : constOneSubspaceC m = constOneSubspace ℂ m := rfl

@[simp, grind =]
theorem mem_constOneSubspaceC_iff {m : ℕ} {x : Fin m → ℂ} :
    x ∈ constOneSubspaceC m ↔ ∃ c : ℂ, x = fun _ ↦ c := mem_constOneSubspace_iff

/-- The complex zero-sum subspace `𝒱₀ = {y : Fin m → ℂ | ∑ i, y i = 0}` in `Fin m → ℂ`. -/
def zeroSumSubspaceC (m : ℕ) : Submodule ℂ (Fin m → ℂ) := zeroSumSubspaceK ℂ m

theorem zeroSumSubspaceC_def (m : ℕ) : zeroSumSubspaceC m = zeroSumSubspaceK ℂ m := rfl

@[simp, grind =]
theorem mem_zeroSumSubspaceC_iff {m : ℕ} {y : Fin m → ℂ} :
    y ∈ zeroSumSubspaceC m ↔ ∑ i, y i = 0 := Iff.rfl

end Subspaces

/-! ### 2. Irreducibility of the Standard Module for a 2-Transitive Action -/

section Irreducibility

/-- Direct-sum decomposition `(Fin m → 𝕜) = constOneSubspace 𝕜 m ⊕ zeroSumSubspaceK 𝕜 m` over any
field `𝕜` of characteristic zero. -/
theorem isCompl_constOneSubspace_zeroSumSubspaceK (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (m : ℕ) :
    IsCompl (constOneSubspace 𝕜 m) (zeroSumSubspaceK 𝕜 m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : constOneSubspace 𝕜 0 = ⊥ := eq_bot_iff.mpr fun x _ ↦ by
      rw [Submodule.mem_bot]; exact funext fun i ↦ Fin.elim0 i
    have h2 : zeroSumSubspaceK 𝕜 0 = ⊤ := eq_top_iff.mpr fun _ _ ↦ by simp
    rw [h1, h2]; exact isCompl_bot_top
  · have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro x ⟨hx1, hx0⟩
      rcases mem_constOneSubspace_iff.mp hx1 with ⟨c, rfl⟩
      change (fun _ : Fin m ↦ c) ∈ zeroSumSubspaceK 𝕜 m at hx0
      rw [mem_zeroSumSubspaceK_iff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_eq_zero,
        or_iff_right hm_ne] at hx0
      subst hx0; exact Submodule.zero_mem _
    · intro x _
      let c : 𝕜 := (∑ i : Fin m, x i) / (m : 𝕜)
      have hc : (fun _ : Fin m ↦ c) ∈ constOneSubspace 𝕜 m := mem_constOneSubspace_iff.mpr ⟨c, rfl⟩
      have hx0 : (x - fun _ : Fin m ↦ c) ∈ zeroSumSubspaceK 𝕜 m := by
        simp [c, Finset.sum_sub_distrib, mul_div_cancel₀ _ hm_ne]
      rw [show x = (fun _ ↦ c) + (x - fun _ ↦ c) from (add_sub_cancel _ _).symm]
      exact Submodule.add_mem_sup hc hx0

/-- Direct-sum decomposition `ℂ^m = 𝒲₁ ⊕ 𝒱₀` for every `m : ℕ`. -/
theorem isCompl_constOneSubspaceC_zeroSumSubspaceC (m : ℕ) :
    IsCompl (constOneSubspaceC m) (zeroSumSubspaceC m) :=
  isCompl_constOneSubspace_zeroSumSubspaceK ℂ m

section Invariance

variable {G : Type*} {m : ℕ} [Group G] [MulAction G (Fin m)]

/-- `constOneSubspace 𝕜 m` is invariant under every `permRep g`. -/
theorem permRep_mulVec_mem_constOneSubspace {𝕜 : Type*} [Semiring 𝕜] (g : G)
    {x : Fin m → 𝕜} (hx : x ∈ constOneSubspace 𝕜 m) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ x ∈ constOneSubspace 𝕜 m := by
  rcases mem_constOneSubspace_iff.mp hx with ⟨c, rfl⟩
  exact mem_constOneSubspace_iff.mpr ⟨c, by ext i; simp⟩

/-- `𝒲₁ = constOneSubspaceC m` is invariant under every `permRep g`. -/
theorem permRep_mulVec_mem_constOneSubspaceC (g : G)
    {x : Fin m → ℂ} (hx : x ∈ constOneSubspaceC m) :
    (permRep g : Matrix (Fin m) (Fin m) ℂ) *ᵥ x ∈ constOneSubspaceC m :=
  permRep_mulVec_mem_constOneSubspace g hx

/-- `zeroSumSubspaceK 𝕜 m` is invariant under every `permRep g`. -/
theorem permRep_mulVec_mem_zeroSumSubspaceK {𝕜 : Type*} [Semiring 𝕜] (g : G)
    {y : Fin m → 𝕜} (hy : y ∈ zeroSumSubspaceK 𝕜 m) :
    (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ y ∈ zeroSumSubspaceK 𝕜 m := by
  rw [mem_zeroSumSubspaceK_iff, sum_permRep_mulVec]; exact hy

/-- `𝒱₀ = zeroSumSubspaceC m` is invariant under every `permRep g`. -/
theorem permRep_mulVec_mem_zeroSumSubspaceC (g : G)
    {y : Fin m → ℂ} (hy : y ∈ zeroSumSubspaceC m) :
    (permRep g : Matrix (Fin m) (Fin m) ℂ) *ᵥ y ∈ zeroSumSubspaceC m :=
  permRep_mulVec_mem_zeroSumSubspaceK g hy

end Invariance

section IrreducibleAction

variable {G : Type*} {m : ℕ} [Group G] [Finite G] [MulAction G (Fin m)]
  [h2 : MulAction.IsMultiplyPretransitive G (Fin m) 2]

/-- **Irreducibility of the standard zero-sum module over any characteristic-zero field**:
for a $2$-transitive action on `Fin m` (`2 ≤ m`), every nonzero `G`-invariant submodule
`Y ≤ zeroSumSubspaceK 𝕜 m` equals `zeroSumSubspaceK 𝕜 m`. -/
theorem eq_top_of_invariant_zeroSumSubspaceK {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (hm : 2 ≤ m)
    {Y : Submodule 𝕜 (Fin m → 𝕜)} (hYle : Y ≤ zeroSumSubspaceK 𝕜 m)
    (hYinv : ∀ g : G, ∀ y ∈ Y, (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ y ∈ Y)
    (hYne : Y ≠ ⊥) :
    Y = zeroSumSubspaceK 𝕜 m := by
  classical
  have := Fintype.ofFinite G
  refine le_antisymm hYle ?_
  obtain ⟨y, hyY, hy0⟩ : ∃ y ∈ Y, y ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hYne ((Submodule.eq_bot_iff Y).mpr hnone)
  obtain ⟨a, hya⟩ : ∃ a : Fin m, y a ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hy0 (funext hnone)
  let Ga : Finset G := Finset.univ.filter fun g : G ↦ g • a = a
  let w : Fin m → 𝕜 := ∑ g ∈ Ga, (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ y
  have hwY : w ∈ Y := Y.sum_mem fun g _ ↦ hYinv g y hyY
  have hw_sum0 : ∑ i : Fin m, w i = 0 := mem_zeroSumSubspaceK_iff.mp (hYle hwY)
  have hwa : w a = (Ga.card : 𝕜) * y a := by
    simp only [w, Finset.sum_apply, permRep_mulVec]
    have hterm : ∀ g ∈ Ga, y (g⁻¹ • a) = y a := fun g hg ↦ by
      rw [inv_smul_eq_iff.mpr (Finset.mem_filter.mp hg).2.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hGa_pos : 0 < Ga.card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul G a⟩⟩
  have hwa_ne : w a ≠ 0 := by rw [hwa]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hGa_pos.ne') hya
  have hw_off (i j : Fin m) (hia : i ≠ a) (hja : j ≠ a) : w i = w j := by
    obtain ⟨h, hha, hhi⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hia.symm hja.symm
    have hmem_iff (g : G) : g ∈ Ga ↔ h * g ∈ Ga := by
      have hha' : h⁻¹ • a = a := inv_smul_eq_iff.mpr hha.symm
      simp only [Ga, Finset.mem_filter, Finset.mem_univ, true_and, mul_smul]
      exact ⟨fun hg ↦ by rw [hg, hha], fun hg ↦ by simpa [hha'] using congrArg (h⁻¹ • ·) hg⟩
    simp only [w, Finset.sum_apply, permRep_mulVec]
    exact Finset.sum_bij (fun g _ ↦ h * g) (fun g hg ↦ (hmem_iff g).mp hg)
      (fun _ _ _ _ hg ↦ mul_left_cancel hg)
      (fun g hg ↦ ⟨h⁻¹ * g, (hmem_iff (h⁻¹ * g)).mpr (by simpa using hg), by simp⟩)
      fun g _ ↦ by rw [← hhi, mul_inv_rev, mul_smul, inv_smul_smul]
  obtain ⟨b, hba⟩ : ∃ b : Fin m, b ≠ a := @exists_ne _ (Fin.nontrivial_iff_two_le.mpr hm) a
  let d : 𝕜 := w b
  have hwi_eq (i : Fin m) (hia : i ≠ a) : w i = d := hw_off i b hia hba
  have hm1 : ((m - 1 : ℕ) : 𝕜) * d + w a = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a)
    rwa [hw_sum0, Finset.sum_congr rfl fun i hi ↦ hwi_eq i (Finset.ne_of_mem_erase hi),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_comm] at hsplit
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hwa_ne (by simpa [hd0] using hm1)
  let c : 𝕜 := -((m : 𝕜) * d)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hm_ne hd_ne)
  let u : Fin m → Fin m → 𝕜 := fun k i ↦ (Pi.single k (1 : 𝕜) : Fin m → 𝕜) i - (m : 𝕜)⁻¹
  have hua : w = c • u a := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, u]
    by_cases hia : i = a
    · subst hia
      have hm1_cast : ((m - 1 : ℕ) : 𝕜) = (m : 𝕜) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hm1_cast] at hm1
      simp only [Pi.single_eq_same, c, eq_neg_of_add_eq_zero_right hm1]; field_simp [hm_ne]
    · rw [hwi_eq i hia, Pi.single_eq_of_ne hia]
      simp only [c, zero_sub, mul_neg, neg_mul, neg_neg]
      rw [mul_comm (m : 𝕜) d, mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
  have hua_mem : u a ∈ Y := by
    have hcu : c • u a ∈ Y := hua ▸ hwY
    simpa only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] using Y.smul_mem c⁻¹ hcu
  have hu_mem (k : Fin m) : u k ∈ Y := by
    have htrans : MulAction.IsPretransitive G (Fin m) :=
      MulAction.isPretransitive_of_is_two_pretransitive
    obtain ⟨g, hga⟩ := htrans.exists_smul_eq a k
    have hgu : (permRep g : Matrix (Fin m) (Fin m) 𝕜) *ᵥ u a = u k := by
      ext i; simp only [permRep_mulVec, u, Pi.single_apply, inv_smul_eq_iff, hga]
    exact hgu ▸ hYinv g (u a) hua_mem
  have hdiff_mem (i j : Fin m) : Pi.single i (1 : 𝕜) - Pi.single j (1 : 𝕜) ∈ Y := by
    have hsub : u i - u j = Pi.single i (1 : 𝕜) - Pi.single j (1 : 𝕜) := by ext k; simp [u]
    exact hsub ▸ Y.sub_mem (hu_mem i) (hu_mem j)
  intro z hz; rw [mem_zeroSumSubspaceK_iff] at hz
  let i₀ : Fin m := ⟨0, by omega⟩
  have hz_eq : z = ∑ i : Fin m, z i • (Pi.single i (1 : 𝕜) - Pi.single i₀ (1 : 𝕜)) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin m, z i * if k = i then (1 : 𝕜) else 0) = z k :=
      (Finset.sum_eq_single k (fun _ _ hik ↦ by simp [hik.symm])
        fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp)
    rw [h1, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rw [hz_eq]; exact Y.sum_mem fun i _ ↦ Y.smul_mem (z i) (hdiff_mem i i₀)

/-- **Irreducibility of the standard zero-sum complex module**
(`\label{lem:irreducibility_2_transitive_action}`): for a $2$-transitive action on `Fin m`
(`2 ≤ m`), every nonzero `G`-invariant complex subspace of `zeroSumSubspaceC m` equals
`zeroSumSubspaceC m`. -/
theorem eq_top_of_invariant_zeroSumSubspaceC (hm : 2 ≤ m) {Y : Submodule ℂ (Fin m → ℂ)}
    (hYle : Y ≤ zeroSumSubspaceC m)
    (hYinv : ∀ g : G, ∀ y ∈ Y, (permRep g : Matrix (Fin m) (Fin m) ℂ) *ᵥ y ∈ Y)
    (hYne : Y ≠ ⊥) :
    Y = zeroSumSubspaceC m :=
  eq_top_of_invariant_zeroSumSubspaceK hm hYle hYinv hYne

/-- Dichotomy form of irreducibility: the only `G`-invariant complex subspaces of
`zeroSumSubspaceC m` are `⊥` and `zeroSumSubspaceC m`. -/
theorem eq_bot_or_eq_top_of_invariant_zeroSumSubspaceC (hm : 2 ≤ m)
    {Y : Submodule ℂ (Fin m → ℂ)} (hYle : Y ≤ zeroSumSubspaceC m)
    (hYinv : ∀ g : G, ∀ y ∈ Y, (permRep g : Matrix (Fin m) (Fin m) ℂ) *ᵥ y ∈ Y) :
    Y = ⊥ ∨ Y = zeroSumSubspaceC m :=
  by_cases Or.inl fun hY ↦ Or.inr (eq_top_of_invariant_zeroSumSubspaceC hm hYle hYinv hY)

end IrreducibleAction

end Irreducibility

/-! ### 3. Two-Orbit Matrix Form for Commutants of 2-Transitive Representations -/

section TwoOrbitForm

variable {G : Type*} {m : ℕ} [Group G] [MulAction G (Fin m)]
  [h2 : MulAction.IsMultiplyPretransitive G (Fin m) 2]

/-- **Two-orbit form for matrices commuting with a $2$-transitive representation**
(`\label{lem:two_orbit_matrix_form}`): if `2 ≤ m` and `T` commutes with `permRep g` for all
`g : G`, then `T = (a - b) • 1 + b • allOnesMatrix` for some `a b : 𝕜`, and `T` acts on the
zero-sum subspace as the scalar `(a - b)`. -/
theorem two_orbit_matrix_form (hm : 2 ≤ m) {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin m) (Fin m) 𝕜)
    (hT : ∀ g : G, (permRep g : Matrix (Fin m) (Fin m) 𝕜) * T = T * permRep g) :
    ∃ a b : 𝕜,
      T = (a - b) • (1 : Matrix (Fin m) (Fin m) 𝕜) + b • Matrix.allOnesMatrix (Fin m) (Fin m) ∧
      ∀ y : Fin m → 𝕜, ∑ i, y i = 0 → T *ᵥ y = (a - b) • y := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, j₀] at this
  let a : 𝕜 := T i₀ i₀; let b : 𝕜 := T i₀ j₀
  have hinv (g : G) : ∀ i j : Fin m, T (g • i) (g • j) = T i j :=
    (permRep_mul_comm_iff g T).mp (hT g)
  have hdiag (i : Fin m) : T i i = a := by
    have htrans : MulAction.IsPretransitive G (Fin m) :=
      MulAction.isPretransitive_of_is_two_pretransitive
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq i₀ i; rw [← hg, hinv g i₀ i₀]
  have hoff (i j : Fin m) (hij : i ≠ j) : T i j = b := by
    obtain ⟨g, hgi, hgj⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hij₀ hij
    rw [← hgi, ← hgj, hinv g i₀ j₀]
  have hmat : T = (a - b) • (1 : Matrix (Fin m) (Fin m) 𝕜) +
      b • Matrix.allOnesMatrix (Fin m) (Fin m) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hoff i j hij, hij]
  refine ⟨a, b, hmat, fun y hy ↦ ?_⟩
  have hall : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) 𝕜) *ᵥ y = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.allOnesMatrix_apply, hy]
  rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hall,
    smul_zero, add_zero]

/-- Conjugation-invariance variant of `two_orbit_matrix_form`, assuming
`permRep g * T * (permRep g)⁻¹ = T` for all `g : G`. -/
theorem two_orbit_matrix_form_conj (hm : 2 ≤ m) {𝕜 : Type*} [CommRing 𝕜]
    (T : Matrix (Fin m) (Fin m) 𝕜)
    (hT : ∀ g : G, (permRep g : Matrix (Fin m) (Fin m) 𝕜) * T * (permRep g)⁻¹ = T) :
    ∃ a b : 𝕜,
      T = (a - b) • (1 : Matrix (Fin m) (Fin m) 𝕜) + b • Matrix.allOnesMatrix (Fin m) (Fin m) ∧
      ∀ y : Fin m → 𝕜, ∑ i, y i = 0 → T *ᵥ y = (a - b) • y := by
  refine two_orbit_matrix_form (G := G) hm T fun g ↦ ?_
  have hmul : ((permRep g : Matrix (Fin m) (Fin m) 𝕜)⁻¹ * permRep g) = 1 := by
    rw [permRep_inv, ← permRep_mul, inv_mul_cancel, permRep_one]
  simpa only [Matrix.mul_assoc, hmul, Matrix.mul_one] using
    congrArg (· * (permRep g : Matrix (Fin m) (Fin m) 𝕜)) (hT g)

end TwoOrbitForm

/-! ### 4. Gram Identities and Zero-Sum Orthonormal Extensions -/

section GramIdentities

variable {G : Type*} {m : ℕ} [Group G] [Fintype G] [MulAction G (Fin m)]

/-- Equivariance of the Gram matrix `orbitMat v * (orbitMat v)ᴴ` under `permRep h`. -/
theorem permRep_mul_gram_orbitMat {𝕜 : Type*} [RCLike 𝕜] (v : Fin m → 𝕜) (h : G) :
    (permRep h : Matrix (Fin m) (Fin m) 𝕜) * (orbitMat (G := G) v * (orbitMat (G := G) v)ᴴ) =
      (orbitMat (G := G) v * (orbitMat (G := G) v)ᴴ) * permRep h := by
  rw [permRep_mul_comm_iff]; intro i j
  simp only [Matrix.mul_apply, orbitMat_apply, Matrix.conjTranspose_apply, ← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ by simp [mul_inv_rev]

/-- For any zero-sum vector `v : Fin m → 𝕜` over an `RCLike` scalar field, the all-ones vector
lies in the kernel of `orbitMat v * (orbitMat v)ᴴ`. -/
theorem gram_orbitMat_mulVec_const_one {𝕜 : Type*} [RCLike 𝕜] {v : Fin m → 𝕜}
    (hv_sum : ∑ k, v k = 0) :
    (orbitMat (G := G) v * (orbitMat (G := G) v)ᴴ) *ᵥ (fun _ ↦ (1 : 𝕜)) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, orbitMat_apply,
    Matrix.conjTranspose_apply, mul_one, Pi.zero_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hsum : ∑ j : Fin m, v (g⁻¹ • j) = 0 := by
    simpa only [MulAction.toPerm_apply] using (Equiv.sum_comp (MulAction.toPerm g⁻¹) v).trans hv_sum
  rw [← Finset.mul_sum, ← star_sum, hsum, star_zero, mul_zero]

/-- Trace of the Gram matrix `orbitMat v * (orbitMat v)ᴴ` over `[RCLike 𝕜]`. -/
theorem trace_gram_orbitMat {𝕜 : Type*} [RCLike 𝕜] (v : Fin m → 𝕜) :
    (orbitMat (G := G) v * (orbitMat (G := G) v)ᴴ).trace =
      (((Fintype.card G : ℝ) * ∑ k : Fin m, ‖v k‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orbitMat_apply,
    Matrix.conjTranspose_apply]; rw [Finset.sum_comm]
  have hg (g : G) :
      (∑ i : Fin m, v (g⁻¹ • i) * star (v (g⁻¹ • i))) = ((∑ k : Fin m, ‖v k‖ ^ 2 : ℝ) : 𝕜) := by
    have hterm (i : Fin m) :
        v (g⁻¹ • i) * star (v (g⁻¹ • i)) = ((‖v (g⁻¹ • i)‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
    simp_rw [hterm, ← RCLike.ofReal_sum]
    exact congrArg RCLike.ofReal (Equiv.sum_comp (MulAction.toPerm g⁻¹) fun k ↦ ‖v k‖ ^ 2)
  rw [Finset.sum_congr rfl fun g _ ↦ hg g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    RCLike.ofReal_mul, RCLike.ofReal_natCast]

end GramIdentities

section ZeroSumOrthonormal

/-- Left-multiplication by `Matrix.allOnesMatrix` annihilates any matrix `U` whose columns sum to
zero. -/
theorem allOnesMatrix_mul_eq_zero_of_colSum {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (hUsum : ∀ k : Fin r, ∑ i : Fin m, U i k = 0) :
    (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) * U = 0 := by
  ext i k; simp [Matrix.mul_apply, Matrix.allOnesMatrix_apply, hUsum k]

/-- Right-multiplication of `Uᵀ` by `Matrix.allOnesMatrix` vanishes whenever `U` has zero column
sums. -/
theorem transpose_mul_allOnesMatrix_eq_zero_of_colSum {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (hUsum : ∀ k : Fin r, ∑ i : Fin m, U i k = 0) :
    Uᵀ * (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  have htr : (Matrix.allOnesMatrix (Fin m) (Fin m) : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      Matrix.allOnesMatrix (Fin m) (Fin m) := by ext i j; simp
  rw [← htr, ← Matrix.transpose_mul, allOnesMatrix_mul_eq_zero_of_colSum U hUsum,
    Matrix.transpose_zero]

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin m)` obtained by extending the `m - 1` zero-sum
orthonormal columns of `U` by `(√m)⁻¹ • 𝟏_m`. -/
noncomputable def zeroSumExtendedBasis {m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) :
    OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := by
  let w₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let u₀ : EuclideanSpace ℝ (Fin m) := (Real.sqrt m)⁻¹ • w₀
  let fam : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    if h : i.1 < m - 1 then WithLp.toLp 2 (fun r ↦ U r ⟨i.1, h⟩) else u₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hw_sq : ‖w₀‖ ^ 2 = (m : ℝ) := by simp [w₀, EuclideanSpace.norm_sq_eq]
    rw [norm_smul, ← Real.sqrt_sq (norm_nonneg w₀), hw_sq, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne']
  have hfam_ortho : Orthonormal ℝ fam := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.1 < m - 1 <;> by_cases hj : j.1 < m - 1
    · have hij_iff : (i = j) ↔ (⟨i.1, hi⟩ : Fin (m - 1)) = ⟨j.1, hj⟩ := by simp [Fin.ext_iff]
      simp only [fam, hi, hj, ↓reduceDIte, hij_iff, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm] using
        congrFun (congrFun hU ⟨i.1, hi⟩) ⟨j.1, hj⟩
    · simp only [fam, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte, u₀, w₀,
        inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_mul]
      rw [hUsum ⟨i.1, hi⟩, mul_zero]
    · simp only [fam, hi, hj, ↓reduceDIte, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceIte, u₀, w₀,
        inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_one]
      rw [hUsum ⟨j.1, hj⟩, mul_zero]
    · simp [fam, hj, show i = j from Fin.ext (by omega), hu₀_norm]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  exact (basisOfOrthonormalOfCardEqFinrank hfam_ortho hcard.symm).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hfam_ortho)

/-- Evaluation formula for the vectors of `zeroSumExtendedBasis`. -/
theorem zeroSumExtendedBasis_apply {m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) (i : Fin m) :
    zeroSumExtendedBasis hm hU hUsum i =
      if h : i.1 < m - 1 then WithLp.toLp 2 (fun r ↦ U r ⟨i.1, h⟩)
      else (Real.sqrt m)⁻¹ • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  simp [zeroSumExtendedBasis]

/-- Any `m × (m - 1)` real matrix `U` with orthonormal columns summing to zero satisfies
`U * Uᵀ = 1 - m⁻¹ • allOnesMatrix`. -/
theorem mul_transpose_eq_sub_inv_allOnesMatrix {m : ℕ} (hm : 1 ≤ m)
    {U : Matrix (Fin m) (Fin (m - 1)) ℝ} (hU : Uᵀ * U = 1)
    (hUsum : ∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) :
    U * Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
      (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
  let b := zeroSumExtendedBasis hm hU hUsum
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  ext i j
  let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
  let m' : ℕ := m - 1; have hm_eq : m' + 1 = m := by omega
  let b' := b.reindex (finCongr hm_eq).symm
  have hrepr' := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) (b'.sum_repr' ej)
  rw [Fin.sum_univ_castSucc] at hrepr'
  simp only [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hrepr'
  have hb'_cast (k : Fin m') : b' (Fin.castSucc k) = WithLp.toLp 2 (fun r ↦ U r k) := by
    have hk : ((finCongr hm_eq) (Fin.castSucc k)).1 < m - 1 := by
      simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]; exact k.2
    simp only [b', OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_symm, b,
      zeroSumExtendedBasis_apply, hk, ↓reduceDIte]
    exact PiLp.ext fun r ↦ congrArg (U r) (Fin.ext (Fin.val_castSucc k))
  have hb'_last : b' (Fin.last m') = (Real.sqrt m)⁻¹ • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    have hlast : ¬ ((finCongr hm_eq) (Fin.last m')).1 < m - 1 := by simp [m']
    simp only [b', OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_symm, b,
      zeroSumExtendedBasis_apply, hlast, ↓reduceDIte]
  have hinner_k (k : Fin m') : ⟪b' (Fin.castSucc k), ej⟫_ℝ = U j k := by
    rw [hb'_cast k]; simp only [ej, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact (Finset.sum_eq_single j (fun _ _ hlj ↦ by simp [hlj])
      fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp)
  have hinner_last :
      ⟪b' (Fin.last m'), ej⟫_ℝ * (b' (Fin.last m') : EuclideanSpace ℝ (Fin m)) i =
        (m : ℝ)⁻¹ := by
    rw [hb'_last]
    have hs : (∑ l : Fin m, Pi.single j (1 : ℝ) l) = 1 :=
      (Finset.sum_eq_single j (fun _ _ hlj ↦ by simp [hlj])
        fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp)
    simp only [ej, inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_one,
      hs, PiLp.smul_apply, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt hm_pos.le]
  simp_rw [hinner_k, hb'_cast, hinner_last] at hrepr'
  have hUUT : (U * Uᵀ) i j = ∑ k : Fin m', U j k * U i k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm, m']
  have hej_i : (ej : EuclideanSpace ℝ (Fin m)) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    simp only [ej, Matrix.one_apply, Pi.single_apply]
  rw [hUUT]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one]
  linarith [hrepr', hej_i]

/-- Existence of an `m × (m - 1)` real matrix `U` with orthonormal zero-sum columns spanning the
orthogonal complement of `𝟏_m`. -/
theorem exists_zeroSum_orthonormal_cols {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Matrix (Fin m) (Fin (m - 1)) ℝ,
      Uᵀ * U = 1 ∧ (∀ k : Fin (m - 1), ∑ i : Fin m, U i k = 0) ∧
        U * Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) -
          (m : ℝ)⁻¹ • Matrix.allOnesMatrix (Fin m) (Fin m) := by
  let w₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨0, by omega⟩) h; norm_num [w₀] at h0
  have hfin_orth : Module.finrank ℝ (ℝ ∙ w₀)ᗮ = m - 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w₀)
    rw [finrank_span_singleton hw₀_ne, finrank_euclideanSpace_fin] at this; omega
  let bV₀ := (stdOrthonormalBasis ℝ (ℝ ∙ w₀)ᗮ).reindex (finCongr hfin_orth)
  let U : Matrix (Fin m) (Fin (m - 1)) ℝ :=
    Matrix.of fun i k ↦ ((bV₀ k : (ℝ ∙ w₀)ᗮ) : EuclideanSpace ℝ (Fin m)) i
  have hU_ortho : Uᵀ * U = 1 := by
    ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, U]
    simpa only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      mul_comm] using orthonormal_iff_ite.mp bV₀.orthonormal k₁ k₂
  have hU_sum (k : Fin (m - 1)) : ∑ i : Fin m, U i k = 0 := by
    simpa only [w₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_one, U,
      Matrix.of_apply] using Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bV₀ k).property
  exact ⟨U, hU_ortho, hU_sum, mul_transpose_eq_sub_inv_allOnesMatrix hm hU_ortho hU_sum⟩

end ZeroSumOrthonormal

end Papers.arxiv_2605_12756
