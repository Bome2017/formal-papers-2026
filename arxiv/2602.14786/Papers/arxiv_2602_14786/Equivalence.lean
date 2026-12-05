module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14786/README.md.
-/

public import Papers.arxiv_2602_14786.RGlArnoldi
public import Papers.arxiv_2602_14786.SubspaceEmbedding

/-!
# Equivalence of RGl-GMRES with Classical RGMRES (Theorem 3.2)

Formalization of Section 3.3 (Theorem 3.2) of `arXiv:2602.14786v3`
(`main.tex`), built on the canonical column-stacking vectorization
isometry `Matrix.vecEuclideanEquiv` and left-multiplication endomorphism `Matrix.mulLeftLinearMap`
from `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GlobalArnoldi` and
`Module.End.krylovSubspace` from `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic`:
1. **Kronecker product and global Krylov correspondence (`\eqref{eq:vec_sys}`)**:
   $(I_s \otimes A) \mathrm{vec}(X) = \mathrm{vec}(A X)$ for rectangular and square $A$, sketched
   Frobenius inner-product and norm identities for $I_s \otimes \Theta$, and
   $\mathrm{vec}(\mathcal{K}_k(A, R_0)) = \mathcal{K}_k(I_s \otimes A, \mathrm{vec}(R_0))$.
2. **Classical RGMRES characterization**: `IsClassicalRGMRESSol` and its Petrov--Galerkin
   orthogonality characterization `isClassicalRGMRESSol_iff_sketched_orthogonal`.
3. **Theorem 3.2**: exact equivalence between `IsRGlGMRESSol` and
   `IsClassicalRGMRESSol` (`isRGlGMRESSol_iff_isClassicalRGMRESSol`), uniqueness
   `Matrix.vecEuclideanEquiv ℝ n s Xkr = 𝒳kr` under sketched injectivity
   (`vec_eq_of_isRGlGMRESSol_of_isClassicalRGMRESSol`), and automatic uniqueness when $A$ is
   invertible and $\Theta$ is an $\varepsilon$-subspace embedding
   (`unique_isRGlGMRESSol_and_isClassicalRGMRESSol_of_isUnit_of_isSubspaceEmbedding`).
4. **Non-vacuity witness**: explicit non-symmetric invertible $2 \times 2$ witness
   `exists_rglGMRES_equivalence_witness_fin_two` with a non-identity $\varepsilon$-subspace
   embedding $\Theta$ and nonzero iterate $X_1^r$.

## Main definitions

- `Papers.arxiv_2602_14786.IsClassicalRGMRESSol`: classical RGMRES residual-minimization
  predicate on $\mathcal{A} x = b$.

## Main results

- `Papers.arxiv_2602_14786.kronecker_one_left_toEuclideanLin_vec`,
  `Papers.arxiv_2602_14786.sketchedFrobeniusInner_eq_inner_kronecker`,
  `Papers.arxiv_2602_14786.sketched_norm_sq_eq_kronecker_norm_sq`,
  `Papers.arxiv_2602_14786.vec_pow_mul_eq_kronecker_pow`,
  `Papers.arxiv_2602_14786.map_globalKrylovSubspace_vecEquivEuclidean`.
- `Papers.arxiv_2602_14786.isClassicalRGMRESSol_iff_sketched_orthogonal`.
- `Papers.arxiv_2602_14786.isRGlGMRESSol_iff_isClassicalRGMRESSol`,
  `Papers.arxiv_2602_14786.vec_eq_of_isRGlGMRESSol_of_isClassicalRGMRESSol`,
  `unique_isRGlGMRESSol_and_isClassicalRGMRESSol_of_isUnit_of_isSubspaceEmbedding`.
- `Papers.arxiv_2602_14786.exists_rglGMRES_equivalence_witness_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 3.3:
  - Equation and Theorem 3.2:
    `kronecker_one_left_toEuclideanLin_vec`, `sketchedFrobeniusInner_eq_inner_kronecker`,
    `sketched_norm_sq_eq_kronecker_norm_sq`, `vec_pow_mul_eq_kronecker_pow`,
    `map_globalKrylovSubspace_vecEquivEuclidean`, `IsClassicalRGMRESSol`,
    `isRGlGMRESSol_iff_isClassicalRGMRESSol`,
    `vec_eq_of_isRGlGMRESSol_of_isClassicalRGMRESSol`,
    `unique_isRGlGMRESSol_and_isClassicalRGMRESSol_of_isUnit_of_isSubspaceEmbedding`.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Kronecker Product and Global Krylov Identities -/

section KroneckerIdentities

/-- Column-stacking Kronecker identity:
$(I_s \otimes A) \mathrm{vec}(X) = \mathrm{vec}(A X)$ (`\eqref{eq:vec_sys}`). -/
theorem kronecker_one_left_toEuclideanLin_vec {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]
    [DecidableEq n] [DecidableEq s] (A : Matrix ℓ n ℝ) (X : Matrix n s ℝ) :
    ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X) =
      Matrix.vecEuclideanEquiv ℝ ℓ s (A * X) := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.vecEuclideanEquiv_def, Matrix.vecEuclideanEquiv_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  exact (Matrix.vec_mul_eq_mulVec A X).symm

/-- Sketched Frobenius inner-product identity under structured Kronecker sketching
$\mathbf{\Theta} = I_s \otimes \Theta$:
$\langle X, Y \rangle_\Theta = \langle \mathbf{\Theta}\mathrm{vec}(X),
\mathbf{\Theta}\mathrm{vec}(Y) \rangle_2$. -/
theorem sketchedFrobeniusInner_eq_inner_kronecker {ℓ n s : Type*} [Fintype ℓ] [Fintype n]
    [Fintype s] [DecidableEq n] [DecidableEq s] (Θ : Matrix ℓ n ℝ) (X Y : Matrix n s ℝ) :
    sketchedFrobeniusInner Θ X Y =
      ⟪((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X),
        ((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s Y)⟫_ℝ := by
  rw [kronecker_one_left_toEuclideanLin_vec, kronecker_one_left_toEuclideanLin_vec,
    Matrix.inner_vecEuclideanEquiv, sketchedFrobeniusInner_eq_frobeniusInner,
    frobeniusInner_eq_inner]

/-- Sketched Frobenius norm-squared identity:
$\|\Theta X\|_F^2 = \|(I_s \otimes \Theta)\mathrm{vec}(X)\|_2^2$. -/
theorem sketched_norm_sq_eq_kronecker_norm_sq {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]
    [DecidableEq n] [DecidableEq s] (Θ : Matrix ℓ n ℝ) (X : Matrix n s ℝ) :
    ‖Θ * X‖ ^ 2 =
      ‖((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X)‖ ^ 2 := by
  rw [kronecker_one_left_toEuclideanLin_vec, Matrix.norm_vecEuclideanEquiv]

/-- Power-intertwining identity:
$\mathrm{vec}(A^j R_0) = (I_s \otimes A)^j \mathrm{vec}(R_0)$. -/
theorem vec_pow_mul_eq_kronecker_pow {n s : Type*} [Fintype n] [Fintype s] [DecidableEq n]
    [DecidableEq s] (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (j : ℕ) :
    Matrix.vecEuclideanEquiv ℝ n s (A ^ j * R₀) =
      (((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin ^ j) (Matrix.vecEuclideanEquiv ℝ n s R₀) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, mul_apply_eq_comp, ← ih,
      kronecker_one_left_toEuclideanLin_vec]

/-- Vectorization maps the global Krylov subspace $\mathcal{K}_k(A, R_0)$ onto the standard
Krylov subspace $\mathcal{K}_k(I_s \otimes A, \mathrm{vec}(R_0))$. -/
theorem map_globalKrylovSubspace_vecEquivEuclidean {n s : Type*} [Fintype n] [Fintype s]
    [DecidableEq n] [DecidableEq s] (A : Matrix n n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    (globalKrylovSubspace A R₀ k).map (Matrix.vecEuclideanEquiv ℝ n s).toLinearMap =
      Module.End.krylovSubspace ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin
        (Matrix.vecEuclideanEquiv ℝ n s R₀) k := by
  rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def, Module.End.krylovSubspace_def,
    Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    dsimp only
    change _ = Matrix.vecEuclideanEquiv ℝ n s ((Matrix.mulLeftLinearMap ℝ s A ^ j) R₀)
    rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, vec_pow_mul_eq_kronecker_pow]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(Matrix.mulLeftLinearMap ℝ s A ^ j) R₀, ⟨j, hj, rfl⟩, ?_⟩
    change Matrix.vecEuclideanEquiv ℝ n s ((Matrix.mulLeftLinearMap ℝ s A ^ j) R₀) = _
    rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, vec_pow_mul_eq_kronecker_pow]

end KroneckerIdentities

/-! ### 2. Classical RGMRES Characterization -/

section ClassicalRGMRES

/-- Predicate characterizing a classical RGMRES solution $x \in x_0 + \mathcal{K}_k(\mathcal{A},
b - \mathcal{A} x_0)$ minimizing the sketched residual norm $\|\widetilde{\Theta}(b -
\mathcal{A} x)\|_2$ over $x_0 + \mathcal{K}_k(\mathcal{A}, b - \mathcal{A} x_0)$. -/
@[expose] def IsClassicalRGMRESSol {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (𝒜 : Matrix N N ℝ) (b x₀ : EuclideanSpace ℝ N) (ΘS : Matrix M N ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ N) : Prop :=
  x - x₀ ∈ Module.End.krylovSubspace 𝒜.toEuclideanLin (b - 𝒜.toEuclideanLin x₀) k ∧
    ∀ z ∈ Module.End.krylovSubspace 𝒜.toEuclideanLin (b - 𝒜.toEuclideanLin x₀) k,
      ‖ΘS.toEuclideanLin (b - 𝒜.toEuclideanLin x)‖ ≤
        ‖ΘS.toEuclideanLin ((b - 𝒜.toEuclideanLin x₀) - 𝒜.toEuclideanLin z)‖

/-- Sketched Petrov--Galerkin characterization of classical RGMRES: $x$ is a classical RGMRES
solution iff $x - x_0 \in \mathcal{K}_k(\mathcal{A}, b - \mathcal{A} x_0)$ and
$\langle \widetilde{\Theta} \mathcal{A} z, \widetilde{\Theta} (b - \mathcal{A} x) \rangle_2 = 0$
for all $z \in \mathcal{K}_k(\mathcal{A}, b - \mathcal{A} x_0)$. -/
theorem isClassicalRGMRESSol_iff_sketched_orthogonal {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] (𝒜 : Matrix N N ℝ) (b x₀ : EuclideanSpace ℝ N) (ΘS : Matrix M N ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ N) :
    IsClassicalRGMRESSol 𝒜 b x₀ ΘS k x ↔
      x - x₀ ∈ Module.End.krylovSubspace 𝒜.toEuclideanLin (b - 𝒜.toEuclideanLin x₀) k ∧
        ∀ z ∈ Module.End.krylovSubspace 𝒜.toEuclideanLin (b - 𝒜.toEuclideanLin x₀) k,
          ⟪ΘS.toEuclideanLin (𝒜.toEuclideanLin z),
            ΘS.toEuclideanLin (b - 𝒜.toEuclideanLin x)⟫_ℝ = 0 := by
  let r₀ := b - 𝒜.toEuclideanLin x₀
  let rk := b - 𝒜.toEuclideanLin x
  refine and_congr_right fun hmem ↦ ⟨fun hmin w hw ↦ ?_, fun horth z hz ↦ ?_⟩
  · set c : ℝ := ⟪ΘS.toEuclideanLin (𝒜.toEuclideanLin w), ΘS.toEuclideanLin rk⟫_ℝ
    set d : ℝ := ‖ΘS.toEuclideanLin (𝒜.toEuclideanLin w)‖ ^ 2
    set t : ℝ := c / (d + 1)
    have hres_eq : r₀ - 𝒜.toEuclideanLin ((x - x₀) + t • w) =
        rk - t • 𝒜.toEuclideanLin w := by
      simp only [r₀, rk, map_add, map_sub, map_smul]
      abel
    have hle : ‖ΘS.toEuclideanLin rk‖ ≤
        ‖ΘS.toEuclideanLin rk - t • ΘS.toEuclideanLin (𝒜.toEuclideanLin w)‖ := by
      rw [← map_smul, ← map_sub, ← hres_eq]
      exact hmin ((x - x₀) + t • w) (Submodule.add_mem _ hmem (Submodule.smul_mem _ t hw))
    have hsq : ‖ΘS.toEuclideanLin rk‖ ^ 2 ≤
        ‖ΘS.toEuclideanLin rk - t • ΘS.toEuclideanLin (𝒜.toEuclideanLin w)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm] at hsq
    have habs : (|t| * ‖ΘS.toEuclideanLin (𝒜.toEuclideanLin w)‖) ^ 2 = t ^ 2 * d := by
      rw [mul_pow, sq_abs]
    rw [habs] at hsq
    have hd_nonneg : 0 ≤ d := sq_nonneg _
    have hquad : 2 * t * c ≤ t ^ 2 * d := by linarith
    have hmul : 2 * c ^ 2 * (d + 1) ≤ c ^ 2 * d := by
      have hpos : (0 : ℝ) < (d + 1) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hquad hpos.le
      have h2 : 2 * t * c * (d + 1) ^ 2 = 2 * c ^ 2 * (d + 1) := by
        dsimp [t]; field_simp [show d + 1 ≠ 0 by linarith]
      have h3 : t ^ 2 * d * (d + 1) ^ 2 = c ^ 2 * d := by
        dsimp [t]; field_simp [show d + 1 ≠ 0 by linarith]
      linarith
    nlinarith [sq_nonneg c]
  · let w := z - (x - x₀)
    have hw : w ∈ Module.End.krylovSubspace 𝒜.toEuclideanLin r₀ k := Submodule.sub_mem _ hz hmem
    have hres_eq : ΘS.toEuclideanLin (r₀ - 𝒜.toEuclideanLin z) =
        ΘS.toEuclideanLin rk + -(ΘS.toEuclideanLin (𝒜.toEuclideanLin w)) := by
      simp only [r₀, rk, w, map_sub]
      abel
    have hinner0 :
        ⟪ΘS.toEuclideanLin rk, -(ΘS.toEuclideanLin (𝒜.toEuclideanLin w))⟫_ℝ = 0 := by
      rw [inner_neg_right, real_inner_comm, horth w hw, neg_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (ΘS.toEuclideanLin rk) (-(ΘS.toEuclideanLin (𝒜.toEuclideanLin w))) hinner0
    rw [← hres_eq, norm_neg] at hpyth
    have hsq : ‖ΘS.toEuclideanLin rk‖ ^ 2 ≤ ‖ΘS.toEuclideanLin (r₀ - 𝒜.toEuclideanLin z)‖ ^ 2 := by
      rw [sq, sq, hpyth]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end ClassicalRGMRES

/-! ### 3. Theorem 3.2: Equivalence Between RGl-GMRES and Classical RGMRES -/

section EquivalenceTheorem

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s] [DecidableEq n] [DecidableEq s]

/-- **Theorem 3.2 (`\label{thm:equivalence}`, variational equivalence)**: $X_k^r$ is an RGl-GMRES
solution for $A X = B$ with sketching matrix $\Theta$ iff $\mathrm{vec}(X_k^r)$ is a classical
RGMRES solution for $(I_s \otimes A) \mathcal{X} = \mathrm{vec}(B)$ with structured sketching
matrix $I_s \otimes \Theta$. -/
theorem isRGlGMRESSol_iff_isClassicalRGMRESSol (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ)
    (Θ : Matrix ℓ n ℝ) (k : ℕ) (Xkr : Matrix n s ℝ) :
    IsRGlGMRESSol A B X₀ Θ k Xkr ↔
      IsClassicalRGMRESSol ((1 : Matrix s s ℝ) ⊗ₖ A) (Matrix.vecEuclideanEquiv ℝ n s B)
        (Matrix.vecEuclideanEquiv ℝ n s X₀) ((1 : Matrix s s ℝ) ⊗ₖ Θ) k
        (Matrix.vecEuclideanEquiv ℝ n s Xkr) := by
  have hr₀ :
      Matrix.vecEuclideanEquiv ℝ n s B -
          ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X₀) =
        Matrix.vecEuclideanEquiv ℝ n s (B - A * X₀) := by
    rw [kronecker_one_left_toEuclideanLin_vec, ← map_sub]
  have hK :
      Module.End.krylovSubspace ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin
          (Matrix.vecEuclideanEquiv ℝ n s B -
            ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X₀)) k =
        (globalKrylovSubspace A (B - A * X₀) k).map
          (Matrix.vecEuclideanEquiv ℝ n s).toLinearMap := by
    rw [hr₀, map_globalKrylovSubspace_vecEquivEuclidean]
  have hnorm_res :
      ‖((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin
          (Matrix.vecEuclideanEquiv ℝ n s B -
            ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s Xkr))‖ =
        ‖Θ * (B - A * Xkr)‖ := by
    rw [kronecker_one_left_toEuclideanLin_vec, ← map_sub, kronecker_one_left_toEuclideanLin_vec,
      Matrix.norm_vecEuclideanEquiv]
  have hnorm_cand : ∀ Z : Matrix n s ℝ,
      ‖((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin
          ((Matrix.vecEuclideanEquiv ℝ n s B -
              ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X₀)) -
            ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s Z))‖ =
        ‖Θ * ((B - A * X₀) - A * Z)‖ := by
    intro Z
    rw [hr₀, kronecker_one_left_toEuclideanLin_vec, ← map_sub,
      kronecker_one_left_toEuclideanLin_vec, Matrix.norm_vecEuclideanEquiv]
  rw [IsClassicalRGMRESSol, hK, hnorm_res]
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [← map_sub]
      exact Submodule.mem_map_of_mem hmem
    · rintro _ ⟨Z, hZ, rfl⟩
      change ‖Θ * (B - A * Xkr)‖ ≤
        ‖((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin
          ((Matrix.vecEuclideanEquiv ℝ n s B -
              ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s X₀)) -
            ((1 : Matrix s s ℝ) ⊗ₖ A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s Z))‖
      rw [hnorm_cand Z]
      exact hmin Z hZ
  · rintro ⟨hmem, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [← map_sub] at hmem
      obtain ⟨W, hW, hWeq⟩ := Submodule.mem_map.mp hmem
      have hEq : W = Xkr - X₀ := (Matrix.vecEuclideanEquiv ℝ n s).injective hWeq
      rwa [← hEq]
    · intro Z hZ
      have hle := hmin (Matrix.vecEuclideanEquiv ℝ n s Z) (Submodule.mem_map_of_mem hZ)
      rwa [hnorm_cand Z] at hle

/-- **Theorem 3.2 (`\label{thm:equivalence}`, iterate equality)**: whenever $Z \mapsto \Theta A Z$
is injective on $\mathcal{K}_k(A, B - A X_0)$, every RGl-GMRES solution $X_k^r$ and every
classical RGMRES solution $\mathcal{X}_k^r$ for the vectorized system satisfy
$\mathrm{vec}(X_k^r) = \mathcal{X}_k^r$. -/
theorem vec_eq_of_isRGlGMRESSol_of_isClassicalRGMRESSol {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ}
    {Θ : Matrix ℓ n ℝ} {k : ℕ} {Xkr : Matrix n s ℝ} {𝒳kr : EuclideanSpace ℝ (s × n)}
    (hinj : ∀ Z ∈ globalKrylovSubspace A (B - A * X₀) k, Θ * (A * Z) = 0 → Z = 0)
    (hRGl : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hCl : IsClassicalRGMRESSol ((1 : Matrix s s ℝ) ⊗ₖ A) (Matrix.vecEuclideanEquiv ℝ n s B)
      (Matrix.vecEuclideanEquiv ℝ n s X₀) ((1 : Matrix s s ℝ) ⊗ₖ Θ) k 𝒳kr) :
    Matrix.vecEuclideanEquiv ℝ n s Xkr = 𝒳kr := by
  set Ykr : Matrix n s ℝ := (Matrix.vecEuclideanEquiv ℝ n s).symm 𝒳kr
  have hY_vec : Matrix.vecEuclideanEquiv ℝ n s Ykr = 𝒳kr :=
    (Matrix.vecEuclideanEquiv ℝ n s).apply_symm_apply 𝒳kr
  have hY_RGl : IsRGlGMRESSol A B X₀ Θ k Ykr :=
    (isRGlGMRESSol_iff_isClassicalRGMRESSol A B X₀ Θ k Ykr).mpr (hY_vec.symm ▸ hCl)
  obtain ⟨hX_mem, hX_orth⟩ := (isRGlGMRESSol_iff_isSketchedOrthogonal A B X₀ Θ k Xkr).mp hRGl
  obtain ⟨hY_mem, hY_orth⟩ := (isRGlGMRESSol_iff_isSketchedOrthogonal A B X₀ Θ k Ykr).mp hY_RGl
  let Z : Matrix n s ℝ := Xkr - Ykr
  have hZ_mem : Z ∈ globalKrylovSubspace A (B - A * X₀) k := by
    have hsub : Z = (Xkr - X₀) - (Ykr - X₀) := by simp [Z]
    rw [hsub]
    exact Submodule.sub_mem _ hX_mem hY_mem
  have h1 : ⟪Θ * (A * Z), Θ * (B - A * Xkr)⟫_ℝ = 0 := by
    rw [← frobeniusInner_eq_inner]
    exact (isSketchedOrthogonal_iff _ _ _).mp (hX_orth Z hZ_mem)
  have h2 : ⟪Θ * (A * Z), Θ * (B - A * Ykr)⟫_ℝ = 0 := by
    rw [← frobeniusInner_eq_inner]
    exact (isSketchedOrthogonal_iff _ _ _).mp (hY_orth Z hZ_mem)
  have hself : ⟪Θ * (A * Z), Θ * (A * Z)⟫_ℝ = 0 := by
    have hdiff : Θ * (A * Z) = Θ * (B - A * Ykr) - Θ * (B - A * Xkr) := by
      simp only [Z, Matrix.mul_sub]
      abel
    calc
      ⟪Θ * (A * Z), Θ * (A * Z)⟫_ℝ
          = ⟪Θ * (A * Z), Θ * (B - A * Ykr) - Θ * (B - A * Xkr)⟫_ℝ := by rw [← hdiff]
      _ = ⟪Θ * (A * Z), Θ * (B - A * Ykr)⟫_ℝ - ⟪Θ * (A * Z), Θ * (B - A * Xkr)⟫_ℝ :=
            inner_sub_right _ _ _
      _ = 0 := by rw [h2, h1, sub_self]
  have hΘAZ : Θ * (A * Z) = 0 := inner_self_eq_zero.mp hself
  have hZ0 : Z = 0 := hinj Z hZ_mem hΘAZ
  have hXY : Xkr = Ykr := sub_eq_zero.mp hZ0
  rw [hXY, hY_vec]

omit [Fintype s] [DecidableEq s] in
private lemma colVec_pow_mul {A : Matrix n n ℝ} {R₀ : Matrix n s ℝ} (j : s) (r : ℕ) :
    colVec (A ^ r * R₀) j = (A.toEuclideanLin ^ r) (colVec R₀ j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, colVec_mul, ih, mul_apply_eq_comp]

omit [Fintype s] [DecidableEq s] in
private lemma colVec_mem_krylovSubspace_of_mem_globalKrylovSubspace {A : Matrix n n ℝ}
    {R₀ W : Matrix n s ℝ} {m : ℕ} (hW : W ∈ globalKrylovSubspace A R₀ m) (j : s) :
    colVec W j ∈ Module.End.krylovSubspace A.toEuclideanLin (colVec R₀ j) m := by
  rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def] at hW
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hW
  · rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, colVec_pow_mul]
    exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin (colVec R₀ j) hr
  · have h0 : colVec (0 : Matrix n s ℝ) j = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      simp
    rw [h0]
    exact Submodule.zero_mem _
  · intro U V _ _ hU hV
    have hadd : colVec (U + V) j = colVec U j + colVec V j := by
      apply WithLp.ofLp_injective 2
      ext i
      simp
    rw [hadd]
    exact Submodule.add_mem _ hU hV
  · intro c U _ hU
    have hsmul : colVec (c • U) j = c • colVec U j := by
      apply WithLp.ofLp_injective 2
      ext i
      simp
    rw [hsmul]
    exact Submodule.smul_mem _ c hU

/-- **Theorem 3.2 (uniqueness under nonsingularity and subspace embedding)**: if $A$ is invertible
and $\Theta$ is an $\varepsilon$-subspace embedding for
$\bigsqcup_{j} \mathcal{K}_{k+1}(A, (B - A X_0)_{\bullet, j})$, then the sketched injectivity
condition holds automatically and every RGl-GMRES iterate $X_k^r$ and classical RGMRES iterate
$\mathcal{X}_k^r$ satisfy $\mathrm{vec}(X_k^r) = \mathcal{X}_k^r$. -/
theorem unique_isRGlGMRESSol_and_isClassicalRGMRESSol_of_isUnit_of_isSubspaceEmbedding
    {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ} {Θ : Matrix ℓ n ℝ} {ε : ℝ} {k : ℕ}
    {Xkr : Matrix n s ℝ} {𝒳kr : EuclideanSpace ℝ (s × n)}
    (hA : IsUnit A)
    (hΘ : Θ.IsSubspaceEmbedding
      (⨆ j : s, Module.End.krylovSubspace A.toEuclideanLin (colVec (B - A * X₀) j) (k + 1)) ε)
    (hRGl : IsRGlGMRESSol A B X₀ Θ k Xkr)
    (hCl : IsClassicalRGMRESSol ((1 : Matrix s s ℝ) ⊗ₖ A) (Matrix.vecEuclideanEquiv ℝ n s B)
      (Matrix.vecEuclideanEquiv ℝ n s X₀) ((1 : Matrix s s ℝ) ⊗ₖ Θ) k 𝒳kr) :
    Matrix.vecEuclideanEquiv ℝ n s Xkr = 𝒳kr := by
  refine vec_eq_of_isRGlGMRESSol_of_isClassicalRGMRESSol (fun Z hZ hΘAZ ↦ ?_) hRGl hCl
  have hAZ_mem : A * Z ∈ globalKrylovSubspace A (B - A * X₀) (k + 1) :=
    mul_mem_globalKrylovSubspace_succ hZ
  have hAZ0 : A * Z = 0 := by
    ext i j
    have hcol_mem :
        colVec (A * Z) j ∈
          ⨆ t : s, Module.End.krylovSubspace A.toEuclideanLin (colVec (B - A * X₀) t) (k + 1) :=
      Submodule.mem_iSup_of_mem j
        (colVec_mem_krylovSubspace_of_mem_globalKrylovSubspace hAZ_mem j)
    have hlo := hΘ.le_norm_sq hcol_mem
    have hΘcol : Θ.toEuclideanLin (colVec (A * Z) j) = 0 := by
      rw [← colVec_mul, hΘAZ]
      apply WithLp.ofLp_injective 2
      ext r
      simp
    have hzero : ‖Θ.toEuclideanLin (colVec (A * Z) j)‖ ^ 2 = 0 := by simp [hΘcol]
    rw [hzero] at hlo
    have hnorm0 : ‖colVec (A * Z) j‖ = 0 := by
      have hpos : 0 < 1 - ε := hΘ.one_sub_pos
      have hsq0 : ‖colVec (A * Z) j‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hvec0 : colVec (A * Z) j = 0 := norm_eq_zero.mp hnorm0
    simpa only [colVec_ofLp, WithLp.ofLp_zero, Pi.zero_apply, Matrix.zero_apply] using
      congrFun (congrArg WithLp.ofLp hvec0) i
  have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  calc
    Z = 1 * Z := (Matrix.one_mul Z).symm
    _ = (A⁻¹ * A) * Z := by rw [hAinv]
    _ = A⁻¹ * (A * Z) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hAZ0, Matrix.mul_zero]

end EquivalenceTheorem

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete non-vacuity witness for Theorem 3.2 on `Fin 2`: a non-symmetric invertible
$2 \times 2$ matrix $A$, a non-identity $\varepsilon$-subspace embedding $\Theta =
\mathrm{diag}(1, 1/2)$ ($\varepsilon = 3/4 \in [0, 1)$), $B = I_2$, $X_0 = 0$, and $k = 1$,
together with explicit nonzero iterates $X_1^r = \frac{5}{9} I_2$ and $\mathcal{X}_1^r$ satisfying
`IsRGlGMRESSol`, `IsClassicalRGMRESSol`, and $\mathrm{vec}(X_1^r) = \mathcal{X}_1^r$. -/
theorem exists_rglGMRES_equivalence_witness_fin_two :
    ∃ (A B X₀ Θ Xkr : Matrix (Fin 2) (Fin 2) ℝ) (𝒳kr : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      A ≠ Aᵀ ∧ IsUnit A ∧ Θ ≠ 1 ∧
        (∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ Θ.IsSubspaceEmbedding ⊤ ε) ∧
        Xkr ≠ 0 ∧
        IsRGlGMRESSol A B X₀ Θ 1 Xkr ∧
        IsClassicalRGMRESSol ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A)
          (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) B)
          (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) X₀)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Θ) 1 𝒳kr ∧
        Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) Xkr = 𝒳kr := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (2⁻¹ : ℝ)]
  let Xkr : Matrix (Fin 2) (Fin 2) ℝ := (5 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let 𝒳kr : EuclideanSpace ℝ (Fin 2 × Fin 2) := Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) Xkr
  have hAsym : A ≠ Aᵀ := by
    intro h
    have h01 : (1 : ℝ) = 0 := by simpa [A] using congrFun (congrFun h 0) 1
    norm_num at h01
  have hAunit : IsUnit A := by
    let Ainv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    have hmul1 : A * Ainv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
    have hmul2 : Ainv * A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨⟨A, Ainv, hmul1, hmul2⟩, rfl⟩
  have hΘne : Θ ≠ 1 := (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).1
  have hΘemb : ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ Θ.IsSubspaceEmbedding ⊤ ε :=
    ⟨3 / 4, by norm_num, by norm_num, (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).2⟩
  have hXkr0 : Xkr ≠ 0 := by
    intro h
    have h00 : (5 / 9 : ℝ) = 0 := by simpa [Xkr] using congrFun (congrFun h 0) 0
    norm_num at h00
  have hRGl : IsRGlGMRESSol A 1 0 Θ 1 Xkr := by
    rw [isRGlGMRESSol_iff_forall_pow_isSketchedOrthogonal]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [sub_zero, Matrix.mul_zero, sub_zero, globalKrylovSubspace_def,
        Module.End.krylovSubspace_one]
      exact Submodule.smul_mem _ (5 / 9 : ℝ) (Submodule.mem_span_singleton_self _)
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [isSketchedOrthogonal_iff, frobeniusInner_eq_sum]
      simp [A, Θ, Xkr, Fin.sum_univ_two, Matrix.mul_apply]
      norm_num
  have hCl :
      IsClassicalRGMRESSol ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A)
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Θ) 1 𝒳kr :=
    (isRGlGMRESSol_iff_isClassicalRGMRESSol A 1 0 Θ 1 Xkr).mp hRGl
  exact ⟨A, 1, 0, Θ, Xkr, 𝒳kr, hAsym, hAunit, hΘne, hΘemb, hXkr0, hRGl, hCl, rfl⟩

end Witness

end Papers.arxiv_2602_14786
