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

public import Papers.arxiv_2602_14786.Equivalence

/-!
# Application of RGl-GMRES to the Continuous-Time Lyapunov Matrix Equation

Formalization of Section 4 of `arXiv:2602.14786v3` (`main.tex`), stated on the
canonical `PaperLib` carriers `Matrix.sylvesterAddLinearMap`, `Matrix.kroneckerSum`,
`Matrix.vecEuclideanEquiv`, and `Module.End.krylovSubspace`:
- Continuous-time Lyapunov operator `Matrix.sylvesterAddLinearMap A A` sending
  $X \mapsto A X + X A^T$ (`\eqref{eq:lyap_operator}`).
- Kronecker-sum matrix `Matrix.kroneckerSum A A` ($A \otimes I + I \otimes A$,
  `\eqref{eq:vec_lyap}`) and vectorization equivalence `lyapunov_eq_iff_kron`.
- Algorithm 3 (`\label{alg:glgmres-lyapunov}`, `IsLyapunovRGlGMRESSol`) and equivalence with
  classical RGMRES on the vectorized Kronecker system
  (`isLyapunovRGlGMRESSol_iff_isClassicalRGMRESSol`).
- Concrete non-degenerate $2 \times 2$ non-vacuity witness
  `exists_lyapunov_rglGMRES_witness_fin_two`.

## Main definitions

- `Papers.arxiv_2602_14786.IsLyapunovRGlGMRESSol`: Lyapunov RGl-GMRES residual-minimization
  predicate (Algorithm 3).

## Main results

- `Papers.arxiv_2602_14786.lyapunov_eq_iff_kron`: equivalence between the continuous-time
  Lyapunov equation $A X + X A^T + B B^T = 0$ and its vectorized Kronecker-sum system.
- `Papers.arxiv_2602_14786.isLyapunovRGlGMRESSol_iff_isClassicalRGMRESSol`: exact equivalence
  between Lyapunov RGl-GMRES and classical RGMRES on the vectorized Kronecker-sum system with
  structured sketching matrix $I_n \otimes \Theta$.
- `Papers.arxiv_2602_14786.exists_lyapunov_rglGMRES_witness_fin_two`: concrete $2 \times 2$
  non-vacuity witness with non-symmetric $A$, $B \neq 0$, non-identity $\varepsilon$-subspace
  embedding $\Theta$, and explicit nonzero iterates.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 4:
  - Equations (`\eqref{eq:lyapunov}`, `\eqref{eq:lyap_operator}`, `\eqref{eq:vec_lyap}`):
    `lyapunov_eq_iff_kron` (on canonical `Matrix.sylvesterAddLinearMap`, `Matrix.kroneckerSum`,
    and `Matrix.vecEuclideanEquiv`).
  - Algorithm 3: `IsLyapunovRGlGMRESSol`,
    `isLyapunovRGlGMRESSol_iff_isClassicalRGMRESSol`, `exists_lyapunov_rglGMRES_witness_fin_two`.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Section 4: Application to the Continuous-Time Lyapunov Matrix Equation -/

section Lyapunov

private lemma vec_sylvesterAdd_eq_kroneckerSum {n : Type*} [Fintype n] [DecidableEq n]
    (A X : Matrix n n ℝ) :
    Matrix.vecEuclideanEquiv ℝ n n (Matrix.sylvesterAddLinearMap A A X) =
      (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X) := by
  rw [Matrix.vecEuclideanEquiv_apply, Matrix.kroneckerRep_sylvesterAddLinearMap]

private lemma kronecker_one_left_vecEuclidean {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]
    [DecidableEq n] [DecidableEq s] (Θ : Matrix ℓ n ℝ) (Y : Matrix n s ℝ) :
    ((1 : Matrix s s ℝ) ⊗ₖ Θ).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n s Y) =
      Matrix.vecEuclideanEquiv ℝ ℓ s (Θ * Y) := by
  rw [Matrix.vecEuclideanEquiv_def Y, Matrix.vecEuclideanEquiv_def (Θ * Y), Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
    Matrix.mul_one]

/-- Equivalence between the continuous-time Lyapunov equation $A X + X A^T + B B^T = 0$
(`\eqref{eq:lyapunov}`) and its vectorized Kronecker-sum system
$(A \otimes I_n + I_n \otimes A) \mathrm{vec}(X) = \mathrm{vec}(-B B^T)$
(`\eqref{eq:vec_lyap}`). -/
theorem lyapunov_eq_iff_kron {n s : Type*} [Fintype n] [Fintype s] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n s ℝ) (X : Matrix n n ℝ) :
    A * X + X * Aᵀ + B * Bᵀ = 0 ↔
      (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X) =
        Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) := by
  rw [← vec_sylvesterAdd_eq_kroneckerSum, (Matrix.vecEuclideanEquiv ℝ n n).injective.eq_iff,
    Matrix.sylvesterAddLinearMap_apply, add_eq_zero_iff_eq_neg]

/-- Predicate characterizing a Lyapunov RGl-GMRES solution (Algorithm 3): $X - X_0 \in
\mathcal{K}_k(\mathcal{A}, R_0)$ minimizing
$\|\Theta(-B B^T - \mathcal{A}(X))\|_F$ over $X_0 + \mathcal{K}_k(\mathcal{A}, R_0)$, where
$\mathcal{A}(X) = A X + X A^T$ is `Matrix.sylvesterAddLinearMap A A` and
$R_0 = -B B^T - \mathcal{A}(X_0)$. -/
@[expose] def IsLyapunovRGlGMRESSol {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]
    (A : Matrix n n ℝ) (B : Matrix n s ℝ) (X₀ : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (k : ℕ)
    (X : Matrix n n ℝ) : Prop :=
  X - X₀ ∈
    Module.End.krylovSubspace (Matrix.sylvesterAddLinearMap A A)
      (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) k ∧
    ∀ Z ∈ Module.End.krylovSubspace (Matrix.sylvesterAddLinearMap A A)
      (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) k,
      ‖Θ * (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X)‖ ≤
        ‖Θ * ((-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) -
          Matrix.sylvesterAddLinearMap A A Z)‖

private lemma vec_pow_sylvesterAdd {n : Type*} [Fintype n] [DecidableEq n] (A R₀ : Matrix n n ℝ)
    (j : ℕ) :
    Matrix.vecEuclideanEquiv ℝ n n ((Matrix.sylvesterAddLinearMap A A ^ j) R₀) =
      ((Matrix.kroneckerSum A A).toEuclideanLin ^ j) (Matrix.vecEuclideanEquiv ℝ n n R₀) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      vec_sylvesterAdd_eq_kroneckerSum, ih]

private lemma map_sylvesterKrylovSubspace_vecEuclideanEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (A R₀ : Matrix n n ℝ) (k : ℕ) :
    (Module.End.krylovSubspace (Matrix.sylvesterAddLinearMap A A) R₀ k).map
        (Matrix.vecEuclideanEquiv ℝ n n).toLinearMap =
      Module.End.krylovSubspace (Matrix.kroneckerSum A A).toEuclideanLin
        (Matrix.vecEuclideanEquiv ℝ n n R₀) k := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (vec_pow_sylvesterAdd A R₀ j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(Matrix.sylvesterAddLinearMap A A ^ j) R₀, ⟨j, hj, rfl⟩, vec_pow_sylvesterAdd A R₀ j⟩

/-- **Lyapunov RGl-GMRES equivalence (Section 4, Algorithm 3)**: $X$ is a Lyapunov RGl-GMRES
solution for $A X + X A^T + B B^T = 0$ with sketching matrix $\Theta$ iff $\mathrm{vec}(X)$ is a
classical RGMRES solution for $(A \otimes I_n + I_n \otimes A) x = \mathrm{vec}(-B B^T)$ with
structured sketching matrix $I_n \otimes \Theta$. -/
theorem isLyapunovRGlGMRESSol_iff_isClassicalRGMRESSol {ℓ n s : Type*} [Fintype ℓ] [Fintype n]
    [Fintype s] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n s ℝ) (X₀ : Matrix n n ℝ)
    (Θ : Matrix ℓ n ℝ) (k : ℕ) (X : Matrix n n ℝ) :
    IsLyapunovRGlGMRESSol A B X₀ Θ k X ↔
      IsClassicalRGMRESSol (Matrix.kroneckerSum A A)
        (Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)))
        (Matrix.vecEuclideanEquiv ℝ n n X₀)
        ((1 : Matrix n n ℝ) ⊗ₖ Θ) k (Matrix.vecEuclideanEquiv ℝ n n X) := by
  have hr₀ :
      Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
          (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X₀) =
        Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) := by
    rw [← vec_sylvesterAdd_eq_kroneckerSum, ← map_sub]
  have hK :
      Module.End.krylovSubspace (Matrix.kroneckerSum A A).toEuclideanLin
        (Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
          (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X₀)) k =
      (Module.End.krylovSubspace (Matrix.sylvesterAddLinearMap A A)
        (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) k).map
          (Matrix.vecEuclideanEquiv ℝ n n).toLinearMap := by
    rw [hr₀, map_sylvesterKrylovSubspace_vecEuclideanEquiv]
  have hnorm_res :
      ‖((1 : Matrix n n ℝ) ⊗ₖ Θ).toEuclideanLin
          (Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
            (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X))‖ =
        ‖Θ * (-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X)‖ := by
    rw [← vec_sylvesterAdd_eq_kroneckerSum, ← map_sub, kronecker_one_left_vecEuclidean,
      Matrix.norm_vecEuclideanEquiv]
  have hnorm_cand : ∀ Z : Matrix n n ℝ,
      ‖((1 : Matrix n n ℝ) ⊗ₖ Θ).toEuclideanLin
          ((Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
              (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X₀)) -
            (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n Z))‖ =
        ‖Θ * ((-(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀) -
          Matrix.sylvesterAddLinearMap A A Z)‖ := by
    intro Z
    rw [hr₀, ← vec_sylvesterAdd_eq_kroneckerSum, ← map_sub, kronecker_one_left_vecEuclidean,
      Matrix.norm_vecEuclideanEquiv]
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [hK, ← map_sub]
      exact Submodule.mem_map_of_mem hmem
    · intro z hz
      rw [hK] at hz
      obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.mp hz
      change ‖((1 : Matrix n n ℝ) ⊗ₖ Θ).toEuclideanLin
            (Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
              (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X))‖ ≤
        ‖((1 : Matrix n n ℝ) ⊗ₖ Θ).toEuclideanLin
          ((Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
              (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n X₀)) -
            (Matrix.kroneckerSum A A).toEuclideanLin (Matrix.vecEuclideanEquiv ℝ n n Z))‖
      rw [hnorm_res, hnorm_cand Z]
      exact hmin Z hZ
  · rintro ⟨hmem, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [hK, ← map_sub] at hmem
      obtain ⟨W, hW, hWeq⟩ := Submodule.mem_map.mp hmem
      have hEq : W = X - X₀ := (Matrix.vecEuclideanEquiv ℝ n n).injective hWeq
      rwa [← hEq]
    · intro Z hZ
      have hmemZ :
          Matrix.vecEuclideanEquiv ℝ n n Z ∈
            Module.End.krylovSubspace (Matrix.kroneckerSum A A).toEuclideanLin
              (Matrix.vecEuclideanEquiv ℝ n n (-(B * Bᵀ)) -
                (Matrix.kroneckerSum A A).toEuclideanLin
                  (Matrix.vecEuclideanEquiv ℝ n n X₀)) k := by
        rw [hK]
        exact Submodule.mem_map_of_mem hZ
      have hle := hmin (Matrix.vecEuclideanEquiv ℝ n n Z) hmemZ
      rwa [hnorm_res, hnorm_cand Z] at hle

end Lyapunov

/-! ### 2. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete non-vacuity witness for Lyapunov RGl-GMRES on `Fin 2`: a non-symmetric $2 \times 2$
matrix $A$, nonzero right-hand factor $B = I_2$, initial guess $X_0 = 0$, non-identity
$\varepsilon$-subspace-embedding sketch $\Theta = \mathrm{diag}(1, 1/2)$ ($\varepsilon = 3/4$), and
explicit nonzero iterates $X_1^r = -\frac{2}{5} I_2$ and $\mathcal{X}_1^r = \mathrm{vec}(X_1^r)$
satisfying `IsLyapunovRGlGMRESSol`, `IsClassicalRGMRESSol`, and
$\mathrm{vec}(X_1^r) = \mathcal{X}_1^r$. -/
theorem exists_lyapunov_rglGMRES_witness_fin_two :
    ∃ (A B X₀ Θ Xkr : Matrix (Fin 2) (Fin 2) ℝ)
      (𝒳kr : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      A ≠ Aᵀ ∧ B ≠ 0 ∧ Θ ≠ 1 ∧
      (∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ Θ.IsSubspaceEmbedding ⊤ ε) ∧
      Xkr ≠ 0 ∧
      IsLyapunovRGlGMRESSol A B X₀ Θ 1 Xkr ∧
      IsClassicalRGMRESSol (Matrix.kroneckerSum A A)
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) (-(B * Bᵀ)))
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) X₀)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Θ) 1 𝒳kr ∧
      Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) Xkr = 𝒳kr := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (2⁻¹ : ℝ)]
  let Xkr : Matrix (Fin 2) (Fin 2) ℝ := (2 / 5 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ)
  let 𝒳kr : EuclideanSpace ℝ (Fin 2 × Fin 2) := Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) Xkr
  have hAsym : A ≠ Aᵀ := by
    intro h
    have h01 : (1 : ℝ) = 0 := by simpa [A] using congrFun (congrFun h 0) 1
    norm_num at h01
  have hBne : B ≠ 0 := one_ne_zero
  have hΘne : Θ ≠ 1 := (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).1
  have hΘemb : ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ Θ.IsSubspaceEmbedding ⊤ ε :=
    ⟨3 / 4, by norm_num, by norm_num, (Matrix.isSubspaceEmbedding_fin_two_diagonal (𝕜 := ℝ)).2⟩
  have hXkr_ne : Xkr ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Xkr, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, smul_eq_mul] at h00
    norm_num at h00
  have hBB : -(B * Bᵀ) = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [B, Matrix.transpose_one, Matrix.mul_one]
  have hR₀ : -(B * Bᵀ) - Matrix.sylvesterAddLinearMap A A X₀ =
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [B, X₀, Matrix.transpose_one, Matrix.mul_one, map_zero, sub_zero]
  have hnorm_sq : ∀ s : ℝ,
      ‖Θ * ((-1 : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.sylvesterAddLinearMap A A (s • (-1 : Matrix (Fin 2) (Fin 2) ℝ)))‖ ^ 2 =
        (25 / 4 : ℝ) * (s - 2 / 5) ^ 2 + (1 / 4 : ℝ) := by
    intro s
    have hmat : (-1 : Matrix (Fin 2) (Fin 2) ℝ) -
        Matrix.sylvesterAddLinearMap A A (s • (-1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        !![2 * s - 1, s; s, 2 * s - 1] := by
      rw [Matrix.sylvesterAddLinearMap_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    rw [← frobeniusNorm_eq_norm, frobeniusNorm_sq, frobeniusInner_eq_sum, hmat]
    simp [Θ, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hLyap : IsLyapunovRGlGMRESSol A B X₀ Θ 1 Xkr := by
    refine ⟨?_, fun Z hZ ↦ ?_⟩
    · rw [hR₀, Module.End.krylovSubspace_one]
      exact Submodule.mem_span_singleton.mpr ⟨2 / 5, by simp only [X₀, sub_zero, Xkr]⟩
    · rw [hR₀, Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hZ
      obtain ⟨t, rfl⟩ := hZ
      rw [hR₀, hBB]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖Θ * ((-1 : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.sylvesterAddLinearMap A A ((2 / 5 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ)))‖ ^ 2 ≤
        ‖Θ * ((-1 : Matrix (Fin 2) (Fin 2) ℝ) -
          Matrix.sylvesterAddLinearMap A A (t • (-1 : Matrix (Fin 2) (Fin 2) ℝ)))‖ ^ 2
      rw [hnorm_sq (2 / 5), hnorm_sq t]
      nlinarith [sq_nonneg (t - 2 / 5)]
  have hCl :
      IsClassicalRGMRESSol (Matrix.kroneckerSum A A)
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) (-(B * Bᵀ)))
        (Matrix.vecEuclideanEquiv ℝ (Fin 2) (Fin 2) X₀)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Θ) 1 𝒳kr :=
    (isLyapunovRGlGMRESSol_iff_isClassicalRGMRESSol A B X₀ Θ 1 Xkr).mp hLyap
  exact ⟨A, B, X₀, Θ, Xkr, 𝒳kr, hAsym, hBne, hΘne, hΘemb, hXkr_ne, hLyap, hCl, rfl⟩

end Witness

end Papers.arxiv_2602_14786
