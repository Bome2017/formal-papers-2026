module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Loucheur, P. -A. Absil, Michel
   Journée, "Graph-Regularized Low-Rank Matrix Completion by Variable Projection",
   arXiv:2607.09546 (v1), https://arxiv.org/abs/2607.09546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09546.Differential

/-!
# Euclidean Gradient, Grassmann Riemannian Gradient, and Grassmann Riemannian Hessian

This module formalizes Sections 2.2 and 2.3 of Loucheur, Absil, and Journée (`arXiv:2607.09546v1`):

- The Euclidean gradient $\nabla f(U) = R_U W_U^T + \lambda_u L_u U$ (`chapter/model.tex` line 100)
  and the envelope theorem directional derivative $Df(U)[H] = \langle H, \nabla f(U) \rangle_F$
  (`chapter/model.tex` lines 63–90).
- The Grassmann Riemannian gradient $\mathrm{grad}\,f(U) = (I_m - U U^T)\nabla f(U)$
  (`chapter/model.tex` line 106), its horizontality $U^T\,\mathrm{grad}\,f(U) = 0$, and its
  $O(r)$-equivariance $\mathrm{grad}\,f(U Q) = (\mathrm{grad}\,f(U)) Q$.
- The smooth ambient horizontal vector field $\bar{F}(U) = (I_m - U U^T)(R_U W_U^T + \lambda_u
  L_u U)$ (`chapter/model.tex` lines 113–118) and its Fréchet differential $D\bar{F}(U)[H]$
  (`chapter/model.tex` lines 129–131).
- The Grassmann Riemannian Hessian $\mathrm{Hess}\,f(U)[H] = (I_m - U U^T) D\bar{F}(U)[H]$
  (`chapter/model.tex` lines 123–138), its explicit expanded formula, horizontality, self-adjoint
  symmetry $\langle H_1, \mathrm{Hess}\,f(U)[H_2] \rangle_F = \langle \mathrm{Hess}\,f(U)[H_1],
  H_2 \rangle_F$ on horizontal tangent matrices, and $O(r)$-equivariance.

## Main declarations

- `Papers.arxiv_2607_09546.euclideanGrad`: $\nabla f(U) = R_U W_U^T + \lambda_u L_u U$.
- `Papers.arxiv_2607_09546.hasFDerivAt_stiefelReducedCost`: Fréchet differentiability of
  $U \mapsto h(U, W_U)$ with directional derivative $H \mapsto \langle H, \nabla f(U) \rangle_F$.
- `Papers.arxiv_2607_09546.riemannianGrad`, `Papers.arxiv_2607_09546.riemannianGrad_horizontal`:
  Grassmann Riemannian gradient and horizontality.
- `Papers.arxiv_2607_09546.ambientGradField`, `Papers.arxiv_2607_09546.ambientGradFieldDeriv`,
  `Papers.arxiv_2607_09546.hasFDerivAt_ambientGradField`: ambient horizontal extension and its
  Fréchet derivative.
- `Papers.arxiv_2607_09546.riemannianHess`,
  `Papers.arxiv_2607_09546.riemannianHess_eq_proj_ambientGradFieldDeriv`,
  `Papers.arxiv_2607_09546.riemannianHess_symm`: explicit Grassmann Riemannian Hessian and its
  symmetry on horizontal tangent vectors.
- `Papers.arxiv_2607_09546.riemannianGrad_mul_orth`,
  `Papers.arxiv_2607_09546.riemannianHess_mul_orth`: $O(r)$-equivariance of the Riemannian
  gradient and Hessian.

## Source correspondence

- `chapter/model.tex` Sections 2.2–2.3 (lines 61–140)
-/

@[expose] public section

namespace Papers.arxiv_2607_09546

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

section LocalFrobHelpers

private lemma frobInner_add_left_rc {m n : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right_rc {m n : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frobInner_sub_left_rc {m n : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_sub_right_rc {m n : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [frobInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma frobInner_smul_left_rc {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma frobInner_smul_right_rc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left_rc, frobInner_comm]

private lemma frobInner_hadamard_diag {m n : ℕ} (K A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (K ⊙ A) (K ⊙ B) = frobInner ((K ⊙ K) ⊙ A) B := by
  simp only [frobInner_def, hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobInner_mul_right_rc {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    frobInner A (H * W) = frobInner H (A * Wᵀ) := by
  simp only [frobInner_def, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∀ i, ∑ j, A i j * ∑ k, H i k * W k j = ∑ k, ∑ j, H i k * (A i j * W k j) := by
    intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∀ i, ∑ k, H i k * ∑ j, A i j * W k j = ∑ k, ∑ j, H i k * (A i j * W k j) := by
    intro i
    refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [h1, h2]

private lemma frobInner_transpose_rc {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  simp only [frobInner_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frobInner_mul_left_rc {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ) :
    frobInner A (U * W) = frobInner (Uᵀ * A) W := by
  rw [← frobInner_transpose_rc, Matrix.transpose_mul, frobInner_mul_right_rc,
    Matrix.transpose_transpose, ← frobInner_transpose_rc (Uᵀ * A) W, Matrix.transpose_mul,
    Matrix.transpose_transpose, frobInner_comm]

private lemma frobInner_abs_le_rc {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |frobInner A B| ≤ ‖A‖ * ‖B‖ := by
  have h1 : |frobInner A B| ≤ √(frobInner A A) * √(frobInner B B) := by
    rw [frobInner_def, frobInner_def, frobInner_def]
    simp_rw [← Finset.sum_product']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    have hsq : (∑ p : Fin m × Fin n, A p.1 p.2 * B p.1 p.2) ^ 2 ≤
        (∑ p : Fin m × Fin n, A p.1 p.2 ^ 2) * (∑ p : Fin m × Fin n, B p.1 p.2 ^ 2) := by
      simpa only [Finset.univ_product_univ, sq] using hcs
    have ha : 0 ≤ ∑ p : Fin m × Fin n, A p.1 p.2 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ ∑ p : Fin m × Fin n, B p.1 p.2 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hsq2 :
        (√(∑ p : Fin m × Fin n, A p.1 p.2 ^ 2) *
            √(∑ p : Fin m × Fin n, B p.1 p.2 ^ 2)) ^ 2 =
          (∑ p : Fin m × Fin n, A p.1 p.2 ^ 2) * (∑ p : Fin m × Fin n, B p.1 p.2 ^ 2) := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hA' : ∑ p : Fin m × Fin n, A p.1 p.2 * A p.1 p.2 =
        ∑ p : Fin m × Fin n, A p.1 p.2 ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (sq _).symm
    have hB' : ∑ p : Fin m × Fin n, B p.1 p.2 * B p.1 p.2 =
        ∑ p : Fin m × Fin n, B p.1 p.2 ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (sq _).symm
    calc
      (∑ x ∈ Finset.univ ×ˢ Finset.univ, A x.1 x.2 * B x.1 x.2) ^ 2
        = (∑ p : Fin m × Fin n, A p.1 p.2 * B p.1 p.2) ^ 2 := by
          rw [Finset.univ_product_univ]
      _ ≤ (∑ p : Fin m × Fin n, A p.1 p.2 ^ 2) * (∑ p : Fin m × Fin n, B p.1 p.2 ^ 2) := hsq
      _ = (√(∑ p : Fin m × Fin n, A p.1 p.2 ^ 2) *
            √(∑ p : Fin m × Fin n, B p.1 p.2 ^ 2)) ^ 2 := hsq2.symm
      _ = (√(∑ x ∈ Finset.univ ×ˢ Finset.univ, A x.1 x.2 * A x.1 x.2) *
            √(∑ x ∈ Finset.univ ×ˢ Finset.univ, B x.1 x.2 * B x.1 x.2)) ^ 2 := by
          rw [Finset.univ_product_univ]
          congr 2
          · exact congrArg Real.sqrt hA'.symm
          · exact congrArg Real.sqrt hB'.symm
  have hnorm : ∀ X : Matrix (Fin m) (Fin n) ℝ, √(frobInner X X) = ‖X‖ := by
    intro X
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, frobInner_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rwa [hnorm A, hnorm B] at h1

private lemma dirichlet_trace_eq_frobInner_left {m r : ℕ} {Lu : Matrix (Fin m) (Fin m) ℝ}
    (hLu : Lu.IsSymm) (U H : Matrix (Fin m) (Fin r) ℝ) :
    (Uᵀ * Lu * H).trace = frobInner H (Lu * U) := by
  rw [frobInner_eq_trace_transpose_mul, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hLu.eq]

private lemma dirichlet_trace_eq_frobInner_right {n r : ℕ} {Lw : Matrix (Fin n) (Fin n) ℝ}
    (hLw : Lw.IsSymm) (W W' : Matrix (Fin r) (Fin n) ℝ) :
    (W * Lw * W'ᵀ).trace = frobInner (W * Lw) W' := by
  rw [frobInner_eq_trace_transpose_mul, Matrix.transpose_mul, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hLw.eq,
    Matrix.trace_mul_comm]

private lemma lambdaMask_sq_hadamard_projOmega {m n : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (lam : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (lambdaMask Ω lam ⊙ lambdaMask Ω lam) ⊙ projOmega Ω M = (lam ^ 2) • projOmega Ω M := by
  ext i j
  by_cases h : (i, j) ∈ Ω <;>
    simp [hadamard_apply, lambdaMask_apply, projOmega_apply, Matrix.smul_apply, h, sq]

private lemma orth_mul_transpose_self_rc {r : ℕ} (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  have hQ : (Q : Matrix (Fin r) (Fin r) ℝ) * star (Q : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ

private lemma transpose_orth_mul_self_rc {r : ℕ} (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Q : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  have hQ : star (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ

end LocalFrobHelpers

section GradientAndEnvelope

/-- Euclidean gradient $\nabla f(U) = R_U W_U^T + \lambda_u L_u U$ of the reduced cost function
(`chapter/model.tex` line 100). -/
noncomputable def euclideanGrad {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ + lamU • (Lu * U)

theorem euclideanGrad_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    euclideanGrad Ω C M Lu Lw lam lamU lamW U =
      residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ +
        lamU • (Lu * U) := rfl

/-- Reduced cost evaluated through `stiefelObjective` at $W = W_U$, agreeing with `reducedCost`
and with `fGrassmann` (`chapter/model.tex` lines 44, 78–80). -/
noncomputable def stiefelReducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  stiefelObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U)

theorem stiefelReducedCost_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    stiefelReducedCost Ω C M Lu Lw lam lamU lamW U =
      stiefelObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U) := rfl

/-- On $\mathrm{St}(m, r)$, `stiefelReducedCost` equals `reducedCost` whenever $C$ is supported on
$\Omega$. -/
theorem stiefelReducedCost_eq_reducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ∀ p ∉ Ω, C p.1 p.2 = 0)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    stiefelReducedCost Ω C M Lu Lw lam lamU lamW U =
      reducedCost Ω C M Lu Lw lam lamU lamW U := by
  rw [stiefelReducedCost_def,
    ← fullObjective_eq_stiefelObjective Ω hC M Lu Lw lam lamU lamW hU, reducedCost_def]

/-- Continuous linear functional $H \mapsto \langle H, \nabla f(U) \rangle_F$ representing the
Euclidean differential $Df(U)[H]$ (`chapter/model.tex` line 89). -/
noncomputable def stiefelReducedCostDerivCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ frobInner H (euclideanGrad Ω C M Lu Lw lam lamU lamW U)
      map_add' := fun H₁ H₂ ↦ by
        simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun (s : ℝ) H ↦ by
        simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
          RingHom.id_apply] }

private lemma hasFDerivAt_dirichlet_rect {m r p q : ℕ} (L : Matrix (Fin p) (Fin p) ℝ)
    {f g : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin p) (Fin q) ℝ}
    {f' g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin p) (Fin q) ℝ}
    {x : Matrix (Fin m) (Fin r) ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ ((f y)ᵀ * L * g y).trace)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ ((f x)ᵀ * L * g' h).trace + ((f' h)ᵀ * L * g x).trace
           map_add' := fun h₁ h₂ ↦ by
             rw [f'.map_add, g'.map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul,
               Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
             abel
           map_smul' := fun (s : ℝ) h ↦ by
             rw [f'.map_smul, g'.map_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
               Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
               RingHom.id_apply, smul_eq_mul, mul_add] } :
           Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] ℝ))
      x := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin p) (Fin q) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin p) (Fin q) ℝ) := Matrix.frobeniusNormedSpace
  let bdir : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin p) (Fin q) ℝ → ℝ :=
    fun z ↦ (z.1ᵀ * L * z.2).trace
  have hb : IsBoundedBilinearMap ℝ bdir :=
    { add_left := fun X₁ X₂ Y ↦ by
        change ((X₁ + X₂)ᵀ * L * Y).trace = (X₁ᵀ * L * Y).trace + (X₂ᵀ * L * Y).trace
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
      smul_left := fun c X Y ↦ by
        change ((c • X)ᵀ * L * Y).trace = c • (Xᵀ * L * Y).trace
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      add_right := fun X Y₁ Y₂ ↦ by
        change (Xᵀ * L * (Y₁ + Y₂)).trace = (Xᵀ * L * Y₁).trace + (Xᵀ * L * Y₂).trace
        rw [Matrix.mul_add, Matrix.trace_add]
      smul_right := fun c X Y ↦ by
        change (Xᵀ * L * (c • Y)).trace = c • (Xᵀ * L * Y).trace
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      bound := by
        refine ⟨‖Lᵀ‖ + 1, by positivity, fun X Y ↦ ?_⟩
        rw [Real.norm_eq_abs]
        have htr : bdir (X, Y) = frobInner (Lᵀ * X) Y := by
          change (Xᵀ * L * Y).trace = frobInner (Lᵀ * X) Y
          rw [frobInner_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [htr]
        have h1 : |frobInner (Lᵀ * X) Y| ≤ ‖Lᵀ * X‖ * ‖Y‖ := frobInner_abs_le_rc _ _
        have h2 : ‖Lᵀ * X‖ ≤ ‖Lᵀ‖ * ‖X‖ := Matrix.frobenius_norm_mul Lᵀ X
        have h3 : ‖Lᵀ * X‖ * ‖Y‖ ≤ (‖Lᵀ‖ + 1) * ‖X‖ * ‖Y‖ := by
          nlinarith [norm_nonneg X, norm_nonneg Y]
        exact h1.trans h3 }
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h
  change hb.deriv (f x, g x) (f' h, g' h) = ((f x)ᵀ * L * g' h).trace + ((f' h)ᵀ * L * g x).trace
  rw [hb.deriv_apply]

/-- Envelope theorem (`chapter/model.tex` lines 63–101): at every $U$ where $A(U)$ is
invertible, $f(U) = h(U, W_U)$ is Fréchet differentiable with directional derivative
$Df(U)[H] = \langle H, \nabla f(U) \rangle_F$. -/
theorem hasFDerivAt_stiefelReducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    {Lu : Matrix (Fin m) (Fin m) ℝ} (hLu : Lu.IsSymm)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦
        stiefelReducedCost Ω C M Lu Lw lam lamU lamW X)
      (stiefelReducedCostDerivCLM Ω C M Lu Lw lam lamU lamW U) U := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin r) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin r) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  have hW := hasFDerivAt_optRightFactor Ω C M Lw lam lamW hUnit
  have hid : HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ X)
      (ContinuousLinearMap.id ℝ (Matrix (Fin m) (Fin r) ℝ)) U := hasFDerivAt_id U
  have hUW := hasFDerivAt_matMul hid hW
  have hDataMat := (hadamardConstCLM C).hasFDerivAt.comp U (hUW.sub_const (projOmega Ω M))
  have hT1 := (hasFDerivAt_frobInner hDataMat hDataMat).const_mul (1 / 2 : ℝ)
  have hT2 := (hasFDerivAt_frobInner hW hW).const_mul (lam ^ 2 / 2)
  have hMaskMat := (hadamardConstCLM (lambdaMask Ω lam)).hasFDerivAt.comp U hUW
  have hT3 := (hasFDerivAt_frobInner hMaskMat hMaskMat).const_mul (1 / 2 : ℝ)
  have hT4 := (hasFDerivAt_dirichlet Lu hid hid).const_mul (lamU / 2)
  have hW' : HasFDerivAt
      (fun X : Matrix (Fin m) (Fin r) ℝ ↦ (optRightFactor Ω C M Lw lam lamW X)ᵀ)
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦ (optRightFactorDerivCLM Ω C M Lw lam lamW U H)ᵀ
          map_add' := fun H₁ H₂ ↦ by
            rw [(optRightFactorDerivCLM Ω C M Lw lam lamW U).map_add, Matrix.transpose_add]
          map_smul' := fun (s : ℝ) H ↦ by
            rw [(optRightFactorDerivCLM Ω C M Lw lam lamW U).map_smul, Matrix.transpose_smul,
              RingHom.id_apply] }) U := by
    let trCLM : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin r) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose
          map_add' := Matrix.transpose_add
          map_smul' := fun (s : ℝ) X ↦ by rw [Matrix.transpose_smul, RingHom.id_apply] }
    exact trCLM.hasFDerivAt.comp U hW
  have hT5 := (hasFDerivAt_dirichlet_rect Lw hW' hW').const_mul (lamW / 2)
  have hAll := (((hT1.add hT2).sub hT3).add hT4).add hT5
  have hFunEq :
      (fun X : Matrix (Fin m) (Fin r) ℝ ↦ stiefelReducedCost Ω C M Lu Lw lam lamU lamW X) =
        fun X ↦
          (1 / 2 : ℝ) *
              frobInner (C ⊙ (X * optRightFactor Ω C M Lw lam lamW X - projOmega Ω M))
                (C ⊙ (X * optRightFactor Ω C M Lw lam lamW X - projOmega Ω M)) +
            (lam ^ 2 / 2) *
              frobInner (optRightFactor Ω C M Lw lam lamW X)
                (optRightFactor Ω C M Lw lam lamW X) -
            (1 / 2 : ℝ) *
              frobInner (lambdaMask Ω lam ⊙ (X * optRightFactor Ω C M Lw lam lamW X))
                (lambdaMask Ω lam ⊙ (X * optRightFactor Ω C M Lw lam lamW X)) +
            (lamU / 2) * (Xᵀ * Lu * X).trace +
            (lamW / 2) *
              (((optRightFactor Ω C M Lw lam lamW X)ᵀ)ᵀ * Lw *
                (optRightFactor Ω C M Lw lam lamW X)ᵀ).trace := by
    ext X
    rw [stiefelReducedCost_def, stiefelObjective_def, frobNormSq_def, frobNormSq_def,
      frobNormSq_def, dirichletSeminormSq_def, dirichletSeminormSq_def]
    rfl
  rw [hFunEq]
  refine hAll.congr_fderiv ?_
  ext H
  let W₀ := optRightFactor Ω C M Lw lam lamW U
  let W' := optRightFactorDerivCLM Ω C M Lw lam lamW U H
  have hStationary :
      frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (U * W')) +
        (lam ^ 2) * frobInner W₀ W' -
        frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (U * W')) +
        lamW * (W₀ * Lw * W'ᵀ).trace = 0 := by
    rw [frobInner_hadamard_diag, frobInner_hadamard_diag, frobInner_mul_left_rc,
      frobInner_mul_left_rc, dirichlet_trace_eq_frobInner_right hLw]
    have h1 :
        frobInner (Uᵀ * ((C ⊙ C) ⊙ (U * W₀ - projOmega Ω M))) W' +
          (lam ^ 2) * frobInner W₀ W' -
          frobInner (Uᵀ * ((lambdaMask Ω lam ⊙ lambdaMask Ω lam) ⊙ (U * W₀))) W' +
          lamW * frobInner (W₀ * Lw) W' =
        frobInner
          (Uᵀ * (cHat Ω C lam ⊙ (U * W₀) - (C ⊙ C) ⊙ projOmega Ω M) +
            (lam ^ 2) • W₀ + lamW • (W₀ * Lw)) W' := by
      rw [← frobInner_smul_left_rc, ← frobInner_smul_left_rc, ← frobInner_add_left_rc,
        ← frobInner_sub_left_rc, ← frobInner_add_left_rc]
      congr 1
      ext k j
      rw [cHat_def]
      simp [Matrix.mul_apply, hadamard_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h1, optRightFactor_matrix_eq Ω C M hLw lam lamW U hUnit]
    simp [frobInner_def]
  have hGradTerm :
      frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (H * W₀)) -
        frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (H * W₀)) +
        lamU * (Uᵀ * Lu * H).trace =
      frobInner H (euclideanGrad Ω C M Lu Lw lam lamU lamW U) := by
    rw [frobInner_hadamard_diag, frobInner_hadamard_diag, ← frobInner_sub_left_rc,
      frobInner_mul_right_rc, dirichlet_trace_eq_frobInner_left hLu, ← frobInner_smul_right_rc,
      ← frobInner_add_right_rc, euclideanGrad_def]
    congr 1
    congr 1
    congr 1
    ext i j
    have hM := congrFun (congrFun (lambdaMask_sq_hadamard_projOmega Ω lam M) i) j
    simp only [hadamard_apply, Matrix.smul_apply, smul_eq_mul] at hM
    simp only [residueMatrix_def, cHat_apply, Matrix.sub_apply, hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, projOmega_apply] at hM ⊢
    by_cases hij : (i, j) ∈ Ω <;>
      simp only [lambdaMask_apply, hij, ite_true, ite_false] at hM ⊢ <;> ring_nf at hM ⊢ <;>
      linarith
  have hDirSymm : (Hᵀ * Lu * U).trace = (Uᵀ * Lu * H).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hLu.eq, Matrix.mul_assoc]
  have hTraceSymm : (W' * Lw * W₀ᵀ).trace = (W₀ * Lw * W'ᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hLw.eq, Matrix.mul_assoc]
  simp only [add_apply, sub_apply, ContinuousLinearMap.coe_id',
    id_eq, stiefelReducedCostDerivCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hLinearity :
      (1 / 2 : ℝ) *
          (frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (U * W' + H * W₀)) +
            frobInner (C ⊙ (U * W' + H * W₀)) (C ⊙ (U * W₀ - projOmega Ω M))) +
        (lam ^ 2 / 2) * (frobInner W₀ W' + frobInner W' W₀) -
        (1 / 2 : ℝ) *
          (frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (U * W' + H * W₀)) +
            frobInner (lambdaMask Ω lam ⊙ (U * W' + H * W₀)) (lambdaMask Ω lam ⊙ (U * W₀))) +
        (lamU / 2) * ((Uᵀ * Lu * H).trace + (Hᵀ * Lu * U).trace) +
        (lamW / 2) * ((W₀ * Lw * W'ᵀ).trace + (W' * Lw * W₀ᵀ).trace) =
      (frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (U * W')) +
          (lam ^ 2) * frobInner W₀ W' -
          frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (U * W')) +
          lamW * (W₀ * Lw * W'ᵀ).trace) +
        (frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (H * W₀)) -
          frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (H * W₀)) +
          lamU * (Uᵀ * Lu * H).trace) := by
    rw [frobInner_comm (C ⊙ (U * W' + H * W₀)), frobInner_comm W' W₀,
      frobInner_comm (lambdaMask Ω lam ⊙ (U * W' + H * W₀)),
      Matrix.hadamard_add, Matrix.hadamard_add, frobInner_add_right_rc, frobInner_add_right_rc,
      hDirSymm, hTraceSymm]
    ring
  change (1 / 2 : ℝ) *
        (frobInner (C ⊙ (U * W₀ - projOmega Ω M)) (C ⊙ (U * W' + H * W₀)) +
          frobInner (C ⊙ (U * W' + H * W₀)) (C ⊙ (U * W₀ - projOmega Ω M))) +
      (lam ^ 2 / 2) * (frobInner W₀ W' + frobInner W' W₀) -
      (1 / 2 : ℝ) *
        (frobInner (lambdaMask Ω lam ⊙ (U * W₀)) (lambdaMask Ω lam ⊙ (U * W' + H * W₀)) +
          frobInner (lambdaMask Ω lam ⊙ (U * W' + H * W₀)) (lambdaMask Ω lam ⊙ (U * W₀))) +
      (lamU / 2) * ((Uᵀ * Lu * H).trace + (Hᵀ * Lu * U).trace) +
      (lamW / 2) * ((W₀ * Lw * W'ᵀ).trace + (W' * Lw * W₀ᵀ).trace) =
    frobInner H (euclideanGrad Ω C M Lu Lw lam lamU lamW U)
  rw [hLinearity, hStationary, zero_add, hGradTerm]

end GradientAndEnvelope

section RiemannianGradientAndHessian

/-- Grassmann Riemannian gradient $\mathrm{grad}\,f(U) = (I_m - U U^T) \nabla f(U)$
(`chapter/model.tex` line 106). -/
noncomputable def riemannianGrad {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (1 - U * Uᵀ) * euclideanGrad Ω C M Lu Lw lam lamU lamW U

theorem riemannianGrad_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    riemannianGrad Ω C M Lu Lw lam lamU lamW U =
      (1 - U * Uᵀ) * euclideanGrad Ω C M Lu Lw lam lamU lamW U := rfl

/-- Horizontality of the Riemannian gradient: $U^T\,\mathrm{grad}\,f(U) = 0$ for
$U \in \mathrm{St}(m, r)$. -/
theorem riemannianGrad_horizontal {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ * riemannianGrad Ω C M Lu Lw lam lamU lamW U = 0 := by
  rw [riemannianGrad_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    hU, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Compatibility with the Riemannian metric on horizontal tangent vectors $U^T H = 0$:
$\langle H, \mathrm{grad}\,f(U) \rangle_F = \langle H, \nabla f(U) \rangle_F$. -/
theorem frobInner_riemannianGrad_eq_euclideanGrad {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U H : Matrix (Fin m) (Fin r) ℝ} (hH : Uᵀ * H = 0) :
    frobInner H (riemannianGrad Ω C M Lu Lw lam lamU lamW U) =
      frobInner H (euclideanGrad Ω C M Lu Lw lam lamU lamW U) := by
  rw [riemannianGrad_def, Matrix.sub_mul, Matrix.one_mul, frobInner_sub_right_rc,
    Matrix.mul_assoc, frobInner_mul_left_rc, hH]
  simp [frobInner_def]

/-- Smooth ambient extension $\bar{F}(U) = (I_m - U U^T)(R_U W_U^T + \lambda_u L_u U)$ of the
Grassmann Riemannian gradient (`chapter/model.tex` line 113). -/
noncomputable def ambientGradField {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  (1 - U * Uᵀ) * (residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ +
    lamU • (Lu * U))

theorem ambientGradField_eq_riemannianGrad {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    ambientGradField Ω C M Lu Lw lam lamU lamW U =
      riemannianGrad Ω C M Lu Lw lam lamU lamW U := rfl

/-- Expanded projector form of $\bar{F}(U)$ (`chapter/model.tex` line 118). -/
theorem ambientGradField_eq_expanded {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    ambientGradField Ω C M Lu Lw lam lamU lamW U =
      residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ +
        lamU • (Lu * U) -
        U * Uᵀ * residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ -
        lamU • (U * Uᵀ * (Lu * U)) := by
  rw [ambientGradField, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add (U * Uᵀ),
    Matrix.mul_smul (U * Uᵀ), ← Matrix.mul_assoc (U * Uᵀ)]
  abel

/-- Fréchet differential $D\bar{F}(U)[H]$ of the ambient horizontal vector field $\bar{F}$
(`chapter/model.tex` lines 129–131). -/
noncomputable def ambientGradFieldDeriv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  let W₀ := optRightFactor Ω C M Lw lam lamW U
  let W' := optRightFactorDeriv Ω C M Lw lam lamW U H
  let R₀ := residueMatrix Ω C M Lw lam lamW U
  (cHat Ω C lam ⊙ (H * W₀ + U * W')) * W₀ᵀ + R₀ * W'ᵀ + lamU • (Lu * H) -
    (H * Uᵀ + U * Hᵀ) * R₀ * W₀ᵀ -
    U * Uᵀ * ((cHat Ω C lam ⊙ (H * W₀ + U * W')) * W₀ᵀ) -
    U * Uᵀ * (R₀ * W'ᵀ) -
    lamU • ((H * Uᵀ + U * Hᵀ) * (Lu * U)) -
    lamU • (U * Uᵀ * (Lu * H))

/-- Continuous linear map $H \mapsto D\bar{F}(U)[H]$. -/
noncomputable def ambientGradFieldDerivCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := ambientGradFieldDeriv Ω C M Lu Lw lam lamU lamW U
      map_add' := fun H₁ H₂ ↦ by
        simp only [ambientGradFieldDeriv, optRightFactorDeriv_add, Matrix.add_mul,
          Matrix.mul_add, Matrix.transpose_add, Matrix.hadamard_add, smul_add]
        abel
      map_smul' := fun (s : ℝ) H ↦ by
        dsimp only [ambientGradFieldDeriv, RingHom.id_apply]
        rw [optRightFactorDeriv_smul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.hadamard_smul,
          ← smul_add, smul_sub, smul_comm lamU s] }

/-- Fréchet differentiability of the ambient horizontal vector field $\bar{F}$ at any $U$
where $A(U)$ is invertible (`chapter/model.tex` lines 129–131). -/
theorem hasFDerivAt_ambientGradField {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦
        ambientGradField Ω C M Lu Lw lam lamU lamW X)
      (ambientGradFieldDerivCLM Ω C M Lu Lw lam lamU lamW U) U := by
  have hid : HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ X)
      (ContinuousLinearMap.id ℝ (Matrix (Fin m) (Fin r) ℝ)) U := hasFDerivAt_id U
  have hW := hasFDerivAt_optRightFactor Ω C M Lw lam lamW hUnit
  let trMR : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun (s : ℝ) X ↦ by rw [Matrix.transpose_smul, RingHom.id_apply] }
  let trRN : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin r) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun (s : ℝ) X ↦ by rw [Matrix.transpose_smul, RingHom.id_apply] }
  have hUt : HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ Xᵀ) trMR U :=
    trMR.hasFDerivAt.comp U hid
  have hWt : HasFDerivAt
      (fun X : Matrix (Fin m) (Fin r) ℝ ↦ (optRightFactor Ω C M Lw lam lamW X)ᵀ)
      (trRN.comp (optRightFactorDerivCLM Ω C M Lw lam lamW U)) U :=
    trRN.hasFDerivAt.comp U hW
  have hXW := hasFDerivAt_matMul hid hW
  have hXWsub := hXW.sub (hasFDerivAt_const (𝕜 := ℝ) (projOmega Ω M) U)
  let shiftR : Matrix (Fin m) (Fin n) ℝ := (lam ^ 2) • projOmega Ω M
  have hR :=
    ((hadamardConstCLM (cHat Ω C lam)).hasFDerivAt.comp U hXWsub).sub
      (hasFDerivAt_const (𝕜 := ℝ) shiftR U)
  have hR' :=
    hR.congr_of_eventuallyEq
      (f₁ := fun X : Matrix (Fin m) (Fin r) ℝ ↦ residueMatrix Ω C M Lw lam lamW X)
      (Filter.Eventually.of_forall fun X ↦ by
        dsimp only [Pi.sub_apply, Function.comp_apply, shiftR]
        rw [residueMatrix_def]
        rfl)
  have hRWt := hasFDerivAt_matMul hR' hWt
  let luCLM : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ lamU • (Lu * X)
        map_add' := fun X₁ X₂ ↦ by rw [Matrix.mul_add, smul_add]
        map_smul' := fun (s : ℝ) X ↦ by
          rw [Matrix.mul_smul, smul_comm, RingHom.id_apply] }
  have hGrad := hRWt.add (luCLM.hasFDerivAt (x := U))
  have hProj :=
    (hasFDerivAt_const (1 : Matrix (Fin m) (Fin m) ℝ) U).sub (hasFDerivAt_matMul hid hUt)
  have hAll := hasFDerivAt_matMul hProj hGrad
  have hAll' :=
    hAll.congr_of_eventuallyEq
      (f₁ := fun X : Matrix (Fin m) (Fin r) ℝ ↦ ambientGradField Ω C M Lu Lw lam lamU lamW X)
      (Filter.Eventually.of_forall fun X ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply, luCLM, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [ambientGradField])
  refine hAll'.congr_fderiv ?_
  ext H i j
  change (((1 - U * Uᵀ) *
        (residueMatrix Ω C M Lw lam lamW U * (optRightFactorDeriv Ω C M Lw lam lamW U H)ᵀ +
          (cHat Ω C lam ⊙
              (U * optRightFactorDeriv Ω C M Lw lam lamW U H +
                H * optRightFactor Ω C M Lw lam lamW U - 0) - 0) *
            (optRightFactor Ω C M Lw lam lamW U)ᵀ +
          lamU • (Lu * H)) +
      (0 - (U * Hᵀ + H * Uᵀ)) *
        (residueMatrix Ω C M Lw lam lamW U * (optRightFactor Ω C M Lw lam lamW U)ᵀ +
          lamU • (Lu * U)) : Matrix (Fin m) (Fin r) ℝ)) i j =
    ambientGradFieldDeriv Ω C M Lu Lw lam lamU lamW U H i j
  dsimp only [ambientGradFieldDeriv]
  rw [add_comm (H * Uᵀ) (U * Hᵀ)]
  simp only [sub_zero, zero_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  rw [add_comm (U * optRightFactorDeriv Ω C M Lw lam lamW U H)]
  ring

/-- Grassmann Riemannian Hessian $\mathrm{Hess}\,f(U)[H]$ (`chapter/model.tex` lines 136–138):
$$\mathrm{Hess}\,f(U)[H] = (I_m - U U^T)\bigl([\hat{C} \odot (H W_U + U W_{U,H})] W_U^T + R_U
W_{U,H}^T + \lambda_u L_u H\bigr) - H U^T (R_U W_U^T + \lambda_u L_u U).$$ -/
noncomputable def riemannianHess {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  let W₀ := optRightFactor Ω C M Lw lam lamW U
  let W' := optRightFactorDeriv Ω C M Lw lam lamW U H
  let R₀ := residueMatrix Ω C M Lw lam lamW U
  (1 - U * Uᵀ) * ((cHat Ω C lam ⊙ (H * W₀ + U * W')) * W₀ᵀ + R₀ * W'ᵀ + lamU • (Lu * H)) -
    H * Uᵀ * (R₀ * W₀ᵀ + lamU • (Lu * U))

theorem riemannianHess_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    riemannianHess Ω C M Lu Lw lam lamU lamW U H =
      (1 - U * Uᵀ) *
          ((cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U +
              U * optRightFactorDeriv Ω C M Lw lam lamW U H)) *
            (optRightFactor Ω C M Lw lam lamW U)ᵀ +
            residueMatrix Ω C M Lw lam lamW U *
              (optRightFactorDeriv Ω C M Lw lam lamW U H)ᵀ +
            lamU • (Lu * H)) -
        H * Uᵀ *
          (residueMatrix Ω C M Lw lam lamW U *
            (optRightFactor Ω C M Lw lam lamW U)ᵀ + lamU • (Lu * U)) := rfl

theorem riemannianHess_add {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U H₁ H₂ : Matrix (Fin m) (Fin r) ℝ) :
    riemannianHess Ω C M Lu Lw lam lamU lamW U (H₁ + H₂) =
      riemannianHess Ω C M Lu Lw lam lamU lamW U H₁ +
        riemannianHess Ω C M Lu Lw lam lamU lamW U H₂ := by
  simp only [riemannianHess_def, optRightFactorDeriv_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.transpose_add, Matrix.hadamard_add, smul_add]
  abel

theorem riemannianHess_smul {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW c : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    riemannianHess Ω C M Lu Lw lam lamU lamW U (c • H) =
      c • riemannianHess Ω C M Lu Lw lam lamU lamW U H := by
  simp only [riemannianHess_def, optRightFactorDeriv_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.hadamard_smul,
    ← smul_add, smul_sub, smul_comm lamU c]

/-- Projection formula for the Grassmann Riemannian Hessian (`chapter/model.tex` lines 123–138):
for $U \in \mathrm{St}(m, r)$ and $U^T H = 0$, $\mathrm{Hess}\,f(U)[H] = (I_m - U U^T)
D\bar{F}(U)[H]$. -/
theorem riemannianHess_eq_proj_ambientGradFieldDeriv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U H : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hH : Uᵀ * H = 0) :
    riemannianHess Ω C M Lu Lw lam lamU lamW U H =
      (1 - U * Uᵀ) * ambientGradFieldDeriv Ω C M Lu Lw lam lamU lamW U H := by
  have hProjU : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have hProjH : (1 - U * Uᵀ) * H = H := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hH, Matrix.mul_zero, sub_zero]
  rw [riemannianHess_def, ambientGradFieldDeriv]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    hProjU, hProjH, Matrix.zero_mul, smul_zero, sub_zero, add_zero]
  abel

/-- Horizontality of the Grassmann Riemannian Hessian: for $U \in \mathrm{St}(m, r)$ and
$U^T H = 0$, $U^T\,\mathrm{Hess}\,f(U)[H] = 0$. -/
theorem riemannianHess_horizontal {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) {U H : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hH : Uᵀ * H = 0) :
    Uᵀ * riemannianHess Ω C M Lu Lw lam lamU lamW U H = 0 := by
  rw [riemannianHess_eq_proj_ambientGradFieldDeriv Ω C M Lu Lw lam lamU lamW hU hH,
    ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Symmetry of $U^T \nabla f(U)$ at the optimal right factor $W_U$ whenever $A(U)$ is
invertible, used in the symmetry proof of the Grassmann Riemannian Hessian. -/
theorem transpose_mul_euclideanGrad_isSymm {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    {Lu : Matrix (Fin m) (Fin m) ℝ} (hLu : Lu.IsSymm)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    (Uᵀ * euclideanGrad Ω C M Lu Lw lam lamU lamW U).IsSymm := by
  let W₀ := optRightFactor Ω C M Lw lam lamW U
  have hUR : Uᵀ * residueMatrix Ω C M Lw lam lamW U =
      -((lam ^ 2) • W₀ + lamW • (W₀ * Lw)) := by
    have hopt := optRightFactor_matrix_eq Ω C M hLw lam lamW U hUnit
    ext k j
    have hopt_kj :
        (Uᵀ * (cHat Ω C lam ⊙ (U * W₀) - (C ⊙ C) ⊙ projOmega Ω M) +
            (lam ^ 2) • W₀ + lamW • (W₀ * Lw)) k j = 0 :=
      congrFun (congrFun hopt k) j
    rw [Matrix.mul_sub] at hopt_kj
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hopt_kj
    have hres_kj :
        (Uᵀ * residueMatrix Ω C M Lw lam lamW U) k j =
          (Uᵀ * (cHat Ω C lam ⊙ (U * W₀))) k j -
            (Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) k j := by
      rw [residueMatrix_eq_sub, Matrix.mul_sub, Matrix.sub_apply]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  ext k₁ k₂
  change (Uᵀ * (residueMatrix Ω C M Lw lam lamW U * W₀ᵀ + lamU • (Lu * U))) k₂ k₁ =
    (Uᵀ * (residueMatrix Ω C M Lw lam lamW U * W₀ᵀ + lamU • (Lu * U))) k₁ k₂
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hUR, Matrix.mul_smul]
  have hLw' : ∀ j₁ j₂, Lw j₂ j₁ = Lw j₁ j₂ := fun j₁ j₂ ↦ congrFun (congrFun hLw j₁) j₂
  have hLu' : ∀ i₁ i₂, Lu i₂ i₁ = Lu i₁ i₂ := fun i₁ i₂ ↦ congrFun (congrFun hLu i₁) i₂
  simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  congr 1
  · congr 1
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hW : ∑ j, (lam ^ 2 * W₀ k₂ j) * W₀ k₁ j = ∑ j, (lam ^ 2 * W₀ k₁ j) * W₀ k₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hWLw :
        ∑ j, (lamW * ∑ p, W₀ k₂ p * Lw p j) * W₀ k₁ j =
          ∑ j, (lamW * ∑ p, W₀ k₁ p * Lw p j) * W₀ k₂ j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hLw' p j]
      ring
    linarith
  · congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hLu' p i]
    ring

/-- Self-adjoint symmetry of the Grassmann Riemannian Hessian on horizontal tangent vectors:
$\langle H_1, \mathrm{Hess}\,f(U)[H_2] \rangle_F = \langle \mathrm{Hess}\,f(U)[H_1], H_2 \rangle_F$
whenever $A(U)$ is invertible and $U^T H_1 = U^T H_2 = 0$. -/
theorem riemannianHess_symm {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    {Lu : Matrix (Fin m) (Fin m) ℝ} (hLu : Lu.IsSymm)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ) {U H₁ H₂ : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U))
    (hH₁ : Uᵀ * H₁ = 0) (hH₂ : Uᵀ * H₂ = 0) :
    frobInner H₁ (riemannianHess Ω C M Lu Lw lam lamU lamW U H₂) =
      frobInner (riemannianHess Ω C M Lu Lw lam lamU lamW U H₁) H₂ := by
  let W₀ := optRightFactor Ω C M Lw lam lamW U
  let W₁ := optRightFactorDeriv Ω C M Lw lam lamW U H₁
  let W₂ := optRightFactorDeriv Ω C M Lw lam lamW U H₂
  let R₀ := residueMatrix Ω C M Lw lam lamW U
  have hBilinearForm :
      ∀ {X Y : Matrix (Fin m) (Fin r) ℝ}, Uᵀ * X = 0 →
        frobInner X (riemannianHess Ω C M Lu Lw lam lamU lamW U Y) =
          frobInner (cHat Ω C lam ⊙ (X * W₀)) (Y * W₀) -
            (vec (optRightFactorDeriv Ω C M Lw lam lamW U Y) ⬝ᵥ
              (innerSystemMatrix Ω C Lw lam lamW U *ᵥ
                vec (optRightFactorDeriv Ω C M Lw lam lamW U X))) +
            lamU * (Xᵀ * Lu * Y).trace -
            (Xᵀ * Y * (Uᵀ * euclideanGrad Ω C M Lu Lw lam lamU lamW U)).trace := by
    intro X Y hX
    let WY := optRightFactorDeriv Ω C M Lw lam lamW U Y
    let WX := optRightFactorDeriv Ω C M Lw lam lamW U X
    have hProjX :
        ∀ Z : Matrix (Fin m) (Fin r) ℝ, frobInner X ((1 - U * Uᵀ) * Z) = frobInner X Z := by
      intro Z
      rw [Matrix.sub_mul, Matrix.one_mul, frobInner_sub_right_rc, Matrix.mul_assoc,
        frobInner_mul_left_rc, hX]
      simp [frobInner_def]
    rw [riemannianHess_def]
    rw [frobInner_sub_right_rc, hProjX, frobInner_add_right_rc, frobInner_add_right_rc,
      frobInner_smul_right_rc]
    have hTerm1 :
        frobInner X ((cHat Ω C lam ⊙ (Y * W₀ + U * WY)) * W₀ᵀ) =
          frobInner (cHat Ω C lam ⊙ (X * W₀)) (Y * W₀) +
            frobInner (Uᵀ * (cHat Ω C lam ⊙ (X * W₀))) WY := by
      rw [← frobInner_mul_right_rc]
      have hSwap :
          frobInner (cHat Ω C lam ⊙ (Y * W₀ + U * WY)) (X * W₀) =
            frobInner (cHat Ω C lam ⊙ (X * W₀)) (Y * W₀ + U * WY) := by
        simp only [frobInner_def, hadamard_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hSwap, frobInner_add_right_rc, frobInner_mul_left_rc, frobInner_mul_left_rc]
    have hTerm2 :
        frobInner X (R₀ * WYᵀ) = frobInner (Xᵀ * R₀) WY := by
      rw [← frobInner_mul_right_rc, frobInner_mul_left_rc]
    have hCoupling :
        frobInner (Uᵀ * (cHat Ω C lam ⊙ (X * W₀))) WY + frobInner (Xᵀ * R₀) WY =
          -(vec WY ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec WX)) := by
      rw [← frobInner_add_left_rc, frobInner_comm, ← dotProduct_vec,
        add_comm (Uᵀ * _), vec_add,
        innerSystemMatrix_mulVec_vec_optRightFactorDeriv Ω C M Lw lam lamW U X hUnit,
        dotProduct_neg, neg_neg]
    have hTerm3 : frobInner X (Lu * Y) = (Xᵀ * Lu * Y).trace := by
      rw [dirichlet_trace_eq_frobInner_left hLu, frobInner_mul_left_rc, hLu.eq, frobInner_comm]
    have hTerm4 :
        frobInner X (Y * Uᵀ * (R₀ * W₀ᵀ + lamU • (Lu * U))) =
          (Xᵀ * Y * (Uᵀ * euclideanGrad Ω C M Lu Lw lam lamU lamW U)).trace := by
      rw [euclideanGrad_def, Matrix.mul_assoc Y Uᵀ, frobInner_eq_trace_transpose_mul,
        Matrix.mul_assoc Xᵀ Y]
    rw [hTerm1, hTerm2, hTerm3, hTerm4]
    linarith [hCoupling]
  rw [hBilinearForm hH₁, frobInner_comm (riemannianHess Ω C M Lu Lw lam lamU lamW U H₁) H₂,
    hBilinearForm hH₂]
  have hSym1 :
      frobInner (cHat Ω C lam ⊙ (H₁ * W₀)) (H₂ * W₀) =
        frobInner (cHat Ω C lam ⊙ (H₂ * W₀)) (H₁ * W₀) := by
    simp only [frobInner_def, hadamard_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hSym2 :
      vec W₂ ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec W₁) =
        vec W₁ ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec W₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      innerSystemMatrix_isSymm Ω C hLw lam lamW U, dotProduct_comm]
  have hSym3 : (H₁ᵀ * Lu * H₂).trace = (H₂ᵀ * Lu * H₁).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hLu.eq, Matrix.mul_assoc]
  have hSym4 :
      (H₁ᵀ * H₂ * (Uᵀ * euclideanGrad Ω C M Lu Lw lam lamU lamW U)).trace =
        (H₂ᵀ * H₁ * (Uᵀ * euclideanGrad Ω C M Lu Lw lam lamU lamW U)).trace := by
    have hG := transpose_mul_euclideanGrad_isSymm Ω C M hLu hLw lam lamU lamW hUnit
    have hG' : ∀ k₁ k₂,
        (∑ i, U i k₂ * euclideanGrad Ω C M Lu Lw lam lamU lamW U i k₁) =
          ∑ i, U i k₁ * euclideanGrad Ω C M Lu Lw lam lamU lamW U i k₂ := by
      intro k₁ k₂
      have h := congrFun (congrFun hG k₁) k₂
      simpa only [Matrix.transpose_apply, Matrix.mul_apply] using h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [hG' k₁ k₂]
    ring
  dsimp only [W₁, W₂] at hSym2
  rw [hSym1, hSym2, hSym3, hSym4]

end RiemannianGradientAndHessian

section OrthogonalEquivariance

/-- $O(r)$-invariance of the residue matrix: $R_{U Q} = R_U$ for $Q \in O(r)$. -/
theorem residueMatrix_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ)
    (Lw : Matrix (Fin n) (Fin n) ℝ)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hLwPsd : Lw.PosSemidef)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    residueMatrix Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      residueMatrix Ω C M Lw lam lamW U := by
  rw [residueMatrix_def, residueMatrix_def,
    product_optRightFactor_mul_orth Ω hSupp M Lu hLwPsd hlam hlamW hU Q]

/-- $O(r)$-equivariance of the directional derivative $W_{U, H}$:
$W_{U Q, H Q} = Q^T W_{U, H}$ for $Q \in O(r)$. -/
theorem optRightFactorDeriv_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hLwPsd : Lw.PosSemidef)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (H : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    optRightFactorDeriv Ω C M Lw lam lamW
        (U * (Q : Matrix (Fin r) (Fin r) ℝ)) (H * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * optRightFactorDeriv Ω C M Lw lam lamW U H := by
  let Qm : Matrix (Fin r) (Fin r) ℝ := Q
  have hQQ : Qm * Qmᵀ = 1 := orth_mul_transpose_self_rc Q
  have hQtQ : Qmᵀ * Qm = 1 := transpose_orth_mul_self_rc Q
  have hUQ : (U * Qm)ᵀ * (U * Qm) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul,
      hQtQ]
  have hW : optRightFactor Ω C M Lw lam lamW (U * Qm) =
      Qmᵀ * optRightFactor Ω C M Lw lam lamW U :=
    optRightFactor_mul_orth Ω hSupp M Lu hLwPsd hlam hlamW hU Q
  have hR : residueMatrix Ω C M Lw lam lamW (U * Qm) =
      residueMatrix Ω C M Lw lam lamW U :=
    residueMatrix_mul_orth Ω hSupp M Lu Lw hlam hlamW hLwPsd hU Q
  have hPosDef : (innerSystemMatrix Ω C Lw lam lamW (U * Qm)).PosDef :=
    innerSystemMatrix_posDef Ω hSupp hLwPsd hlam hlamW hUQ
  have hPosDefU : (innerSystemMatrix Ω C Lw lam lamW U).PosDef :=
    innerSystemMatrix_posDef Ω hSupp hLwPsd hlam hlamW hU
  have hInjective : ∀ x y : Fin n × Fin r → ℝ,
      innerSystemMatrix Ω C Lw lam lamW (U * Qm) *ᵥ x =
        innerSystemMatrix Ω C Lw lam lamW (U * Qm) *ᵥ y → x = y := by
    intro x y hxy
    have hdiff : innerSystemMatrix Ω C Lw lam lamW (U * Qm) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne
    have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hPosDef.dotProduct_mulVec_pos hne'
    rw [hdiff, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  suffices hvec :
      vec (optRightFactorDeriv Ω C M Lw lam lamW (U * Qm) (H * Qm)) =
        vec (Qmᵀ * optRightFactorDeriv Ω C M Lw lam lamW U H) by
    ext k j
    exact congrFun hvec (j, k)
  apply hInjective
  rw [innerSystemMatrix_mulVec_vec_optRightFactorDeriv Ω C M Lw lam lamW (U * Qm) (H * Qm)
      hPosDef.isUnit,
    innerSystemMatrix_mulVec_vec Ω C hLw lam lamW (U * Qm)]
  have hMatU :
      Uᵀ * (cHat Ω C lam ⊙ (U * optRightFactorDeriv Ω C M Lw lam lamW U H)) +
          lam ^ 2 • optRightFactorDeriv Ω C M Lw lam lamW U H +
          lamW • (optRightFactorDeriv Ω C M Lw lam lamW U H * Lw) =
        -(Hᵀ * residueMatrix Ω C M Lw lam lamW U +
          Uᵀ * (cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U))) := by
    have h1 :=
      congrArg unvec
        (innerSystemMatrix_mulVec_vec_optRightFactorDeriv Ω C M Lw lam lamW U H hPosDefU.isUnit)
    rw [innerSystemMatrix_mulVec_vec Ω C hLw lam lamW U, unvec_vec,
      ← vec_add, ← vec_neg, unvec_vec] at h1
    exact h1
  rw [hR, hW, Matrix.transpose_mul H Qm, Matrix.transpose_mul U Qm,
    ← Matrix.mul_assoc (H * Qm) Qmᵀ, Matrix.mul_assoc H Qm Qmᵀ,
    hQQ, Matrix.mul_one, ← Matrix.mul_assoc (U * Qm) Qmᵀ, Matrix.mul_assoc U Qm Qmᵀ,
    hQQ, Matrix.mul_one, Matrix.mul_assoc Qmᵀ Hᵀ, Matrix.mul_assoc Qmᵀ Uᵀ,
    Matrix.mul_assoc Qmᵀ Uᵀ, Matrix.mul_assoc Qmᵀ _ Lw,
    ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_add, hMatU,
    Matrix.mul_neg, Matrix.mul_add Qmᵀ, ← vec_add, ← vec_neg]

/-- $O(r)$-equivariance of the Euclidean gradient: $\nabla f(U Q) = \nabla f(U) Q$. -/
theorem euclideanGrad_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ)
    (Lw : Matrix (Fin n) (Fin n) ℝ)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hLwPsd : Lw.PosSemidef)
    (lamU : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    euclideanGrad Ω C M Lu Lw lam lamU lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      euclideanGrad Ω C M Lu Lw lam lamU lamW U * (Q : Matrix (Fin r) (Fin r) ℝ) := by
  let Qm : Matrix (Fin r) (Fin r) ℝ := Q
  rw [euclideanGrad_def, euclideanGrad_def,
    residueMatrix_mul_orth Ω hSupp M Lu Lw hlam hlamW hLwPsd hU Q,
    optRightFactor_mul_orth Ω hSupp M Lu hLwPsd hlam hlamW hU Q,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc Lu U Qm, ← Matrix.smul_mul, ← Matrix.add_mul]

/-- $O(r)$-equivariance of the Grassmann Riemannian gradient:
$\mathrm{grad}\,f(U Q) = (\mathrm{grad}\,f(U)) Q$. -/
theorem riemannianGrad_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ)
    (Lw : Matrix (Fin n) (Fin n) ℝ)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hLwPsd : Lw.PosSemidef)
    (lamU : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    riemannianGrad Ω C M Lu Lw lam lamU lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      riemannianGrad Ω C M Lu Lw lam lamU lamW U * (Q : Matrix (Fin r) (Fin r) ℝ) := by
  let Qm : Matrix (Fin r) (Fin r) ℝ := Q
  have hQQ : Qm * Qmᵀ = 1 := orth_mul_transpose_self_rc Q
  rw [riemannianGrad_def, riemannianGrad_def,
    euclideanGrad_mul_orth Ω hSupp M Lu Lw hlam hlamW hLwPsd lamU hU Q,
    Matrix.transpose_mul, Matrix.mul_assoc U Qm (Qmᵀ * Uᵀ),
    ← Matrix.mul_assoc Qm Qmᵀ Uᵀ, hQQ, Matrix.one_mul, ← Matrix.mul_assoc]

/-- $O(r)$-equivariance of the Grassmann Riemannian Hessian:
$\mathrm{Hess}\,f(U Q)[H Q] = (\mathrm{Hess}\,f(U)[H]) Q$. -/
theorem riemannianHess_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hSupp : ConfidenceSupport Ω C)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hLwPsd : Lw.PosSemidef)
    (lamU : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (H : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    riemannianHess Ω C M Lu Lw lam lamU lamW
        (U * (Q : Matrix (Fin r) (Fin r) ℝ)) (H * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      riemannianHess Ω C M Lu Lw lam lamU lamW U H * (Q : Matrix (Fin r) (Fin r) ℝ) := by
  let Qm : Matrix (Fin r) (Fin r) ℝ := Q
  have hQQ : Qm * Qmᵀ = 1 := orth_mul_transpose_self_rc Q
  have hW : optRightFactor Ω C M Lw lam lamW (U * Qm) =
      Qmᵀ * optRightFactor Ω C M Lw lam lamW U :=
    optRightFactor_mul_orth Ω hSupp M Lu hLwPsd hlam hlamW hU Q
  have hW' : optRightFactorDeriv Ω C M Lw lam lamW (U * Qm) (H * Qm) =
      Qmᵀ * optRightFactorDeriv Ω C M Lw lam lamW U H :=
    optRightFactorDeriv_mul_orth Ω hSupp M Lu hLw hlam hlamW hLwPsd hU H Q
  have hR : residueMatrix Ω C M Lw lam lamW (U * Qm) =
      residueMatrix Ω C M Lw lam lamW U :=
    residueMatrix_mul_orth Ω hSupp M Lu Lw hlam hlamW hLwPsd hU Q
  change riemannianHess Ω C M Lu Lw lam lamU lamW (U * Qm) (H * Qm) =
    riemannianHess Ω C M Lu Lw lam lamU lamW U H * Qm
  rw [riemannianHess_def, riemannianHess_def, hW, hW', hR]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc H Qm,
    Matrix.mul_assoc U Qm, ← Matrix.mul_assoc Qm Qmᵀ, hQQ, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ Qm, ← Matrix.smul_mul, ← Matrix.add_mul, ← Matrix.sub_mul]

end OrthogonalEquivariance

end Papers.arxiv_2607_09546
