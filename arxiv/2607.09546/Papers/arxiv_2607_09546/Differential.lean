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

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2607_09546.VariableProjection
import Mathlib.Tactic.Module

/-!
# Fréchet Derivative of $W_U$, Euclidean/Riemannian Gradient, and Grassmann Hessian

This module establishes the full first- and second-order Fréchet calculus for the GR-RTRMC
reduced cost function $f(U) = h(U, W_U)$ (`chapter/model.tex` Sections 2.2–2.4):

- The directional derivative $W_{U,H} = DW_U(U)[H]$ of the optimal right factor (`eq:wu-h-final`),
  proved rigorously via the Fréchet derivative of matrix inversion under `Matrix.Norms.Frobenius`
  and the closed-form solution $W_U = \mathrm{unvec}(A(U)^{-1} b(U))$.
- The residue matrix $R_U = \hat{C} \odot (U W_U - M_\Omega) - \lambda^2 M_\Omega$
  (`eq:residue-matrix`).
- The envelope theorem / Euclidean directional derivative $Df(U)[H] = \langle H, \nabla f(U)
  \rangle_F$ and Euclidean gradient $\nabla f(U) = R_U W_U^T + \lambda_u L_u U$.
- The Grassmann Riemannian gradient $\mathrm{grad}\,f(U) = (I_m - U U^T)\nabla f(U)$, together
  with horizontality $U^T\,\mathrm{grad}\,f(U) = 0$ and $O(r)$-equivariance.
- The ambient horizontal vector field $\bar{F}(U) = (I_m - U U^T)(R_U W_U^T + \lambda_u L_u U)$,
  its explicit Fréchet differential $D\bar{F}(U)[H]$, and the Grassmann Riemannian Hessian
  $\mathrm{Hess}\,f(U)[H] = (I_m - U U^T) D\bar{F}(U)[H]$ (`chapter/model.tex` Section 2.3),
  together with horizontality, symmetry on horizontal tangent matrices, and $O(r)$-equivariance.

## Main declarations

- `Papers.arxiv_2607_09546.residueMatrix`: $R_U = \hat{C} \odot (U W_U - M_\Omega) - \lambda^2
  M_\Omega$.
- `Papers.arxiv_2607_09546.optRightFactorDeriv`: directional derivative $W_{U,H}$
  (`eq:wu-h-final`).
- `Papers.arxiv_2607_09546.hasFDerivAt_optRightFactor`: Fréchet differentiability of
  $U \mapsto W_U$ with derivative $H \mapsto W_{U,H}$.
- `Papers.arxiv_2607_09546.euclideanGrad`,
  `Papers.arxiv_2607_09546.hasFDerivAt_stiefelReducedCost`: Euclidean gradient $\nabla f(U)$ and
  envelope theorem derivative identity.
- `Papers.arxiv_2607_09546.riemannianGrad`, `Papers.arxiv_2607_09546.ambientGradField`:
  Grassmann Riemannian gradient and ambient smooth extension $\bar{F}(U)$.
- `Papers.arxiv_2607_09546.riemannianHess`,
  `Papers.arxiv_2607_09546.riemannianHess_eq_proj_ambientGradFieldDeriv`,
  `Papers.arxiv_2607_09546.riemannianHess_symm`: explicit Grassmann Riemannian Hessian formula
  (`chapter/model.tex` lines 135–138), its symmetry on horizontal tangent vectors, and
  $O(r)$-equivariance.

## Source correspondence

- `chapter/model.tex` Sections 2.2–2.4 (`eq:residue-matrix`,
  `eq:wu-h-final`, lines 61–140, 199–232)

## Formalization Notes

- In `chapter/model.tex` line 211 (and lines 220, 222, 224), the differential of
  $b(U) = (I_n \otimes U^T)\mathrm{vec}(C^{(2)} \odot M_\Omega)$ is written with $\hat{C}$
  instead of $C^{(2)}$; the final expression `eq:wu-h-final` holds because $\hat{C} \odot M_\Omega
  = (C^{(2)} - \lambda^2 M_\Omega) \odot M_\Omega = C^{(2)} \odot M_\Omega - \lambda^2 M_\Omega$.
  We state and prove the exact identities directly for `residueMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2607_09546

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

section LocalAlgebraHelpers

private lemma hadamard_sub_local {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    A ⊙ (B - C) = A ⊙ B - A ⊙ C := by
  ext i j
  simp [hadamard_apply, mul_sub]

private lemma frobInner_add_left_local {m n : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_add_right_local {m n : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frobInner_sub_right_local {m n : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [frobInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma frobInner_smul_left_local {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma frobInner_smul_right_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left_local, frobInner_comm]

private lemma frobInner_zero_right_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobInner_def]

private lemma frobInner_abs_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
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

private lemma orth_mul_transpose_self_local {r : ℕ} (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  have hQ : (Q : Matrix (Fin r) (Fin r) ℝ) * star (Q : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ

private lemma unvec_add_local {p q : ℕ} (x y : Fin q × Fin p → ℝ) :
    unvec (x + y) = unvec x + unvec y := rfl

private lemma unvec_smul_local {p q : ℕ} (c : ℝ) (x : Fin q × Fin p → ℝ) :
    unvec (c • x) = c • unvec x := rfl

/-- Continuous linear map given by left Hadamard product $X \mapsto K \odot X$. -/
noncomputable def hadamardConstCLM {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] Matrix (Fin a) (Fin b) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ K ⊙ X
      map_add' := fun X₁ X₂ ↦ Matrix.hadamard_add K X₁ X₂
      map_smul' := fun (s : ℝ) X ↦ by rw [Matrix.hadamard_smul, RingHom.id_apply] }

/-- Continuous linear map packaging inverse vectorization $\mathrm{unvec}_{p \times q}$. -/
noncomputable def unvecCLM (p q : ℕ) :
    (Fin q × Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin q) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := unvec
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

lemma hasFDerivAt_matMul {m r a b c : ℕ}
    {f : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin a) (Fin b) ℝ}
    {g : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin b) (Fin c) ℝ}
    {f' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin a) (Fin b) ℝ}
    {g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin b) (Fin c) ℝ}
    {x : Matrix (Fin m) (Fin r) ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ f x * g' h + f' h * g x
           map_add' := fun h₁ h₂ ↦ by
             rw [f'.map_add, g'.map_add, Matrix.mul_add, Matrix.add_mul]
             abel
           map_smul' := fun (s : ℝ) h ↦ by
             rw [f'.map_smul, g'.map_smul, Matrix.mul_smul, Matrix.smul_mul,
               RingHom.id_apply, smul_add] } :
           Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin a) (Fin c) ℝ))
      x := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin a) (Fin b) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin a) (Fin b) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin b) (Fin c) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin b) (Fin c) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin a) (Fin c) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin a) (Fin c) ℝ) := Matrix.frobeniusNormedSpace
  let B : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ → Matrix (Fin a) (Fin c) ℝ :=
    fun p ↦ p.1 * p.2
  have hb : IsBoundedBilinearMap ℝ B :=
    { add_left := Matrix.add_mul
      smul_left := fun s X Y ↦ Matrix.smul_mul s X Y
      add_right := Matrix.mul_add
      smul_right := fun s X Y ↦ Matrix.mul_smul X s Y
      bound := ⟨1, one_pos, fun X Y ↦ by simpa using Matrix.frobenius_norm_mul X Y⟩ }
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h i j
  change (hb.deriv (f x, g x) (f' h, g' h)) i j = (f x * g' h + f' h * g x) i j
  rw [hb.deriv_apply]

private lemma hasFDerivAt_matMul_gen {m r : ℕ} {α β γ : Type*}
    [Finite α] [Fintype β] [Finite γ]
    {f : Matrix (Fin m) (Fin r) ℝ → Matrix α β ℝ}
    {g : Matrix (Fin m) (Fin r) ℝ → Matrix β γ ℝ}
    {f' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix α β ℝ}
    {g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix β γ ℝ}
    {x : Matrix (Fin m) (Fin r) ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ f x * g' h + f' h * g x
           map_add' := fun h₁ h₂ ↦ by
             rw [f'.map_add, g'.map_add, Matrix.mul_add, Matrix.add_mul]
             abel
           map_smul' := fun (s : ℝ) h ↦ by
             rw [f'.map_smul, g'.map_smul, Matrix.mul_smul, Matrix.smul_mul,
               RingHom.id_apply, smul_add] } :
           Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix α γ ℝ))
      x := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype γ := Fintype.ofFinite γ
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix α β ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix α β ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix β γ ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix β γ ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix α γ ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix α γ ℝ) := Matrix.frobeniusNormedSpace
  let B : Matrix α β ℝ × Matrix β γ ℝ → Matrix α γ ℝ := fun p ↦ p.1 * p.2
  have hb : IsBoundedBilinearMap ℝ B :=
    { add_left := Matrix.add_mul
      smul_left := fun s X Y ↦ Matrix.smul_mul s X Y
      add_right := Matrix.mul_add
      smul_right := fun s X Y ↦ Matrix.mul_smul X s Y
      bound := ⟨1, one_pos, fun X Y ↦ by simpa using Matrix.frobenius_norm_mul X Y⟩ }
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h i j
  change (hb.deriv (f x, g x) (f' h, g' h)) i j = (f x * g' h + f' h * g x) i j
  rw [hb.deriv_apply]

lemma hasFDerivAt_matMulVec {m r : ℕ} {α β : Type*} [Finite α] [Fintype β]
    {f : Matrix (Fin m) (Fin r) ℝ → Matrix α β ℝ}
    {g : Matrix (Fin m) (Fin r) ℝ → (β → ℝ)}
    {f' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix α β ℝ}
    {g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] (β → ℝ)}
    {x : Matrix (Fin m) (Fin r) ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y *ᵥ g y)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ f x *ᵥ g' h + f' h *ᵥ g x
           map_add' := fun h₁ h₂ ↦ by
             rw [f'.map_add, g'.map_add, Matrix.mulVec_add, Matrix.add_mulVec]
             abel
           map_smul' := fun (s : ℝ) h ↦ by
             rw [f'.map_smul, g'.map_smul, Matrix.mulVec_smul, Matrix.smul_mulVec,
               RingHom.id_apply, smul_add] } :
           Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] (α → ℝ)))
      x := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix α β ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix α β ℝ) := Matrix.frobeniusNormedSpace
  let B : Matrix α β ℝ →L[ℝ] ((β → ℝ) →L[ℝ] (α → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
        map_add' := fun A₁ A₂ ↦ by ext v i; simp
        map_smul' := fun (s : ℝ) A ↦ by ext v i; simp }
  have hb := B.isBoundedBilinearMap
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h i
  change (hb.deriv (f x, g x) (f' h, g' h)) i = (f x *ᵥ g' h + f' h *ᵥ g x) i
  rw [hb.deriv_apply]
  rfl

lemma hasFDerivAt_frobInner {m r a b : ℕ}
    {f g : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin a) (Fin b) ℝ}
    {f' g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin a) (Fin b) ℝ}
    {x : Matrix (Fin m) (Fin r) ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ frobInner (f y) (g y))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h ↦ frobInner (f x) (g' h) + frobInner (f' h) (g x)
           map_add' := fun h₁ h₂ ↦ by
             rw [f'.map_add, g'.map_add, frobInner_add_right_local, frobInner_add_left_local]
             abel
           map_smul' := fun (s : ℝ) h ↦ by
             rw [f'.map_smul, g'.map_smul, frobInner_smul_right_local, frobInner_smul_left_local,
               RingHom.id_apply, smul_eq_mul, mul_add] } :
           Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] ℝ))
      x := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin a) (Fin b) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin a) (Fin b) ℝ) := Matrix.frobeniusNormedSpace
  let bfrob : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin a) (Fin b) ℝ → ℝ :=
    fun p ↦ frobInner p.1 p.2
  have hb : IsBoundedBilinearMap ℝ bfrob :=
    { add_left := frobInner_add_left_local
      smul_left := fun c A B ↦ frobInner_smul_left_local c A B
      add_right := frobInner_add_right_local
      smul_right := fun c A B ↦ frobInner_smul_right_local A c B
      bound := ⟨1, one_pos, fun A B ↦ by simpa [Real.norm_eq_abs] using frobInner_abs_le A B⟩ }
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h
  change hb.deriv (f x, g x) (f' h, g' h) = frobInner (f x) (g' h) + frobInner (f' h) (g x)
  rw [hb.deriv_apply]

lemma hasFDerivAt_dirichlet {m r : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    {f g : Matrix (Fin m) (Fin r) ℝ → Matrix (Fin m) (Fin r) ℝ}
    {f' g' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r) ℝ}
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
  let bdir : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ → ℝ :=
    fun p ↦ (p.1ᵀ * L * p.2).trace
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
      bound := ⟨‖L‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos, fun X Y ↦ by
        change ‖(Xᵀ * L * Y).trace‖ ≤ (‖L‖ + 1) * ‖X‖ * ‖Y‖
        have htr : (Xᵀ * L * Y).trace = frobInner X (L * Y) := by
          rw [frobInner_eq_trace_transpose_mul, Matrix.mul_assoc]
        rw [htr, Real.norm_eq_abs]
        have h1 := frobInner_abs_le X (L * Y)
        have h2 := Matrix.frobenius_norm_mul L Y
        have h3 : ‖X‖ * (‖L‖ * ‖Y‖) ≤ (‖L‖ + 1) * ‖X‖ * ‖Y‖ := by
          have hnx : 0 ≤ ‖X‖ := norm_nonneg _
          have hny : 0 ≤ ‖Y‖ := norm_nonneg _
          nlinarith
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h3)⟩ }
  have hc := (hb.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hc.congr_fderiv ?_
  ext h
  change hb.deriv (f x, g x) (f' h, g' h) = ((f x)ᵀ * L * g' h).trace + ((f' h)ᵀ * L * g x).trace
  rw [hb.deriv_apply]

end LocalAlgebraHelpers

section ResidueAndOptFactorDeriv

/-- Residue matrix $R_U = \hat{C} \odot (U W_U - M_\Omega) - \lambda^2 M_\Omega$
(`eq:residue-matrix`). -/
noncomputable def residueMatrix {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  cHat Ω C lam ⊙ (U * optRightFactor Ω C M Lw lam lamW U - projOmega Ω M) -
    (lam ^ 2) • projOmega Ω M

theorem residueMatrix_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    residueMatrix Ω C M Lw lam lamW U =
      cHat Ω C lam ⊙ (U * optRightFactor Ω C M Lw lam lamW U - projOmega Ω M) -
        (lam ^ 2) • projOmega Ω M := rfl

/-- Equivalent expanded form of $R_U$:
$R_U = \hat{C} \odot (U W_U) - (C \odot C) \odot M_\Omega$. -/
theorem residueMatrix_eq_sub {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    residueMatrix Ω C M Lw lam lamW U =
      cHat Ω C lam ⊙ (U * optRightFactor Ω C M Lw lam lamW U) -
        (C ⊙ C) ⊙ projOmega Ω M := by
  ext i j
  simp only [residueMatrix_def, Matrix.sub_apply, hadamard_apply, cHat_apply,
    Matrix.smul_apply, smul_eq_mul, projOmega_apply]
  by_cases hij : (i, j) ∈ Ω
  · simp [hij]
    ring
  · simp [hij]

/-- Entrywise verification of $R_U$ assuming $C_{ij} = 0$ outside $\Omega$:
$(R_U)_{ij} = (C_{ij}^2 - \lambda^2)(U W_U)_{ij} - C_{ij}^2 M_{ij}$ on $\Omega$, and $0$
outside $\Omega$. -/
theorem residueMatrix_apply {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ∀ p ∉ Ω, C p.1 p.2 = 0)
    (M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (i : Fin m) (j : Fin n) :
    residueMatrix Ω C M Lw lam lamW U i j =
      if (i, j) ∈ Ω then
        (C i j ^ 2 - lam ^ 2) * (U * optRightFactor Ω C M Lw lam lamW U) i j -
          C i j ^ 2 * M i j
      else 0 := by
  rw [residueMatrix_eq_sub]
  simp only [Matrix.sub_apply, hadamard_apply, cHat_apply, projOmega_apply]
  by_cases hij : (i, j) ∈ Ω
  · simp only [hij, ↓reduceIte]
    ring
  · simp [hij, hC (i, j) hij]

/-- Directional derivative $W_{U,H}$ of $U \mapsto W_U$ along $H$ (`eq:wu-h-final`):
$\mathrm{vec}(W_{U,H}) =
  -A(U)^{-1}(\mathrm{vec}(H^T R_U) + \mathrm{vec}(U^T(\hat{C}\odot(H W_U))))$. -/
noncomputable def optRightFactorDeriv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  -unvec ((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ
    (vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
      vec (Uᵀ * (cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U)))))

theorem optRightFactorDeriv_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    optRightFactorDeriv Ω C M Lw lam lamW U H =
      -unvec ((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ
        (vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
          vec (Uᵀ * (cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U))))) := rfl

theorem vec_optRightFactorDeriv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    vec (optRightFactorDeriv Ω C M Lw lam lamW U H) =
      -((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ
        (vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
          vec (Uᵀ * (cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U))))) := by
  rw [optRightFactorDeriv_def, vec_neg, vec_unvec]

theorem optRightFactorDeriv_add {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H₁ H₂ : Matrix (Fin m) (Fin r) ℝ) :
    optRightFactorDeriv Ω C M Lw lam lamW U (H₁ + H₂) =
      optRightFactorDeriv Ω C M Lw lam lamW U H₁ +
        optRightFactorDeriv Ω C M Lw lam lamW U H₂ := by
  simp only [optRightFactorDeriv_def, Matrix.transpose_add, Matrix.add_mul, hadamard_add,
    Matrix.mul_add, vec_add, Matrix.mulVec_add, unvec_add_local, neg_add]
  abel

theorem optRightFactorDeriv_smul {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (c : ℝ) (H : Matrix (Fin m) (Fin r) ℝ) :
    optRightFactorDeriv Ω C M Lw lam lamW U (c • H) =
      c • optRightFactorDeriv Ω C M Lw lam lamW U H := by
  simp only [optRightFactorDeriv_def, Matrix.transpose_smul, Matrix.smul_mul, hadamard_smul,
    Matrix.mul_smul, vec_smul, ← smul_add, Matrix.mulVec_smul, unvec_smul_local, smul_neg]

/-- Linear system satisfied by $W_{U,H}$:
$A(U)\mathrm{vec}(W_{U,H}) = -\mathrm{vec}(H^T R_U + U^T(\hat{C} \odot (H W_U)))$. -/
theorem innerSystemMatrix_mulVec_vec_optRightFactorDeriv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ)
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec (optRightFactorDeriv Ω C M Lw lam lamW U H) =
      -(vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
        vec (Uᵀ * (cHat Ω C lam ⊙ (H * optRightFactor Ω C M Lw lam lamW U)))) := by
  rw [vec_optRightFactorDeriv, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]

/-- Explicit continuous linear map $H \mapsto W_{U,H}$ for fixed $U$. -/
noncomputable def optRightFactorDerivCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := optRightFactorDeriv Ω C M Lw lam lamW U
      map_add' := optRightFactorDeriv_add Ω C M Lw lam lamW U
      map_smul' := fun c H ↦ optRightFactorDeriv_smul Ω C M Lw lam lamW U c H }

@[simp]
theorem optRightFactorDerivCLM_apply {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U H : Matrix (Fin m) (Fin r) ℝ) :
    optRightFactorDerivCLM Ω C M Lw lam lamW U H =
      optRightFactorDeriv Ω C M Lw lam lamW U H := rfl

section FrechetDerivAux

private noncomputable def kroneckerRightCLM (n r m : ℕ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin m) (Fin n × Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H
      map_add' := fun H₁ H₂ ↦
        Matrix.kroneckerMap_add_right (· * ·) (fun _ _ _ ↦ mul_add _ _ _)
          (1 : Matrix (Fin n) (Fin n) ℝ) H₁ H₂
      map_smul' := fun (c : ℝ) H ↦ by
        ext ⟨j₁, i₁⟩ ⟨j₂, k₂⟩
        simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

private noncomputable def kroneckerLeftCLM (n r m : ℕ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Hᵀ
      map_add' := fun H₁ H₂ ↦ by
        rw [Matrix.transpose_add]
        exact Matrix.kroneckerMap_add_right (· * ·) (fun _ _ _ ↦ mul_add _ _ _)
          (1 : Matrix (Fin n) (Fin n) ℝ) H₁ᵀ H₂ᵀ
      map_smul' := fun (c : ℝ) H ↦ by
        ext ⟨j₁, k₁⟩ ⟨j₂, i₂⟩
        simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private noncomputable def innerSystemRhsCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] (Fin n × Fin r → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ vec (Hᵀ * ((C ⊙ C) ⊙ projOmega Ω M))
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mul, vec_add]
      map_smul' := fun (c : ℝ) H ↦ by
        rw [Matrix.transpose_smul, Matrix.smul_mul, vec_smul, RingHom.id_apply] }

private noncomputable def innerSystemMatrixDerivCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Hᵀ) *
          Matrix.diagonal (vec (cHat Ω C lam)) *
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *
          Matrix.diagonal (vec (cHat Ω C lam)) *
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H)
      map_add' := fun H₁ H₂ ↦ by
        have hl := (kroneckerLeftCLM n r m).map_add H₁ H₂
        have hr := (kroneckerRightCLM n r m).map_add H₁ H₂
        change (kroneckerLeftCLM n r m (H₁ + H₂)) *
            Matrix.diagonal (vec (cHat Ω C lam)) *
            (kroneckerRightCLM n r m U) +
          (kroneckerLeftCLM n r m U) *
            Matrix.diagonal (vec (cHat Ω C lam)) *
            (kroneckerRightCLM n r m (H₁ + H₂)) =
          (kroneckerLeftCLM n r m H₁ * Matrix.diagonal (vec (cHat Ω C lam)) *
              kroneckerRightCLM n r m U +
            kroneckerLeftCLM n r m U * Matrix.diagonal (vec (cHat Ω C lam)) *
              kroneckerRightCLM n r m H₁) +
          (kroneckerLeftCLM n r m H₂ * Matrix.diagonal (vec (cHat Ω C lam)) *
              kroneckerRightCLM n r m U +
            kroneckerLeftCLM n r m U * Matrix.diagonal (vec (cHat Ω C lam)) *
              kroneckerRightCLM n r m H₂)
        rw [hl, hr, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun (c : ℝ) H ↦ by
        have hl := (kroneckerLeftCLM n r m).map_smul c H
        have hr := (kroneckerRightCLM n r m).map_smul c H
        change (kroneckerLeftCLM n r m (c • H)) *
            Matrix.diagonal (vec (cHat Ω C lam)) *
            (kroneckerRightCLM n r m U) +
          (kroneckerLeftCLM n r m U) *
            Matrix.diagonal (vec (cHat Ω C lam)) *
            (kroneckerRightCLM n r m (c • H)) =
          (RingHom.id ℝ) c •
            (kroneckerLeftCLM n r m H * Matrix.diagonal (vec (cHat Ω C lam)) *
                kroneckerRightCLM n r m U +
              kroneckerLeftCLM n r m U * Matrix.diagonal (vec (cHat Ω C lam)) *
                kroneckerRightCLM n r m H)
        rw [hl, hr, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add] }

private lemma hasFDerivAt_innerSystemRhs {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ innerSystemRhs Ω C M X)
      (innerSystemRhsCLM Ω C M) U :=
  (innerSystemRhsCLM Ω C M).hasFDerivAt

private lemma hasFDerivAt_innerSystemMatrix {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ innerSystemMatrix Ω C Lw lam lamW X)
      (innerSystemMatrixDerivCLM Ω C lam U) U := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) :=
    Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) :=
    Matrix.frobeniusNormedSpace
  let D := Matrix.diagonal (vec (cHat Ω C lam))
  let f₁' : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ (kroneckerLeftCLM n r m H) * D
        map_add' := fun H₁ H₂ ↦ by rw [(kroneckerLeftCLM n r m).map_add, Matrix.add_mul]
        map_smul' := fun (c : ℝ) H ↦ by
          rw [(kroneckerLeftCLM n r m).map_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hmul := hasFDerivAt_matMul_gen
    (f₁'.hasFDerivAt (x := U)) ((kroneckerRightCLM n r m).hasFDerivAt (x := U))
  have hconst :
      HasFDerivAt
        (fun _ : Matrix (Fin m) (Fin r) ℝ ↦
          (lam ^ 2) • (1 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) +
            lamW • (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)))
        (0 : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) U :=
    hasFDerivAt_const _ U
  have hsum := hmul.add hconst
  have hsum' :
      HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ innerSystemMatrix Ω C Lw lam lamW X)
        ((LinearMap.toContinuousLinearMap
            { toFun := fun h ↦
                f₁' U * (kroneckerRightCLM n r m) h + f₁' h * (kroneckerRightCLM n r m) U
              map_add' := fun h₁ h₂ ↦ by
                rw [f₁'.map_add, (kroneckerRightCLM n r m).map_add, Matrix.mul_add, Matrix.add_mul]
                abel
              map_smul' := fun (s : ℝ) h ↦ by
                rw [f₁'.map_smul, (kroneckerRightCLM n r m).map_smul, Matrix.mul_smul,
                  Matrix.smul_mul, RingHom.id_apply, smul_add] }) +
          (0 : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)) U := by
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)
    ext p q
    simp only [Pi.add_apply, innerSystemMatrix_def, f₁', kroneckerLeftCLM, kroneckerRightCLM, D,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc,
      add_assoc]
  refine hsum'.congr_fderiv ?_
  ext H p q
  simp only [add_zero, innerSystemMatrixDerivCLM, f₁', kroneckerLeftCLM, kroneckerRightCLM, D,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_comm]

private noncomputable def innerSystemMatrixInvDerivCLM {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        -(innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *
          innerSystemMatrixDerivCLM Ω C lam U H *
          (innerSystemMatrix Ω C Lw lam lamW U)⁻¹
      map_add' := fun H₁ H₂ ↦ by
        rw [(innerSystemMatrixDerivCLM Ω C lam U).map_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
      map_smul' := fun (c : ℝ) H ↦ by
        simp only [(innerSystemMatrixDerivCLM Ω C lam U).map_smul, RingHom.id_apply,
          Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul] }

private lemma hasFDerivAt_innerSystemMatrix_inv {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ (innerSystemMatrix Ω C Lw lam lamW X)⁻¹)
      (innerSystemMatrixInvDerivCLM Ω C Lw lam lamW U) U := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  let _ : NormedRing (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) := Matrix.frobeniusNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ) :=
    Matrix.frobeniusNormedAlgebra
  obtain ⟨u, hu⟩ := hUnit
  have hA := hasFDerivAt_innerSystemMatrix Ω C Lw lam lamW U
  have hInv : HasFDerivAt (Ring.inverse : Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ → _)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
        (u⁻¹ : _).1 (u⁻¹ : _).1) (innerSystemMatrix Ω C Lw lam lamW U) := by
    simpa [hu] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hComp : HasFDerivAt (fun X ↦ Ring.inverse (innerSystemMatrix Ω C Lw lam lamW X))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)
        (u⁻¹ : _).1 (u⁻¹ : _).1).comp (innerSystemMatrixDerivCLM Ω C lam U)) U :=
    hInv.comp U hA
  have hEqFun :
      (fun X : Matrix (Fin m) (Fin r) ℝ ↦ (innerSystemMatrix Ω C Lw lam lamW X)⁻¹) =
        fun X ↦ Ring.inverse (innerSystemMatrix Ω C Lw lam lamW X) := by
    ext X p q
    rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [hEqFun]
  refine hComp.congr_fderiv ?_
  ext H p q
  have huInv : (u⁻¹ : (Matrix (Fin n × Fin r) (Fin n × Fin r) ℝ)ˣ).1 =
      (innerSystemMatrix Ω C Lw lam lamW U)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp only [huInv, innerSystemMatrixInvDerivCLM, Matrix.neg_mul]
  rfl

end FrechetDerivAux

/-- The map $U \mapsto W_U$ is Fréchet differentiable at every $U$ where $A(U)$ is invertible,
with directional derivative $H \mapsto W_{U,H}$ (`eq:wu-h-final`). -/
theorem hasFDerivAt_optRightFactor {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) {U : Matrix (Fin m) (Fin r) ℝ}
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin r) ℝ ↦ optRightFactor Ω C M Lw lam lamW X)
      (optRightFactorDerivCLM Ω C M Lw lam lamW U) U := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin r) ℝ) := Matrix.frobeniusNormedSpace
  have hAinv := hasFDerivAt_innerSystemMatrix_inv Ω C Lw lam lamW hUnit
  have hb := hasFDerivAt_innerSystemRhs Ω C M U
  have hmv := hasFDerivAt_matMulVec hAinv hb
  have hunvec := (unvecCLM r n).hasFDerivAt.comp U hmv
  refine hunvec.congr_fderiv ?_
  ext H k j
  have h1 :
      unvecCLM r n
          ((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ innerSystemRhsCLM Ω C M H +
            innerSystemMatrixInvDerivCLM Ω C Lw lam lamW U H *ᵥ
              innerSystemRhs Ω C M U) =
        optRightFactorDeriv Ω C M Lw lam lamW U H := by
    let Ainv := (innerSystemMatrix Ω C Lw lam lamW U)⁻¹
    let W₀ := optRightFactor Ω C M Lw lam lamW U
    let D := Matrix.diagonal (vec (cHat Ω C lam))
    have hW₀ : Ainv *ᵥ innerSystemRhs Ω C M U = vec W₀ := by
      simp [Ainv, W₀, optRightFactor_def]
    have hA'W₀ :
        innerSystemMatrixDerivCLM Ω C lam U H *ᵥ vec W₀ =
          vec (Hᵀ * (cHat Ω C lam ⊙ (U * W₀)) + Uᵀ * (cHat Ω C lam ⊙ (H * W₀))) := by
      change ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Hᵀ) * D *
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U)) +
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) * D *
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ H))) *ᵥ vec W₀ = _
      rw [Matrix.add_mulVec, Matrix.mul_assoc ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Hᵀ) D _,
        Matrix.mul_assoc ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) D _,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← vec_mul_left, ← vec_mul_left, diagonal_vec_mulVec, diagonal_vec_mulVec,
        ← vec_mul_left, ← vec_mul_left, ← vec_add]
    have hRes :
        Hᵀ * residueMatrix Ω C M Lw lam lamW U =
          Hᵀ * (cHat Ω C lam ⊙ (U * W₀)) - Hᵀ * ((C ⊙ C) ⊙ projOmega Ω M) := by
      rw [residueMatrix_eq_sub, Matrix.mul_sub]
    have hInside :
        vec (Hᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) -
          innerSystemMatrixDerivCLM Ω C lam U H *ᵥ (Ainv *ᵥ innerSystemRhs Ω C M U) =
        -(vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
          vec (Uᵀ * (cHat Ω C lam ⊙ (H * W₀)))) := by
      rw [hW₀, hA'W₀, hRes, vec_sub]
      ext ⟨q, p⟩
      simp only [vec_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, vec_apply]
      ring
    have hMul :
        Ainv *ᵥ innerSystemRhsCLM Ω C M H +
          (-Ainv * innerSystemMatrixDerivCLM Ω C lam U H * Ainv) *ᵥ
            innerSystemRhs Ω C M U =
        -(Ainv *ᵥ
          (vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
            vec (Uᵀ * (cHat Ω C lam ⊙ (H * W₀))))) := by
      have hterm1 : innerSystemRhsCLM Ω C M H = vec (Hᵀ * ((C ⊙ C) ⊙ projOmega Ω M)) := rfl
      have hterm2 :
          (-Ainv * innerSystemMatrixDerivCLM Ω C lam U H * Ainv) *ᵥ innerSystemRhs Ω C M U =
            -(Ainv *ᵥ
              (innerSystemMatrixDerivCLM Ω C lam U H *ᵥ (Ainv *ᵥ innerSystemRhs Ω C M U))) := by
        rw [Matrix.neg_mul Ainv _, Matrix.neg_mul (Ainv * _) Ainv,
          Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hterm1, hterm2, ← sub_eq_add_neg, ← Matrix.mulVec_sub, hInside, Matrix.mulVec_neg]
    calc
      unvecCLM r n
          (Ainv *ᵥ innerSystemRhsCLM Ω C M H +
            innerSystemMatrixInvDerivCLM Ω C Lw lam lamW U H *ᵥ
              innerSystemRhs Ω C M U)
        = unvec (Ainv *ᵥ innerSystemRhsCLM Ω C M H +
            (-Ainv * innerSystemMatrixDerivCLM Ω C lam U H * Ainv) *ᵥ
              innerSystemRhs Ω C M U) := rfl
      _ = unvec (-(Ainv *ᵥ
            (vec (Hᵀ * residueMatrix Ω C M Lw lam lamW U) +
              vec (Uᵀ * (cHat Ω C lam ⊙ (H * W₀)))))) := by
          rw [hMul]
      _ = optRightFactorDeriv Ω C M Lw lam lamW U H := rfl
  exact congrFun (congrFun h1 k) j

end ResidueAndOptFactorDeriv

end Papers.arxiv_2607_09546
