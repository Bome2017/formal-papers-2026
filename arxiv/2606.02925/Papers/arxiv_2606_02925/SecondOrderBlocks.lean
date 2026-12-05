module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02925.Lagrangian
public import Papers.arxiv_2606_02925.ClarkePosPart

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Sub-Hessians and Dominant Quadratic Positivity

Formalization of Sections 5.1 and 5.2 of Lea Fischer, Nicolas R. Gauger, and Lisa Kusch,
"One-Shot Optimization with Additional Inequality Constraints" (`arXiv:2606.02925`),
establishing positive semidefiniteness of the active-set generalized Hessian blocks and
positive definiteness of the dominant quadratic blocks $\tilde{H}_1$ and
$\tilde{H}_1 + \tilde{H}_2(D)$.

## Main declarations

- **Block index types and helpers**:
  - `Papers.«arxiv-2606.02925».PhiHessianIdx`,
    `Papers.«arxiv-2606.02925».StateDesignLamIdx`,
    `Papers.«arxiv-2606.02925».HessianIdx`,
    `Papers.«arxiv-2606.02925».blockMatrix3`.
- **Section 5.1 (Active-set contribution $\Phi''_2(D)$ and $\tilde{H}_2(D)$)**:
  - `Papers.«arxiv-2606.02925».phiTwoHessian`,
    `Papers.«arxiv-2606.02925».phiTwoHessianFactor`,
    `Papers.«arxiv-2606.02925».phiTwoHessian_eq_transpose_mul_self`,
    `Papers.«arxiv-2606.02925».posSemidef_phiTwoHessian`.
  - `Papers.«arxiv-2606.02925».hTildeTwo`,
    `Papers.«arxiv-2606.02925».hTildeTwo_eq_transpose_mul_self`,
    `Papers.«arxiv-2606.02925».posSemidef_hTildeTwo`.
- **Section 5.2 (Dominant quadratic part $H_{11}$, $\tilde{H}_1$, $\tilde{H}_1 + \tilde{H}_2$)**:
  - `Papers.«arxiv-2606.02925».hElevenBlock`,
    `Papers.«arxiv-2606.02925».stateSensitivity`,
    `Papers.«arxiv-2606.02925».reducedHessian`,
    `Papers.«arxiv-2606.02925».dotProduct_hElevenBlock_mulVec_eq`,
    `Papers.«arxiv-2606.02925».posDef_hElevenBlock_iff`.
  - `Papers.«arxiv-2606.02925».hTildeOne`,
    `Papers.«arxiv-2606.02925».posDef_hTildeOne`,
    `Papers.«arxiv-2606.02925».posDef_hTildeOne_add_hTildeTwo`.

## Source correspondence

Anchored to `main.tex` (Sections 5.1–5.2):
- Section 5.1 (`\label{prophtwo}`): `phiTwoHessian`, `phiTwoHessianFactor`,
  `phiTwoHessian_eq_transpose_mul_self`, `posSemidef_phiTwoHessian`, `hTildeTwo`,
  `posSemidef_hTildeTwo`.
- Section 5.2 (`\label{prop:H1}`, `\label{thm:H1H2}`): repaired via `reducedHessian` in
  `posDef_hElevenBlock_iff`, `posDef_hTildeOne`, and `posDef_hTildeOne_add_hTildeTwo`.

## Formalization notes

Proposition 4 and Theorem 2 omit the second-order sufficiency hypothesis
$H_{\mathrm{red}} \succ 0$ on the reduced design Hessian, which is included explicitly in
`posDef_hElevenBlock_iff`, `posDef_hTildeOne`, and `posDef_hTildeOne_add_hTildeTwo`
(counterexample in `SecondOrder.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Block Index Types and Matrix Helpers -/

section BlockHelpers

/-- Three-block index type `(y, u, μ)` in $\mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^r$
for the inequality contribution Hessians $\Phi''_1, \Phi''_2(D), \Phi''_3(D)$. -/
abbrev PhiHessianIdx (m n r : ℕ) := Fin m ⊕ Fin n ⊕ Fin r

/-- Three-block index type `(y, u, λ)` in $\mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^m$
for the equality-constrained quadratic block $H_{11}$. -/
abbrev StateDesignLamIdx (m n : ℕ) := Fin m ⊕ Fin n ⊕ Fin m

/-- Four-block index type `((y, u, λ), μ)` in
$(\mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^m) \times \mathbb{R}^r$
matching the block partition of $\tilde{H}_1$. -/
abbrev HessianIdx (m n r : ℕ) := StateDesignLamIdx m n ⊕ Fin r

/-- Assemble a $3 \times 3$ block matrix on `a ⊕ b ⊕ c` via nested `Matrix.fromBlocks`. -/
def blockMatrix3 {a b c : Type*}
    (A₁₁ : Matrix a a ℝ) (A₁₂ : Matrix a b ℝ) (A₁₃ : Matrix a c ℝ)
    (A₂₁ : Matrix b a ℝ) (A₂₂ : Matrix b b ℝ) (A₂₃ : Matrix b c ℝ)
    (A₃₁ : Matrix c a ℝ) (A₃₂ : Matrix c b ℝ) (A₃₃ : Matrix c c ℝ) :
    Matrix (a ⊕ b ⊕ c) (a ⊕ b ⊕ c) ℝ :=
  Matrix.fromBlocks A₁₁ (Matrix.of fun i ↦ Sum.elim (fun j ↦ A₁₂ i j) (fun j ↦ A₁₃ i j))
    (Matrix.of (Sum.elim (fun i ↦ A₂₁ i) (fun i ↦ A₃₁ i)))
    (Matrix.fromBlocks A₂₂ A₂₃ A₃₂ A₃₃)

lemma blockMatrix3_def {a b c : Type*}
    (A₁₁ : Matrix a a ℝ) (A₁₂ : Matrix a b ℝ) (A₁₃ : Matrix a c ℝ)
    (A₂₁ : Matrix b a ℝ) (A₂₂ : Matrix b b ℝ) (A₂₃ : Matrix b c ℝ)
    (A₃₁ : Matrix c a ℝ) (A₃₂ : Matrix c b ℝ) (A₃₃ : Matrix c c ℝ) :
    blockMatrix3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      Matrix.fromBlocks A₁₁ (Matrix.of fun i ↦ Sum.elim (fun j ↦ A₁₂ i j) (fun j ↦ A₁₃ i j))
        (Matrix.of (Sum.elim (fun i ↦ A₂₁ i) (fun i ↦ A₃₁ i)))
        (Matrix.fromBlocks A₂₂ A₂₃ A₃₂ A₃₃) :=
  rfl

lemma blockMatrix3_transpose {a b c : Type*}
    (A₁₁ : Matrix a a ℝ) (A₁₂ : Matrix a b ℝ) (A₁₃ : Matrix a c ℝ)
    (A₂₁ : Matrix b a ℝ) (A₂₂ : Matrix b b ℝ) (A₂₃ : Matrix b c ℝ)
    (A₃₁ : Matrix c a ℝ) (A₃₂ : Matrix c b ℝ) (A₃₃ : Matrix c c ℝ) :
    (blockMatrix3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃)ᵀ =
      blockMatrix3 A₁₁ᵀ A₂₁ᵀ A₃₁ᵀ A₁₂ᵀ A₂₂ᵀ A₃₂ᵀ A₁₃ᵀ A₂₃ᵀ A₃₃ᵀ := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> rfl

lemma blockMatrix3_mulVec {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (A₁₁ : Matrix a a ℝ) (A₁₂ : Matrix a b ℝ) (A₁₃ : Matrix a c ℝ)
    (A₂₁ : Matrix b a ℝ) (A₂₂ : Matrix b b ℝ) (A₂₃ : Matrix b c ℝ)
    (A₃₁ : Matrix c a ℝ) (A₃₂ : Matrix c b ℝ) (A₃₃ : Matrix c c ℝ)
    (v : a ⊕ b ⊕ c → ℝ) :
    blockMatrix3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ v =
      let v₁ := v ∘ Sum.inl
      let v₂ := v ∘ Sum.inr ∘ Sum.inl
      let v₃ := v ∘ Sum.inr ∘ Sum.inr
      Sum.elim (A₁₁ *ᵥ v₁ + A₁₂ *ᵥ v₂ + A₁₃ *ᵥ v₃)
        (Sum.elim (A₂₁ *ᵥ v₁ + A₂₂ *ᵥ v₂ + A₂₃ *ᵥ v₃)
          (A₃₁ *ᵥ v₁ + A₃₂ *ᵥ v₂ + A₃₃ *ᵥ v₃)) := by
  ext i
  rcases i with i | i | i <;>
    simp [blockMatrix3_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr] <;>
    ring

lemma dotProduct_blockMatrix3_mulVec {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (A₁₁ : Matrix a a ℝ) (A₁₂ : Matrix a b ℝ) (A₁₃ : Matrix a c ℝ)
    (A₂₁ : Matrix b a ℝ) (A₂₂ : Matrix b b ℝ) (A₂₃ : Matrix b c ℝ)
    (A₃₁ : Matrix c a ℝ) (A₃₂ : Matrix c b ℝ) (A₃₃ : Matrix c c ℝ)
    (v : a ⊕ b ⊕ c → ℝ) :
    v ⬝ᵥ (blockMatrix3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *ᵥ v) =
      let v₁ := v ∘ Sum.inl
      let v₂ := v ∘ Sum.inr ∘ Sum.inl
      let v₃ := v ∘ Sum.inr ∘ Sum.inr
      v₁ ⬝ᵥ (A₁₁ *ᵥ v₁) + v₁ ⬝ᵥ (A₁₂ *ᵥ v₂) + v₁ ⬝ᵥ (A₁₃ *ᵥ v₃) +
        (v₂ ⬝ᵥ (A₂₁ *ᵥ v₁) + v₂ ⬝ᵥ (A₂₂ *ᵥ v₂) + v₂ ⬝ᵥ (A₂₃ *ᵥ v₃)) +
        (v₃ ⬝ᵥ (A₃₁ *ᵥ v₁) + v₃ ⬝ᵥ (A₃₂ *ᵥ v₂) + v₃ ⬝ᵥ (A₃₃ *ᵥ v₃)) := by
  rw [blockMatrix3_mulVec, Matrix.dotProduct_block, Matrix.dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_add]
  ring

private lemma posDef_fromBlocks_zero {a b : Type*} [Finite a] [Finite b]
    {A : Matrix a a ℝ} {D : Matrix b b ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite a
  have := Fintype.ofFinite b
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hA.isHermitian.fromBlocks (by simp) hD.isHermitian) fun v hv ↦ ?_
  have hv_ne : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext x
    rcases x with x | x
    · exact congr_fun h.1 x
    · exact congr_fun h.2 x
  have hval : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
    rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp [Function.comp_def]
  rw [hval]
  rcases hv_ne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos h1)
      (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
  · exact add_pos_of_nonneg_of_pos
      (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
      (by simpa using hD.dotProduct_mulVec_pos h2)

private lemma dotProduct_transpose_mulVec {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) (x : b → ℝ) (y : a → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mul_mulVec {a b c : Type*}
    [Fintype a] [Fintype b] [Fintype c]
    (A : Matrix c a ℝ) (B : Matrix c b ℝ) (x : a → ℝ) (y : b → ℝ) :
    x ⬝ᵥ ((Aᵀ * B) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_mulVec_comm {a : Type*} [Fintype a]
    {A : Matrix a a ℝ} (hA : Aᵀ = A) (x y : a → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  conv_lhs => rw [← hA]
  exact dotProduct_transpose_mulVec A x y

end BlockHelpers

/-! ### Section 5.1: Active-Set Contribution $\Phi''_2(D)$ and $\tilde{H}_2(D)$ -/

section ActiveSetContribution

/-- Active-set Hessian contribution $\Phi''_2(D)$ on the $(y, u, \mu)$-variables:
$\begin{pmatrix} \alpha k_y^\top D k_y & \alpha k_y^\top D k_u & k_y^\top D \\
\alpha k_u^\top D k_y & \alpha k_u^\top D k_u & k_u^\top D \\
D k_y & D k_u & \frac{1}{\alpha} D \end{pmatrix}$ where $D = \mathrm{diag}(d)$. -/
noncomputable def phiTwoHessian {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) : Matrix (PhiHessianIdx m n r) (PhiHessianIdx m n r) ℝ :=
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
  blockMatrix3
    (alpha • (k_yᵀ * D * k_y)) (alpha • (k_yᵀ * D * k_u)) (k_yᵀ * D)
    (alpha • (k_uᵀ * D * k_y)) (alpha • (k_uᵀ * D * k_u)) (k_uᵀ * D)
    (D * k_y) (D * k_u) ((1 / alpha) • D)

lemma phiTwoHessian_def {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ) :
    phiTwoHessian alpha k_y k_u d =
      let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
      blockMatrix3
        (alpha • (k_yᵀ * D * k_y)) (alpha • (k_yᵀ * D * k_u)) (k_yᵀ * D)
        (alpha • (k_uᵀ * D * k_y)) (alpha • (k_uᵀ * D * k_u)) (k_uᵀ * D)
        (D * k_y) (D * k_u) ((1 / alpha) • D) :=
  rfl

/-- Factorization matrix $R = (\sqrt{\alpha} D^{1/2} k_y, \sqrt{\alpha} D^{1/2} k_u,
\frac{1}{\sqrt{\alpha}} D^{1/2})$ for $\Phi''_2(D) = R^\top R$. -/
noncomputable def phiTwoHessianFactor {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) : Matrix (Fin r) (PhiHessianIdx m n r) ℝ :=
  Matrix.of fun i ↦
    Sum.elim
      (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_y i j)
      (Sum.elim
        (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_u i j)
        (fun j ↦ if i = j then (1 / Real.sqrt alpha) * Real.sqrt (d i) else 0))

lemma phiTwoHessianFactor_def {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ) :
    phiTwoHessianFactor alpha k_y k_u d =
      Matrix.of fun i ↦
        Sum.elim
          (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_y i j)
          (Sum.elim
            (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_u i j)
            (fun j ↦ if i = j then (1 / Real.sqrt alpha) * Real.sqrt (d i) else 0)) :=
  rfl

@[simp, grind =] lemma phiTwoHessianFactor_apply_y {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) (i : Fin r) (j : Fin m) :
    phiTwoHessianFactor alpha k_y k_u d i (Sum.inl j) =
      Real.sqrt alpha * Real.sqrt (d i) * k_y i j :=
  rfl

@[simp, grind =] lemma phiTwoHessianFactor_apply_u {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) (i : Fin r) (j : Fin n) :
    phiTwoHessianFactor alpha k_y k_u d i (Sum.inr (Sum.inl j)) =
      Real.sqrt alpha * Real.sqrt (d i) * k_u i j :=
  rfl

@[simp, grind =] lemma phiTwoHessianFactor_apply_mu {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) (i j : Fin r) :
    phiTwoHessianFactor alpha k_y k_u d i (Sum.inr (Sum.inr j)) =
      if i = j then (1 / Real.sqrt alpha) * Real.sqrt (d i) else 0 :=
  rfl

private lemma transpose_mul_diagonal_mul_apply {a b r : ℕ}
    (A : Matrix (Fin r) (Fin a) ℝ) (B : Matrix (Fin r) (Fin b) ℝ) (d : Fin r → ℝ)
    (i : Fin a) (j : Fin b) :
    (Aᵀ * Matrix.diagonal d * B) i j = ∑ l : Fin r, A l i * d l * B l j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma block_alpha_eq_sum {a b r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (A : Matrix (Fin r) (Fin a) ℝ) (B : Matrix (Fin r) (Fin b) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin a) (j : Fin b) :
    (alpha • (Aᵀ * Matrix.diagonal d * B)) i j =
      ∑ l : Fin r, (Real.sqrt alpha * Real.sqrt (d l) * A l i) *
        (Real.sqrt alpha * Real.sqrt (d l) * B l j) := by
  rw [Matrix.smul_apply, transpose_mul_diagonal_mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc alpha * (A l i * d l * B l j)
      = (Real.sqrt alpha * Real.sqrt alpha) *
          (A l i * (Real.sqrt (d l) * Real.sqrt (d l)) * B l j) := by
        rw [Real.mul_self_sqrt hα.le, Real.mul_self_sqrt (hd l)]
    _ = _ := by ring

private lemma block_cross_eq_sum {a r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (A : Matrix (Fin r) (Fin a) ℝ) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i)
    (i : Fin a) (j : Fin r) :
    (Aᵀ * Matrix.diagonal d) i j =
      ∑ l : Fin r, (Real.sqrt alpha * Real.sqrt (d l) * A l i) *
        (if l = j then (1 / Real.sqrt alpha) * Real.sqrt (d l) else 0) := by
  have hsqrt_ne : Real.sqrt alpha ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc A j i * d j
      = (Real.sqrt alpha * (1 / Real.sqrt alpha)) *
          (Real.sqrt (d j) * Real.sqrt (d j)) * A j i := by
        rw [mul_one_div_cancel hsqrt_ne, Real.mul_self_sqrt (hd j), one_mul, mul_comm]
    _ = _ := by ring

/-- Exact Cholesky-type factorization $\Phi''_2(D) = R^\top R$ when $\alpha > 0$ and
$d_i \ge 0$ for all $i$. -/
theorem phiTwoHessian_eq_transpose_mul_self {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    phiTwoHessian alpha k_y k_u d =
      (phiTwoHessianFactor alpha k_y k_u d)ᵀ * phiTwoHessianFactor alpha k_y k_u d := by
  have hsqα : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt hα.le
  have hsqrt_ne : Real.sqrt alpha ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hsqd (l : Fin r) : Real.sqrt (d l) * Real.sqrt (d l) = d l := Real.mul_self_sqrt (hd l)
  ext a b
  rw [Matrix.mul_apply]
  rcases a with a | a | a <;> rcases b with b | b | b
  · exact block_alpha_eq_sum hα k_y k_y hd a b
  · exact block_alpha_eq_sum hα k_y k_u hd a b
  · exact block_cross_eq_sum hα k_y hd a b
  · exact block_alpha_eq_sum hα k_u k_y hd a b
  · exact block_alpha_eq_sum hα k_u k_u hd a b
  · exact block_cross_eq_sum hα k_u hd a b
  · change (Matrix.diagonal d * k_y) a b = _
    rw [show (Matrix.diagonal d * k_y) a b = (k_yᵀ * Matrix.diagonal d) b a by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]]
    simpa [mul_comm] using block_cross_eq_sum hα k_y hd b a
  · change (Matrix.diagonal d * k_u) a b = _
    rw [show (Matrix.diagonal d * k_u) a b = (k_uᵀ * Matrix.diagonal d) b a by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]]
    simpa [mul_comm] using block_cross_eq_sum hα k_u hd b a
  · change ((1 / alpha) • Matrix.diagonal d) a b =
      ∑ l : Fin r, phiTwoHessianFactor alpha k_y k_u d l (Sum.inr (Sum.inr a)) *
        phiTwoHessianFactor alpha k_y k_u d l (Sum.inr (Sum.inr b))
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      phiTwoHessianFactor_apply_mu, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    split_ifs with hab
    · subst hab
      calc (1 / alpha) * d a
          = (1 / (Real.sqrt alpha * Real.sqrt alpha)) * (Real.sqrt (d a) * Real.sqrt (d a)) := by
            rw [hsqα, hsqd]
        _ = (1 / Real.sqrt alpha * Real.sqrt (d a)) * (1 / Real.sqrt alpha * Real.sqrt (d a)) := by
            ring
    · simp

/-- Positive semidefiniteness of $\Phi''_2(D)$ whenever $\alpha > 0$ and $d_i \ge 0$ for all $i$. -/
theorem posSemidef_phiTwoHessian {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (phiTwoHessian alpha k_y k_u d).PosSemidef := by
  rw [phiTwoHessian_eq_transpose_mul_self hα k_y k_u hd]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (phiTwoHessianFactor alpha k_y k_u d)

/-- Positive semidefiniteness of $\Phi''_2(D)$ for every admissible Clarke generalized derivative
selection $D \in \partial \phi(z)$. -/
theorem posSemidef_phiTwoHessian_of_admissible {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    (phiTwoHessian alpha k_y k_u d).PosSemidef := by
  refine posSemidef_phiTwoHessian hα k_y k_u fun i ↦ ?_
  rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
  · rw [((isAdmissibleDiag_iff z d).mp hd i).1 hlt]
  · exact (((isAdmissibleDiag_iff z d).mp hd i).2.1 heq).1
  · rw [((isAdmissibleDiag_iff z d).mp hd i).2.2 hgt]
    exact zero_le_one

/-- Full 4-block embedding $\tilde{H}_2(D)$ of $\Phi''_2(D)$ onto the $(y, u, \lambda, \mu)$
space `HessianIdx m n r`, with zeros in all $\lambda$-rows and $\lambda$-columns. -/
noncomputable def hTildeTwo {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) : Matrix (HessianIdx m n r) (HessianIdx m n r) ℝ :=
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
  Matrix.fromBlocks
    (blockMatrix3
      (alpha • (k_yᵀ * D * k_y)) (alpha • (k_yᵀ * D * k_u)) 0
      (alpha • (k_uᵀ * D * k_y)) (alpha • (k_uᵀ * D * k_u)) 0
      0 0 0)
    (Matrix.of (Sum.elim (fun i j ↦ (k_yᵀ * D) i j)
      (Sum.elim (fun i j ↦ (k_uᵀ * D) i j) (fun _ _ ↦ 0))))
    (Matrix.of fun i ↦ Sum.elim (fun j ↦ (D * k_y) i j)
      (Sum.elim (fun j ↦ (D * k_u) i j) (fun _ ↦ 0)))
    ((1 / alpha) • D)

lemma hTildeTwo_def {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ) :
    hTildeTwo alpha k_y k_u d =
      let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
      Matrix.fromBlocks
        (blockMatrix3
          (alpha • (k_yᵀ * D * k_y)) (alpha • (k_yᵀ * D * k_u)) 0
          (alpha • (k_uᵀ * D * k_y)) (alpha • (k_uᵀ * D * k_u)) 0
          0 0 0)
        (Matrix.of (Sum.elim (fun i j ↦ (k_yᵀ * D) i j)
          (Sum.elim (fun i j ↦ (k_uᵀ * D) i j) (fun _ _ ↦ 0))))
        (Matrix.of fun i ↦ Sum.elim (fun j ↦ (D * k_y) i j)
          (Sum.elim (fun j ↦ (D * k_u) i j) (fun _ ↦ 0)))
        ((1 / alpha) • D) :=
  rfl

/-- Full-space factorization matrix $\tilde{R}$ for $\tilde{H}_2(D) = \tilde{R}^\top \tilde{R}$
(zero in the $\lambda$-columns). -/
noncomputable def hTildeTwoFactor {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) : Matrix (Fin r) (HessianIdx m n r) ℝ :=
  Matrix.of fun i ↦
    Sum.elim
      (Sum.elim
        (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_y i j)
        (Sum.elim
          (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_u i j)
          (fun _ ↦ 0)))
      (fun j ↦ if i = j then (1 / Real.sqrt alpha) * Real.sqrt (d i) else 0)

lemma hTildeTwoFactor_def {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ) (d : Fin r → ℝ) :
    hTildeTwoFactor alpha k_y k_u d =
      Matrix.of fun i ↦
        Sum.elim
          (Sum.elim
            (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_y i j)
            (Sum.elim
              (fun j ↦ Real.sqrt alpha * Real.sqrt (d i) * k_u i j)
              (fun _ ↦ 0)))
          (fun j ↦ if i = j then (1 / Real.sqrt alpha) * Real.sqrt (d i) else 0) :=
  rfl

/-- Projection from the 4-block vector $(v_y, v_u, v_\lambda, v_\mu)$ onto $(v_y, v_u, v_\mu)$. -/
def projYUMu {m n r : ℕ} (v : HessianIdx m n r → ℝ) : PhiHessianIdx m n r → ℝ :=
  Sum.elim (v ∘ Sum.inl ∘ Sum.inl)
    (Sum.elim (v ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr))

lemma projYUMu_def {m n r : ℕ} (v : HessianIdx m n r → ℝ) :
    projYUMu v = Sum.elim (v ∘ Sum.inl ∘ Sum.inl)
      (Sum.elim (v ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr)) :=
  rfl

/-- The quadratic form of $\tilde{H}_2(D)$ on $(y, u, \lambda, \mu)$ depends only on
$(y, u, \mu)$ and coincides with the quadratic form of $\Phi''_2(D)$. -/
theorem dotProduct_hTildeTwo_mulVec_eq_phiTwoHessian {m n r : ℕ} (alpha : ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (d : Fin r → ℝ) (v : HessianIdx m n r → ℝ) :
    v ⬝ᵥ (hTildeTwo alpha k_y k_u d *ᵥ v) =
      projYUMu v ⬝ᵥ (phiTwoHessian alpha k_y k_u d *ᵥ projYUMu v) := by
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d
  let vy := v ∘ Sum.inl ∘ Sum.inl
  let vu := v ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl
  let vmu := v ∘ Sum.inr
  rw [hTildeTwo_def, phiTwoHessian_def]
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, blockMatrix3_mulVec]
  have h12 : (Matrix.of (Sum.elim (fun i j ↦ (k_yᵀ * Matrix.diagonal d) i j)
      (Sum.elim (fun i j ↦ (k_uᵀ * Matrix.diagonal d) i j)
        (fun (_ : Fin m) (_ : Fin r) ↦ (0 : ℝ)))) *ᵥ vmu) =
      Sum.elim ((k_yᵀ * D) *ᵥ vmu) (Sum.elim ((k_uᵀ * D) *ᵥ vmu) (0 : Fin m → ℝ)) := by
    ext x
    rcases x with x | x | x <;> simp [D, Matrix.mulVec, dotProduct]
  have h21 : (Matrix.of fun i ↦ Sum.elim (fun j ↦ (Matrix.diagonal d * k_y) i j)
      (Sum.elim (fun j ↦ (Matrix.diagonal d * k_u) i j) (fun _ : Fin m ↦ (0 : ℝ)))) *ᵥ
      (v ∘ Sum.inl) =
      (D * k_y) *ᵥ vy + (D * k_u) *ᵥ vu := by
    ext i
    simp [D, Matrix.mulVec, Matrix.dotProduct_block, vy, vu, Function.comp_def]
  rw [h12, h21, dotProduct_blockMatrix3_mulVec]
  dsimp only [D, vy, vu, vmu]
  simp only [Matrix.dotProduct_block, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.zero_mulVec, add_zero, dotProduct_add, dotProduct_zero, projYUMu_def]
  ring

/-- Exact factorization $\tilde{H}_2(D) = \tilde{R}^\top \tilde{R}$ on the full 4-block space
when $\alpha > 0$ and $d_i \ge 0$ for all $i$. -/
theorem hTildeTwo_eq_transpose_mul_self {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    hTildeTwo alpha k_y k_u d =
      (hTildeTwoFactor alpha k_y k_u d)ᵀ * hTildeTwoFactor alpha k_y k_u d := by
  have hphi := phiTwoHessian_eq_transpose_mul_self hα k_y k_u hd
  ext a b
  have entry (x y : PhiHessianIdx m n r) (a' b' : HessianIdx m n r)
      (hxa : ∀ l, phiTwoHessianFactor alpha k_y k_u d l x =
        hTildeTwoFactor alpha k_y k_u d l a')
      (hyb : ∀ l, phiTwoHessianFactor alpha k_y k_u d l y =
        hTildeTwoFactor alpha k_y k_u d l b') :
      phiTwoHessian alpha k_y k_u d x y =
        ((hTildeTwoFactor alpha k_y k_u d)ᵀ * hTildeTwoFactor alpha k_y k_u d) a' b' := by
    rw [hphi]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hxa, hyb]
  have hzero (l : Fin r) (x : Fin m) :
      hTildeTwoFactor alpha k_y k_u d l (Sum.inl (Sum.inr (Sum.inr x))) = 0 := rfl
  rcases a with (a | a | a) | a <;> rcases b with (b | b | b) | b
  · exact entry (Sum.inl a) (Sum.inl b) (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact entry (Sum.inl a) (Sum.inr (Sum.inl b))
      (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr (Sum.inl b))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · exact entry (Sum.inl a) (Sum.inr (Sum.inr b)) (Sum.inl (Sum.inl a)) (Sum.inr b)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact entry (Sum.inr (Sum.inl a)) (Sum.inl b)
      (Sum.inl (Sum.inr (Sum.inl a))) (Sum.inl (Sum.inl b)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact entry (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b))
      (Sum.inl (Sum.inr (Sum.inl a))) (Sum.inl (Sum.inr (Sum.inl b))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · exact entry (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b))
      (Sum.inl (Sum.inr (Sum.inl a))) (Sum.inr b) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · exact entry (Sum.inr (Sum.inr a)) (Sum.inl b) (Sum.inr a) (Sum.inl (Sum.inl b))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact entry (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b))
      (Sum.inr a) (Sum.inl (Sum.inr (Sum.inl b))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · change (0 : ℝ) = _
    simp [Matrix.mul_apply, hzero]
  · exact entry (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) (Sum.inr a) (Sum.inr b)
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Positive semidefiniteness of $\tilde{H}_2(D)$ whenever $\alpha > 0$ and $d_i \ge 0$. -/
theorem posSemidef_hTildeTwo {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (hTildeTwo alpha k_y k_u d).PosSemidef := by
  rw [hTildeTwo_eq_transpose_mul_self hα k_y k_u hd]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (hTildeTwoFactor alpha k_y k_u d)

/-- Positive semidefiniteness of $\tilde{H}_2(D)$ for every admissible Clarke generalized
derivative selection $D \in \partial \phi(z)$. -/
theorem posSemidef_hTildeTwo_of_admissible {m n r : ℕ} {alpha : ℝ} (hα : 0 < alpha)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    (hTildeTwo alpha k_y k_u d).PosSemidef := by
  refine posSemidef_hTildeTwo hα k_y k_u fun i ↦ ?_
  rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
  · rw [((isAdmissibleDiag_iff z d).mp hd i).1 hlt]
  · exact (((isAdmissibleDiag_iff z d).mp hd i).2.1 heq).1
  · rw [((isAdmissibleDiag_iff z d).mp hd i).2.2 hgt]
    exact zero_le_one

end ActiveSetContribution

/-! ### Section 5.2: Dominant Quadratic Part $H_{11}$, $\tilde{H}_1$, $\tilde{H}_1 + \tilde{H}_2$ -/

section DominantQuadraticPart

/-- Dominant quadratic block $H_{11}$ in $(y, u, \lambda)$ inherited from the
equality-constrained doubly augmented Lagrangian framework. -/
noncomputable def hElevenBlock {m n : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (StateDesignLamIdx m n) (StateDesignLamIdx m n) ℝ :=
  let dG := deltaJacobian G_y
  blockMatrix3
    (N_yy + alpha • (dGᵀ * dG) + beta • (N_yy * N_yy))
    (N_yu + alpha • (dGᵀ * G_u) + beta • (N_yy * N_yu))
    (dGᵀ + beta • (N_yy * dGᵀ))
    (N_yuᵀ + alpha • (G_uᵀ * dG) + beta • (N_yuᵀ * N_yy))
    (N_uu + alpha • (G_uᵀ * G_u) + beta • (N_yuᵀ * N_yu))
    (G_uᵀ + beta • (N_yuᵀ * dGᵀ))
    (dG + beta • (dG * N_yy))
    (G_u + beta • (dG * N_yu))
    (beta • (dG * dGᵀ))

lemma hElevenBlock_def {m n : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) :
    hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u =
      let dG := deltaJacobian G_y
      blockMatrix3
        (N_yy + alpha • (dGᵀ * dG) + beta • (N_yy * N_yy))
        (N_yu + alpha • (dGᵀ * G_u) + beta • (N_yy * N_yu))
        (dGᵀ + beta • (N_yy * dGᵀ))
        (N_yuᵀ + alpha • (G_uᵀ * dG) + beta • (N_yuᵀ * N_yy))
        (N_uu + alpha • (G_uᵀ * G_u) + beta • (N_yuᵀ * N_yu))
        (G_uᵀ + beta • (N_yuᵀ * dGᵀ))
        (dG + beta • (dG * N_yy))
        (G_u + beta • (dG * N_yu))
        (beta • (dG * dGᵀ)) :=
  rfl

/-- Symmetry (Hermitian property over $\mathbb{R}$) of $H_{11}$ when $N_{yy}$ and $N_{uu}$
are symmetric. -/
theorem isHermitian_hElevenBlock {m n : ℕ} (alpha beta : ℝ)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu) :
    (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u)ᵀ =
    hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u
  rw [hElevenBlock_def, blockMatrix3_transpose]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hNyy, hNuu]

/-- State sensitivity matrix $S = -(\Delta G_y)^{-1} G_u$ representing $\frac{dy}{du}$ along the
linearized state equation $\Delta G_y \, dy + G_u \, du = 0$. -/
noncomputable def stateSensitivity {m n : ℕ}
    (G_y : Matrix (Fin m) (Fin m) ℝ) (G_u : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -((deltaJacobian G_y)⁻¹ * G_u)

lemma stateSensitivity_def {m n : ℕ}
    (G_y : Matrix (Fin m) (Fin m) ℝ) (G_u : Matrix (Fin m) (Fin n) ℝ) :
    stateSensitivity G_y G_u = -((deltaJacobian G_y)⁻¹ * G_u) :=
  rfl

/-- Reduced Lagrangian Hessian $H_{\mathrm{red}} = S^\top N_{yy} S + S^\top N_{yu} +
N_{yu}^\top S + N_{uu}$ on the design space $\mathbb{R}^n$, where $S = -(\Delta G_y)^{-1} G_u$. -/
noncomputable def reducedHessian {m n : ℕ}
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let S := stateSensitivity G_y G_u
  Sᵀ * N_yy * S + Sᵀ * N_yu + N_yuᵀ * S + N_uu

lemma reducedHessian_def {m n : ℕ}
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) :
    reducedHessian N_yy N_yu N_uu G_y G_u =
      let S := stateSensitivity G_y G_u
      Sᵀ * N_yy * S + Sᵀ * N_yu + N_yuᵀ * S + N_uu :=
  rfl

/-- Reduced Hessian agrees with $Z^\top \nabla^2_{(y,u)}\mathcal{N}\, Z$ for the tangent basis
$Z = \begin{pmatrix} S \\ I \end{pmatrix}$. -/
theorem reducedHessian_eq_tangent_mul {m n : ℕ}
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) :
    let S := stateSensitivity G_y G_u
    let Z : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
      Matrix.of (Sum.elim (fun i j ↦ S i j) (fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j))
    let N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks N_yy N_yu N_yuᵀ N_uu
    reducedHessian N_yy N_yu N_uu G_y G_u = Zᵀ * N * Z := by
  intro S Z N
  let S' : Fin m → Fin n → ℝ := fun i j ↦ stateSensitivity G_y G_u i j
  have hS1 (k : Fin m) (c : Fin n) : stateSensitivity G_y G_u k c = S' k c := rfl
  have hZ1 (k : Fin m) (c : Fin n) : Z (Sum.inl k) c = S' k c := rfl
  have hZ2 (k c : Fin n) : Z (Sum.inr k) c = if k = c then 1 else 0 := by
    simp [Z, Matrix.one_apply]
  rw [reducedHessian_def]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, hZ1, hZ2, hS1, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    one_mul, add_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, N]
  simp only [Finset.sum_mul]
  have hsplit : ∑ x, ((∑ x_1, S' x_1 i * N_yy x_1 x * S' x j) + N_yu x i * S' x j) =
      ∑ x, ∑ x_1, S' x_1 i * N_yy x_1 x * S' x j + ∑ x, N_yu x i * S' x j :=
    Finset.sum_add_distrib
  erw [hsplit]
  ring

/-- Symmetry of the reduced Hessian when $N_{yy}$ and $N_{uu}$ are symmetric. -/
theorem isHermitian_reducedHessian {m n : ℕ}
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu) :
    (reducedHessian N_yy N_yu N_uu G_y G_u).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change (reducedHessian N_yy N_yu N_uu G_y G_u)ᵀ = reducedHessian N_yy N_yu N_uu G_y G_u
  rw [reducedHessian_def]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hNyy, hNuu,
    Matrix.mul_assoc]
  abel

/-- Exact congruence sum-of-squares identity for the quadratic form of $H_{11}$ when
$\beta \neq 0$, $N_{yy}$ and $N_{uu}$ are symmetric, and $\Delta G_y$ is invertible. -/
theorem dotProduct_hElevenBlock_mulVec_eq {m n : ℕ} (alpha : ℝ) {beta : ℝ} (hβ : beta ≠ 0)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {G_y : Matrix (Fin m) (Fin m) ℝ} (G_u : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hUnit : IsUnit (deltaJacobian G_y))
    (v : StateDesignLamIdx m n → ℝ) :
    let dG := deltaJacobian G_y
    let S := stateSensitivity G_y G_u
    let v_y := v ∘ Sum.inl
    let v_u := v ∘ Sum.inr ∘ Sum.inl
    let v_lam := v ∘ Sum.inr ∘ Sum.inr
    let d_y := v_y - S *ᵥ v_u
    let q := N_yy *ᵥ v_y + N_yu *ᵥ v_u + dGᵀ *ᵥ v_lam
    v ⬝ᵥ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u *ᵥ v) =
      v_u ⬝ᵥ (reducedHessian N_yy N_yu N_uu G_y G_u *ᵥ v_u) +
        (1 / beta) *
          (d_y ⬝ᵥ (((alpha * beta) • (dGᵀ * dG) - (1 + beta • N_yy)) *ᵥ d_y)) +
        beta * ((q + (1 / beta) • d_y) ⬝ᵥ (q + (1 / beta) • d_y)) := by
  intro dG S v_y v_u v_lam d_y q
  have hdG_inv : deltaJacobian G_y * (deltaJacobian G_y)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (deltaJacobian G_y) ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hdG_d_y : dG *ᵥ d_y = dG *ᵥ v_y + G_u *ᵥ v_u := by
    dsimp only [dG, d_y, S]
    rw [stateSensitivity_def, Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.mulVec_neg,
      sub_neg_eq_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hdG_inv, Matrix.one_mul]
  have hvy : v_y = d_y + S *ᵥ v_u := (sub_add_cancel v_y (S *ᵥ v_u)).symm
  have h1 : v ⬝ᵥ (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u *ᵥ v) =
      v_y ⬝ᵥ (N_yy *ᵥ v_y) + 2 * (v_y ⬝ᵥ (N_yu *ᵥ v_u)) + v_u ⬝ᵥ (N_uu *ᵥ v_u) +
        alpha * ((dG *ᵥ d_y) ⬝ᵥ (dG *ᵥ d_y)) + 2 * ((dG *ᵥ d_y) ⬝ᵥ v_lam) +
        beta * (q ⬝ᵥ q) := by
    rw [hElevenBlock_def, dotProduct_blockMatrix3_mulVec]
    dsimp only [dG, v_y, v_u, v_lam]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]
    have e6 : (v ∘ Sum.inl) ⬝ᵥ (N_yy *ᵥ (N_yy *ᵥ (v ∘ Sum.inl))) =
        (N_yy *ᵥ (v ∘ Sum.inl)) ⬝ᵥ (N_yy *ᵥ (v ∘ Sum.inl)) :=
      dotProduct_mulVec_comm hNyy (v ∘ Sum.inl) (N_yy *ᵥ (v ∘ Sum.inl)) |>.trans
        (dotProduct_comm _ _)
    have e7 : (v ∘ Sum.inl) ⬝ᵥ (N_yy *ᵥ (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl))) =
        (N_yy *ᵥ (v ∘ Sum.inl)) ⬝ᵥ (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl)) :=
      dotProduct_mulVec_comm hNyy (v ∘ Sum.inl) (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl)) |>.trans
        (dotProduct_comm _ _)
    have e8 : (v ∘ Sum.inl) ⬝ᵥ (N_yy *ᵥ ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr))) =
        (N_yy *ᵥ (v ∘ Sum.inl)) ⬝ᵥ ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) :=
      dotProduct_mulVec_comm hNyy (v ∘ Sum.inl) _ |>.trans (dotProduct_comm _ _)
    have e12 : (v ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ (deltaJacobian G_y *ᵥ (N_yy *ᵥ (v ∘ Sum.inl))) =
        ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) ⬝ᵥ (N_yy *ᵥ (v ∘ Sum.inl)) :=
      (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)
    have e13 : (v ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ
          (deltaJacobian G_y *ᵥ (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl))) =
        ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) ⬝ᵥ
          (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl)) :=
      (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)
    have e14 : (v ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ
          (deltaJacobian G_y *ᵥ ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr))) =
        ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) ⬝ᵥ
          ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) :=
      (dotProduct_transpose_mulVec _ _ _).trans (dotProduct_comm _ _)
    rw [e6, e7, e8, e12, e13, e14]
    change _ = v_y ⬝ᵥ (N_yy *ᵥ v_y) + 2 * (v_y ⬝ᵥ (N_yu *ᵥ v_u)) + v_u ⬝ᵥ (N_uu *ᵥ v_u) +
      alpha * ((dG *ᵥ d_y) ⬝ᵥ (dG *ᵥ d_y)) + 2 * ((dG *ᵥ d_y) ⬝ᵥ v_lam) + beta * (q ⬝ᵥ q)
    rw [hdG_d_y]
    dsimp only [q, dG, v_y, v_u, v_lam]
    simp only [dotProduct_add, add_dotProduct,
      dotProduct_comm (G_u *ᵥ (v ∘ Sum.inr ∘ Sum.inl)) (deltaJacobian G_y *ᵥ (v ∘ Sum.inl)),
      dotProduct_comm (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl)) (N_yy *ᵥ (v ∘ Sum.inl)),
      dotProduct_comm ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)) (N_yy *ᵥ (v ∘ Sum.inl)),
      dotProduct_comm ((deltaJacobian G_y)ᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr))
        (N_yu *ᵥ (v ∘ Sum.inr ∘ Sum.inl)),
      dotProduct_comm (v ∘ Sum.inr ∘ Sum.inr) (deltaJacobian G_y *ᵥ (v ∘ Sum.inl)),
      dotProduct_comm (v ∘ Sum.inr ∘ Sum.inr) (G_u *ᵥ (v ∘ Sum.inr ∘ Sum.inl))]
    ring
  have h2 : v_y ⬝ᵥ (N_yy *ᵥ v_y) + 2 * (v_y ⬝ᵥ (N_yu *ᵥ v_u)) + v_u ⬝ᵥ (N_uu *ᵥ v_u) =
      d_y ⬝ᵥ (N_yy *ᵥ d_y) + 2 * (d_y ⬝ᵥ (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u)) +
        v_u ⬝ᵥ (reducedHessian N_yy N_yu N_uu G_y G_u *ᵥ v_u) := by
    have hs1 : d_y ⬝ᵥ (N_yy *ᵥ (S *ᵥ v_u)) = (S *ᵥ v_u) ⬝ᵥ (N_yy *ᵥ d_y) :=
      dotProduct_mulVec_comm hNyy d_y (S *ᵥ v_u)
    have hs2 : v_u ⬝ᵥ ((Sᵀ * N_yy * S) *ᵥ v_u) = (S *ᵥ v_u) ⬝ᵥ (N_yy *ᵥ (S *ᵥ v_u)) := by
      rw [Matrix.mul_assoc, dotProduct_transpose_mul_mulVec, ← Matrix.mulVec_mulVec]
    have hs3 : v_u ⬝ᵥ ((Sᵀ * N_yu) *ᵥ v_u) = (S *ᵥ v_u) ⬝ᵥ (N_yu *ᵥ v_u) :=
      dotProduct_transpose_mul_mulVec S N_yu v_u v_u
    have hs4 : v_u ⬝ᵥ ((N_yuᵀ * S) *ᵥ v_u) = (S *ᵥ v_u) ⬝ᵥ (N_yu *ᵥ v_u) := by
      rw [dotProduct_transpose_mul_mulVec, dotProduct_comm]
    conv_lhs => rw [hvy]
    rw [reducedHessian_def]
    dsimp only [S] at hs1 hs2 hs3 hs4 ⊢
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hs1, hs2,
      hs3, hs4]
    ring
  have h3 : (dG *ᵥ d_y) ⬝ᵥ v_lam =
      d_y ⬝ᵥ q - d_y ⬝ᵥ (N_yy *ᵥ d_y) - d_y ⬝ᵥ (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u) := by
    have hlam : dGᵀ *ᵥ v_lam = q - N_yy *ᵥ d_y - (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u) := by
      have hq : q = N_yy *ᵥ d_y + (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u) + dGᵀ *ᵥ v_lam := by
        simp only [q]
        conv_lhs => rw [hvy, Matrix.mulVec_add]
        abel
      rw [hq]
      abel
    calc (dG *ᵥ d_y) ⬝ᵥ v_lam
        = v_lam ⬝ᵥ (dG *ᵥ d_y) := dotProduct_comm _ _
      _ = d_y ⬝ᵥ (dGᵀ *ᵥ v_lam) := (dotProduct_transpose_mulVec dG d_y v_lam).symm
      _ = d_y ⬝ᵥ (q - N_yy *ᵥ d_y - (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u)) := by rw [hlam]
      _ = d_y ⬝ᵥ q - d_y ⬝ᵥ (N_yy *ᵥ d_y) - d_y ⬝ᵥ (N_yy *ᵥ (S *ᵥ v_u) + N_yu *ᵥ v_u) := by
          simp [dotProduct_sub]
  have h4 : (1 / beta) *
        (d_y ⬝ᵥ (((alpha * beta) • (dGᵀ * dG) - (1 + beta • N_yy)) *ᵥ d_y)) +
      beta * ((q + (1 / beta) • d_y) ⬝ᵥ (q + (1 / beta) • d_y)) =
      alpha * ((dG *ᵥ d_y) ⬝ᵥ (dG *ᵥ d_y)) - d_y ⬝ᵥ (N_yy *ᵥ d_y) + 2 * (d_y ⬝ᵥ q) +
        beta * (q ⬝ᵥ q) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul, dotProduct_transpose_mul_mulVec, dotProduct_comm q d_y]
    field_simp [hβ]
    ring
  rw [h1, h2, h3]
  linarith [h4]

/-- Exact equivalence for positive definiteness of $H_{11}$ when $\beta > 0$, $N_{yy}, N_{uu}$
are symmetric, and $\Delta G_y$ is invertible:
$H_{11} \succ 0 \iff H_{\mathrm{red}} \succ 0 \land
\alpha\beta\,\Delta G_y^\top \Delta G_y \succ I + \beta N_{yy}$. -/
theorem posDef_hElevenBlock_iff {m n : ℕ} (alpha : ℝ) {beta : ℝ} (hβ : 0 < beta)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu) (hUnit : IsUnit (deltaJacobian G_y)) :
    (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u).PosDef ↔
      (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef ∧
        ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
          (1 + beta • N_yy)).PosDef := by
  let dG := deltaJacobian G_y
  let S := stateSensitivity G_y G_u
  let H11 := hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u
  let Hred := reducedHessian N_yy N_yu N_uu G_y G_u
  let My := (alpha * beta) • (dGᵀ * dG) - (1 + beta • N_yy)
  have hdGT_unit : IsUnit dGᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hUnit ⊢
    simpa [dG, Matrix.det_transpose] using hUnit
  have hdGT_inv : dGᵀ * (dGᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv dGᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hdGT_unit)
  have hMy_herm : My.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    change Myᵀ = My
    simp only [My, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_one, hNyy]
  have hHred_herm : Hred.IsHermitian := isHermitian_reducedHessian N_yu G_y G_u hNyy hNuu
  have hH11_herm : H11.IsHermitian := isHermitian_hElevenBlock alpha beta N_yu G_y G_u hNyy hNuu
  constructor
  · intro hH11
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hHred_herm fun vu hvu ↦ ?_,
        Matrix.PosDef.of_dotProduct_mulVec_pos hMy_herm fun dy hdy ↦ ?_⟩
    · let vlam : Fin m → ℝ := -((dGᵀ)⁻¹ *ᵥ (N_yy *ᵥ (S *ᵥ vu) + N_yu *ᵥ vu))
      let v : StateDesignLamIdx m n → ℝ := Sum.elim (S *ᵥ vu) (Sum.elim vu vlam)
      have hv : v ≠ 0 := fun h0 ↦ hvu (funext fun i ↦ congr_fun h0 (Sum.inr (Sum.inl i)))
      have hpos : 0 < v ⬝ᵥ (H11 *ᵥ v) := by simpa using hH11.dotProduct_mulVec_pos hv
      have hquad := dotProduct_hElevenBlock_mulVec_eq alpha hβ.ne' N_yu G_u N_uu hNyy hUnit v
      dsimp only at hquad
      rw [show v ∘ Sum.inl = S *ᵥ vu from rfl, show v ∘ Sum.inr ∘ Sum.inl = vu from rfl,
        show v ∘ Sum.inr ∘ Sum.inr = vlam from rfl] at hquad
      have hq0 : N_yy *ᵥ (S *ᵥ vu) + N_yu *ᵥ vu + (deltaJacobian G_y)ᵀ *ᵥ vlam = 0 := by
        change N_yy *ᵥ (S *ᵥ vu) + N_yu *ᵥ vu + dGᵀ *ᵥ vlam = 0
        simp only [vlam, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hdGT_inv, Matrix.one_mulVec,
          add_neg_cancel]
      rw [sub_self, hq0] at hquad
      simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, smul_zero] at hquad
      change 0 < star vu ⬝ᵥ (Hred *ᵥ vu)
      rw [star_trivial]
      simpa [Hred, ← hquad] using hpos
    · let vlam : Fin m → ℝ := -((dGᵀ)⁻¹ *ᵥ (N_yy *ᵥ dy + (1 / beta) • dy))
      let v : StateDesignLamIdx m n → ℝ := Sum.elim dy (Sum.elim 0 vlam)
      have hv : v ≠ 0 := fun h0 ↦ hdy (funext fun i ↦ congr_fun h0 (Sum.inl i))
      have hpos : 0 < v ⬝ᵥ (H11 *ᵥ v) := by simpa using hH11.dotProduct_mulVec_pos hv
      have hquad := dotProduct_hElevenBlock_mulVec_eq alpha hβ.ne' N_yu G_u N_uu hNyy hUnit v
      dsimp only at hquad
      rw [show v ∘ Sum.inl = dy from rfl, show v ∘ Sum.inr ∘ Sum.inl = 0 from rfl,
        show v ∘ Sum.inr ∘ Sum.inr = vlam from rfl] at hquad
      have hdy' : dy - stateSensitivity G_y G_u *ᵥ 0 = dy := by simp
      have hq' : N_yy *ᵥ dy + N_yu *ᵥ 0 + (deltaJacobian G_y)ᵀ *ᵥ vlam + (1 / beta) • dy = 0 := by
        change N_yy *ᵥ dy + N_yu *ᵥ 0 + dGᵀ *ᵥ vlam + (1 / beta) • dy = 0
        simp only [vlam, Matrix.mulVec_zero, add_zero, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          hdGT_inv, Matrix.one_mulVec]
        abel
      rw [hdy', hq'] at hquad
      simp only [Matrix.mulVec_zero, dotProduct_zero, zero_add, mul_zero, add_zero] at hquad
      rw [hquad] at hpos
      change 0 < star dy ⬝ᵥ (My *ᵥ dy)
      rw [star_trivial]
      simpa [My] using (mul_pos_iff_of_pos_left (one_div_pos.mpr hβ)).mp hpos
  · rintro ⟨hHred, hMy⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH11_herm fun v hv ↦ ?_
    have hquad := dotProduct_hElevenBlock_mulVec_eq alpha hβ.ne' N_yu G_u N_uu hNyy hUnit v
    let vu := v ∘ Sum.inr ∘ Sum.inl
    let dy := v ∘ Sum.inl - S *ᵥ vu
    let q := N_yy *ᵥ (v ∘ Sum.inl) + N_yu *ᵥ vu + dGᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr)
    have ht1 : 0 ≤ vu ⬝ᵥ (Hred *ᵥ vu) := by
      simpa using hHred.posSemidef.dotProduct_mulVec_nonneg vu
    have ht2 : 0 ≤ (1 / beta) * (dy ⬝ᵥ (My *ᵥ dy)) :=
      mul_nonneg (one_div_pos.mpr hβ).le (by simpa using hMy.posSemidef.dotProduct_mulVec_nonneg dy)
    have ht3 : 0 ≤ beta * ((q + (1 / beta) • dy) ⬝ᵥ (q + (1 / beta) • dy)) :=
      mul_nonneg hβ.le (dotProduct_self_star_nonneg (q + (1 / beta) • dy))
    change 0 < star v ⬝ᵥ (H11 *ᵥ v)
    rw [star_trivial, hquad]
    by_cases hvu0 : vu ≠ 0
    · have hp1 : 0 < vu ⬝ᵥ (Hred *ᵥ vu) := by simpa using hHred.dotProduct_mulVec_pos hvu0
      linarith
    · push Not at hvu0
      by_cases hdy0 : dy ≠ 0
      · have hp2 : 0 < (1 / beta) * (dy ⬝ᵥ (My *ᵥ dy)) :=
          mul_pos (one_div_pos.mpr hβ) (by simpa using hMy.dotProduct_mulVec_pos hdy0)
        linarith
      · push Not at hdy0
        have hvy0 : v ∘ Sum.inl = 0 := by
          simpa [dy, hvu0] using hdy0
        have hq_ne : q + (1 / beta) • dy ≠ 0 := by
          intro hq0
          apply hv
          rw [hdy0, smul_zero, add_zero] at hq0
          have hlam' : dGᵀ *ᵥ (v ∘ Sum.inr ∘ Sum.inr) = 0 := by
            simpa [q, hvy0, hvu0] using hq0
          have hvlam0 : v ∘ Sum.inr ∘ Sum.inr = 0 :=
            ((Matrix.mulVec_injective_of_isUnit hdGT_unit).eq_iff (b := 0)).mp
              (by simpa using hlam')
          ext i
          rcases i with i | i | i
          · exact congr_fun hvy0 i
          · exact congr_fun hvu0 i
          · exact congr_fun hvlam0 i
        have hp3 : 0 < beta * ((q + (1 / beta) • dy) ⬝ᵥ (q + (1 / beta) • dy)) :=
          mul_pos hβ (by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hq_ne)
        linarith

/-- Positive definiteness of $H_{11}$ under the state contraction $\|G_y\|_2 \le \rho < 1$,
reduced Hessian positivity $H_{\mathrm{red}} \succ 0$, and
$\alpha\beta\,\Delta G_y^\top \Delta G_y \succ I + \beta N_{yy}$. -/
theorem posDef_hElevenBlock_of_l2_opNorm_le {m n : ℕ} (alpha : ℝ) {beta rho : ℝ}
    (hβ : 0 < beta) {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu)
    (hG : ‖G_y‖ ≤ rho) (hρ : rho < 1)
    (hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef)
    (hState : ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
      (1 + beta • N_yy)).PosDef) :
    (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u).PosDef :=
  (posDef_hElevenBlock_iff alpha hβ N_yu G_u hNyy hNuu
    (isUnit_deltaJacobian_of_l2_opNorm_le hG hρ)).mpr ⟨hRed, hState⟩

/-- Dominant quadratic block $\tilde{H}_1 = \mathrm{diag}\bigl(H_{11},
\beta k_y k_y^\top - \frac{1}{\alpha} I\bigr)$ on `HessianIdx m n r`. -/
noncomputable def hTildeOne {m n r : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (HessianIdx m n r) (HessianIdx m n r) ℝ :=
  Matrix.fromBlocks
    (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u) 0
    0 (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ))

lemma hTildeOne_def {m n r : ℕ} (alpha beta : ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_yu : Matrix (Fin m) (Fin n) ℝ)
    (N_uu : Matrix (Fin n) (Fin n) ℝ) (G_y : Matrix (Fin m) (Fin m) ℝ)
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ) :
    hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y =
      Matrix.fromBlocks
        (hElevenBlock alpha beta N_yy N_yu N_uu G_y G_u) 0
        0 (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)) :=
  rfl

/-- Positive definiteness of the multiplier block $\beta k_y k_y^\top - \frac{1}{\alpha} I$
from $\alpha > 0$ and $\alpha\beta k_y k_y^\top \succ I$. -/
theorem posDef_muBlock {m r : ℕ} {alpha : ℝ} (hα : 0 < alpha) (beta : ℝ)
    {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef) :
    (beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have heq : beta • (k_y * k_yᵀ) - (1 / alpha) • (1 : Matrix (Fin r) (Fin r) ℝ) =
      (1 / alpha) • ((alpha * beta) • (k_y * k_yᵀ) - 1) := by
    rw [smul_sub, smul_smul]
    congr 1
    rw [← mul_assoc, one_div_mul_cancel hα.ne', one_mul]
  rw [heq]
  exact hk.smul (one_div_pos.mpr hα)

/-- The condition $\alpha\beta k_y k_y^\top \succ I$ (with $\alpha, \beta > 0$) implies
$k_y k_y^\top \succ 0$ and therefore full row rank of $k_y$ (`Function.Injective k_y.vecMul`). -/
theorem vecMul_injective_of_posDef_mul_transpose {m r : ℕ} {alpha beta : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta) {k_y : Matrix (Fin r) (Fin m) ℝ}
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef) :
    Function.Injective k_y.vecMul := by
  have h1 : ((alpha * beta) • (k_y * k_yᵀ)).PosDef := by
    have heq : (alpha * beta) • (k_y * k_yᵀ) =
        (1 : Matrix (Fin r) (Fin r) ℝ) + ((alpha * beta) • (k_y * k_yᵀ) - 1) :=
      (add_sub_cancel _ _).symm
    rw [heq]
    exact Matrix.PosDef.one.add hk
  have h2 : (k_y * k_yᵀ).PosDef := by
    have heq : k_y * k_yᵀ = (1 / (alpha * beta)) • ((alpha * beta) • (k_y * k_yᵀ)) := by
      rw [smul_smul, one_div_mul_cancel (mul_pos hα hβ).ne', one_smul]
    rw [heq]
    exact h1.smul (one_div_pos.mpr (mul_pos hα hβ))
  intro x₁ x₂ h
  change x₁ ᵥ* k_y = x₂ ᵥ* k_y at h
  have hmv : (k_y * k_yᵀ) *ᵥ x₁ = (k_y * k_yᵀ) *ᵥ x₂ := by
    calc (k_y * k_yᵀ) *ᵥ x₁ = k_y *ᵥ (k_yᵀ *ᵥ x₁) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = k_y *ᵥ (x₁ ᵥ* k_y) := by rw [Matrix.mulVec_transpose]
      _ = k_y *ᵥ (x₂ ᵥ* k_y) := by rw [h]
      _ = k_y *ᵥ (k_yᵀ *ᵥ x₂) := by rw [← Matrix.mulVec_transpose]
      _ = (k_y * k_yᵀ) *ᵥ x₂ := Matrix.mulVec_mulVec _ _ _
  exact h2.mulVec_injective hmv

/-- Positive definiteness of the dominant quadratic block $\tilde{H}_1$ under state contraction
$\|G_y\|_2 \le \rho < 1$, reduced design Hessian positivity $H_{\mathrm{red}} \succ 0$,
$\alpha\beta\,\Delta G_y^\top \Delta G_y \succ I + \beta N_{yy}$, and
$\alpha\beta\,k_y k_y^\top \succ I$. -/
theorem posDef_hTildeOne {m n r : ℕ} {alpha beta rho : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu)
    (hG : ‖G_y‖ ≤ rho) (hρ : rho < 1)
    (hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef)
    (hState : ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
      (1 + beta • N_yy)).PosDef)
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef) :
    (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y).PosDef := by
  rw [hTildeOne_def]
  exact posDef_fromBlocks_zero
    (posDef_hElevenBlock_of_l2_opNorm_le alpha hβ N_yu G_u hNyy hNuu hG hρ hRed hState)
    (posDef_muBlock hα beta hk)

/-- Positive definiteness of $\tilde{H}_1 + \tilde{H}_2(D)$ for every admissible generalized
derivative selection $D \in \partial \phi(z)$ under state contraction, reduced Hessian
positivity $H_{\mathrm{red}} \succ 0$, and the $\alpha\beta$ spectral dominance conditions. -/
theorem posDef_hTildeOne_add_hTildeTwo {m n r : ℕ} {alpha beta rho : ℝ}
    (hα : 0 < alpha) (hβ : 0 < beta)
    {N_yy : Matrix (Fin m) (Fin m) ℝ} (N_yu : Matrix (Fin m) (Fin n) ℝ)
    {N_uu : Matrix (Fin n) (Fin n) ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    (G_u : Matrix (Fin m) (Fin n) ℝ) (k_y : Matrix (Fin r) (Fin m) ℝ)
    (k_u : Matrix (Fin r) (Fin n) ℝ)
    (hNyy : N_yyᵀ = N_yy) (hNuu : N_uuᵀ = N_uu)
    (hG : ‖G_y‖ ≤ rho) (hρ : rho < 1)
    (hRed : (reducedHessian N_yy N_yu N_uu G_y G_u).PosDef)
    (hState : ((alpha * beta) • ((deltaJacobian G_y)ᵀ * deltaJacobian G_y) -
      (1 + beta • N_yy)).PosDef)
    (hk : ((alpha * beta) • (k_y * k_yᵀ) - (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef)
    {z d : Fin r → ℝ} (hd : IsAdmissibleDiag z d) :
    (hTildeOne alpha beta N_yy N_yu N_uu G_y G_u k_y + hTildeTwo alpha k_y k_u d).PosDef :=
  (posDef_hTildeOne hα hβ N_yu G_u k_y hNyy hNuu hG hρ hRed hState hk).add_posSemidef
    (posSemidef_hTildeTwo_of_admissible hα k_y k_u hd)

end DominantQuadraticPart

end Papers.arxiv_2606_02925
