module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.ODEProjection

/-!
# Right Annihilators, 4-PI Projection Lemma, and Main SOF Stabilization LPI

Right annihilators of 4-PI operators (Definition 9), the Hilbert-space / 4-PI Projection Lemma
(Lemma 10), and the main Static Output Feedback (SOF) stabilization LPI theorem (Theorem 11) of
Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.IsRightAnnihilator`: right annihilator predicate for 4-PI operators
  (Definition 9).
- `Papers.arxiv_2605_16631.fourPI_projection_lemma`: sufficient projection lemma for 4-PI
  operators on $\mathbb{R}L_2$ (Lemma 10).
- `Papers.arxiv_2605_16631.AugState`, `Papers.arxiv_2605_16631.sofBlockPhi`, and
  `Papers.arxiv_2605_16631.sof_stabilization_lpi_step`: main two-stage SOF synthesis LPI
  guaranteeing invertibility of $F$ and closed-loop Lyapunov dissipation for $L = F^{-1} Z$
  (Theorem 11).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

public section

private noncomputable def matCLM {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private lemma matCLM_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    matCLM A x = WithLp.toLp 2 (Matrix.mulVec A x.ofLp) := rfl

private lemma matCLM_mul {r k c : ℕ} (A : Matrix (Fin r) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin c) ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) := by
  ext x i; simp [matCLM_apply, Matrix.mulVec_mulVec]

/-! ### Right Annihilators of 4-PI Operators (Definition 9) -/

/-- Right annihilator predicate for 4-PI operators (Definition 9, of
Braghini, Tognetti, and Peet, `arXiv:2605.16631v1`): given $\mathcal{R} \in \Pi_{q,n}^{p,m}$,
an operator $\mathcal{S} \in \Pi_{n,l}^{m,k}$ is a right annihilator of $\mathcal{R}$ if
$\mathcal{R}(\mathcal{S}\mathbf{x}) = 0$ for all $\mathbf{x} \in \mathbb{R}L_2^{k,l}$. -/
@[expose] def IsRightAnnihilator {p q m n k l : ℕ}
    (R : RL2 m n →L[ℝ] RL2 p q) (S : RL2 k l →L[ℝ] RL2 m n) : Prop :=
  IsFourPI R ∧ IsFourPI S ∧ ∀ x : RL2 k l, R (S x) = 0

/-- Unfolding lemma for `IsRightAnnihilator`. -/
theorem isRightAnnihilator_def {p q m n k l : ℕ}
    (R : RL2 m n →L[ℝ] RL2 p q) (S : RL2 k l →L[ℝ] RL2 m n) :
    IsRightAnnihilator R S = (IsFourPI R ∧ IsFourPI S ∧ ∀ x : RL2 k l, R (S x) = 0) := rfl

/-- Characterization lemma for `IsRightAnnihilator`. -/
@[simp]
theorem isRightAnnihilator_iff {p q m n k l : ℕ}
    (R : RL2 m n →L[ℝ] RL2 p q) (S : RL2 k l →L[ℝ] RL2 m n) :
    IsRightAnnihilator R S ↔ IsFourPI R ∧ IsFourPI S ∧ ∀ x : RL2 k l, R (S x) = 0 := Iff.rfl

/-! ### 4-PI / Hilbert-Space Projection Lemma (Lemma 10) -/

/-- Projection Lemma for 4-PI operators on $\mathbb{R}L_2$ (Lemma 10,
of Braghini, Tognetti, and Peet, `arXiv:2605.16631v1`): if $\mathcal{R}$ and $\mathcal{S}$ are
right annihilators of $\mathcal{U}$ and $\mathcal{V}$, respectively, and there exists a 4-PI
operator $\mathcal{X}$ with
$\mathcal{Q} + \mathcal{U}^*\mathcal{X}\mathcal{V}
  + \mathcal{V}^*\mathcal{X}^*\mathcal{U} \preccurlyeq 0$,
then $\mathcal{S}^*\mathcal{Q}\mathcal{S} \preccurlyeq 0$ and
$\mathcal{R}^*\mathcal{Q}\mathcal{R} \preccurlyeq 0$. -/
theorem fourPI_projection_lemma {m n p q r s k l i j : ℕ}
    (V : RL2 m n →L[ℝ] RL2 p q) (U : RL2 m n →L[ℝ] RL2 r s)
    (Q : RL2 m n →L[ℝ] RL2 m n) (_hQsa : Q.adjoint = Q)
    (R : RL2 i j →L[ℝ] RL2 m n) (S : RL2 k l →L[ℝ] RL2 m n)
    (hR : IsRightAnnihilator U R) (hS : IsRightAnnihilator V S)
    (X : RL2 p q →L[ℝ] RL2 r s) (_hX : IsFourPI X)
    (hLMI : OpNonpos (Q + U.adjoint.comp (X.comp V) + V.adjoint.comp (X.adjoint.comp U))) :
    OpNonpos (S.adjoint.comp (Q.comp S)) ∧ OpNonpos (R.adjoint.comp (Q.comp R)) := by
  refine ⟨fun y => ?_, fun v => ?_⟩
  · have h1 := hLMI (S y)
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right] at h1
    have hVS : V (S y) = 0 := hS.2.2 y
    rw [hVS, map_zero, map_zero, inner_zero_right, add_zero,
      ContinuousLinearMap.adjoint_inner_right V, hVS, inner_zero_left, add_zero] at h1
    simp only [ContinuousLinearMap.comp_apply]
    rwa [ContinuousLinearMap.adjoint_inner_right S]
  · have h1 := hLMI (R v)
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right] at h1
    have hUR : U (R v) = 0 := hR.2.2 v
    rw [hUR, map_zero, map_zero, inner_zero_right, add_zero,
      ContinuousLinearMap.adjoint_inner_right U, hUR, inner_zero_left, add_zero] at h1
    simp only [ContinuousLinearMap.comp_apply]
    rwa [ContinuousLinearMap.adjoint_inner_right R]

/-! ### Main SOF Stabilization LPI and Invertibility Theorem (Theorem 11) -/

/-- Augmented Hilbert space $\mathbb{R}^{n_u} \times \mathbb{R}L_2^{m, n}$ carrying the
two-stage Static Output Feedback LPI operator $\Phi$ in Theorem 11. -/
abbrev AugState (n_u m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n_u) × RL2 m n)

section BlockOps

private noncomputable def blockCLM {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (E₁ × E₂) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  let top := A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
    A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  let bot := A₂₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
    A₂₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  e.symm.toContinuousLinearMap.comp ((top.prod bot).comp e.toContinuousLinearMap)

private lemma blockCLM_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂)
    (z : WithLp 2 (E₁ × E₂)) :
    blockCLM A₁₁ A₁₂ A₂₁ A₂₂ z =
      WithLp.toLp 2 (A₁₁ z.ofLp.1 + A₁₂ z.ofLp.2, A₂₁ z.ofLp.1 + A₂₂ z.ofLp.2) := rfl

private lemma blockCLM_adjoint {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A₁₁ : E₁ →L[ℝ] E₁) (A₁₂ : E₂ →L[ℝ] E₁)
    (A₂₁ : E₁ →L[ℝ] E₂) (A₂₂ : E₂ →L[ℝ] E₂) :
    (blockCLM A₁₁ A₁₂ A₂₁ A₂₂).adjoint =
      blockCLM A₁₁.adjoint A₂₁.adjoint A₁₂.adjoint A₂₂.adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [blockCLM_apply, WithLp.prod_inner_apply, inner_add_left, inner_add_right,
    ← ContinuousLinearMap.adjoint_inner_left A₁₁,
    ← ContinuousLinearMap.adjoint_inner_left A₁₂,
    ← ContinuousLinearMap.adjoint_inner_left A₂₁,
    ← ContinuousLinearMap.adjoint_inner_left A₂₂]
  ring

end BlockOps

/-- Upper-triangular block operator $\Phi$ in Equation (12) of Theorem 11:
$$
\Phi = \begin{bmatrix}
  -F + \frac{\epsilon}{2} I & \mathcal{B}^*\mathcal{P}\mathcal{T} + Z\mathcal{C} - F\mathcal{K} \\
  0 & \mathcal{T}^*\mathcal{P}(\mathcal{A} + \mathcal{B}\mathcal{K} + \alpha \mathcal{T})
\end{bmatrix}.
$$ -/
noncomputable def sofBlockPhi {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Z : Matrix (Fin n_u) (Fin n_y) ℝ)
    (α ε : ℝ) :
    AugState n_u m n →L[ℝ] AugState n_u m n :=
  let F_op := (Matrix.toEuclideanLin F).toContinuousLinearMap
  let Z_op := (Matrix.toEuclideanLin Z).toContinuousLinearMap
  blockCLM
    (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)))
    (B.adjoint.comp (P.comp T) + Z_op.comp C - F_op.comp K_op)
    0
    (T.adjoint.comp (P.comp (A + B.comp K_op + α • T)))

/-- Symmetric block operator $\mathcal{Q}$ in the elimination factorization of $\Phi + \Phi^*$
in Theorem 11. -/
noncomputable def sofBlockQ {n_u m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (α ε : ℝ) :
    AugState n_u m n →L[ℝ] AugState n_u m n :=
  let A_sf := A + B.comp K_op + α • T
  blockCLM
    (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)))
    (B.adjoint.comp (P.comp T))
    (T.adjoint.comp (P.comp B))
    (T.adjoint.comp (P.comp A_sf) + A_sf.adjoint.comp (P.comp T))

private lemma blockCLM_phi_elim {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (A₁₁ Q₁₁ F_op : E₁ →L[ℝ] E₁)
    (A₁₂ Q₁₂ : E₂ →L[ℝ] E₁)
    (Q₂₁ : E₁ →L[ℝ] E₂)
    (A₂₂ Q₂₂ : E₂ →L[ℝ] E₂)
    (M_op : E₂ →L[ℝ] E₁)
    (U_b V_b : WithLp 2 (E₁ × E₂) →L[ℝ] E₁)
    (h11 : A₁₁ + A₁₁.adjoint = Q₁₁ - F_op - F_op.adjoint)
    (h12 : A₁₂ = Q₁₂ + F_op.comp M_op)
    (h21 : Q₁₂.adjoint = Q₂₁)
    (h22 : A₂₂ + A₂₂.adjoint = Q₂₂)
    (hU_app : ∀ z, U_b z = z.ofLp.1)
    (hV_app : ∀ z, V_b z = -z.ofLp.1 + M_op z.ofLp.2) :
    blockCLM A₁₁ A₁₂ 0 A₂₂ + (blockCLM A₁₁ A₁₂ 0 A₂₂).adjoint =
      blockCLM Q₁₁ Q₁₂ Q₂₁ Q₂₂ + U_b.adjoint.comp (F_op.comp V_b) +
        V_b.adjoint.comp (F_op.adjoint.comp U_b) := by
  have hU_adj : ∀ w : E₁, U_b.adjoint w = WithLp.toLp 2 (w, (0 : E₂)) := by
    intro w
    refine ext_inner_left ℝ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hU_app, WithLp.prod_inner_apply]
    simp
  have hV_adj : ∀ w : E₁, V_b.adjoint w = WithLp.toLp 2 (-w, M_op.adjoint w) := by
    intro w
    refine ext_inner_left ℝ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hV_app, WithLp.prod_inner_apply]
    change _ = ⟪u.ofLp.1, -w⟫_ℝ + ⟪u.ofLp.2, M_op.adjoint w⟫_ℝ
    rw [inner_add_left, inner_neg_left, inner_neg_right,
      ← ContinuousLinearMap.adjoint_inner_right M_op]
  have hadj_Phi : (blockCLM A₁₁ A₁₂ 0 A₂₂).adjoint =
      blockCLM A₁₁.adjoint 0 A₁₂.adjoint A₂₂.adjoint := by
    rw [blockCLM_adjoint, map_zero]
  have hadj12 : A₁₂.adjoint = Q₂₁ + M_op.adjoint.comp F_op.adjoint := by
    rw [h12, map_add, ContinuousLinearMap.adjoint_comp, h21]
  ext z
  refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_)
  · rw [add_apply, add_apply, add_apply, hadj_Phi]
    simp only [blockCLM_apply, ContinuousLinearMap.comp_apply,
      hU_adj, hV_adj, hU_app, hV_app, WithLp.ofLp_add,
      Prod.fst_add, zero_apply, zero_add]
    have h11z := congrArg (fun op : E₁ →L[ℝ] E₁ => op z.ofLp.1) h11
    have h12z := congrArg (fun op : E₂ →L[ℝ] E₁ => op z.ofLp.2) h12
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply] at h11z h12z
    calc A₁₁ z.ofLp.1 + A₁₂ z.ofLp.2 + (A₁₁.adjoint z.ofLp.1 + 0)
        = (A₁₁ z.ofLp.1 + A₁₁.adjoint z.ofLp.1) + A₁₂ z.ofLp.2 := by abel
      _ = Q₁₁ z.ofLp.1 - F_op z.ofLp.1 - F_op.adjoint z.ofLp.1 +
            (Q₁₂ z.ofLp.2 + F_op (M_op z.ofLp.2)) := by rw [h11z, h12z]
      _ = Q₁₁ z.ofLp.1 + Q₁₂ z.ofLp.2 +
            F_op (-z.ofLp.1 + M_op z.ofLp.2) + -F_op.adjoint z.ofLp.1 := by
          simp only [map_add, map_neg]; abel
  · rw [add_apply, add_apply, add_apply, hadj_Phi]
    simp only [blockCLM_apply, ContinuousLinearMap.comp_apply,
      hU_adj, hV_adj, hU_app, WithLp.ofLp_add, Prod.snd_add, zero_apply, add_zero, zero_add]
    have h21z := congrArg (fun op : E₁ →L[ℝ] E₂ => op z.ofLp.1) hadj12
    have h22z := congrArg (fun op : E₂ →L[ℝ] E₂ => op z.ofLp.2) h22
    simp only [add_apply, ContinuousLinearMap.comp_apply] at h21z h22z
    calc A₂₂ z.ofLp.2 + (A₁₂.adjoint z.ofLp.1 + A₂₂.adjoint z.ofLp.2)
        = A₁₂.adjoint z.ofLp.1 + (A₂₂ z.ofLp.2 + A₂₂.adjoint z.ofLp.2) := by abel
      _ = (Q₂₁ z.ofLp.1 + M_op.adjoint (F_op.adjoint z.ofLp.1)) + Q₂₂ z.ofLp.2 := by
          rw [h21z, h22z]
      _ = Q₂₁ z.ofLp.1 + Q₂₂ z.ofLp.2 + M_op.adjoint (F_op.adjoint z.ofLp.1) := by abel

private lemma sofBlockPhi_add_adjoint {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (F_op : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (Z_op : EuclideanSpace ℝ (Fin n_y) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L_op : EuclideanSpace ℝ (Fin n_y) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (α ε : ℝ) (U_b V_b : AugState n_u m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hPsa : P.adjoint = P) (hFL : F_op.comp L_op = Z_op)
    (hU_app : ∀ z, U_b z = z.ofLp.1)
    (hV_app : ∀ z, V_b z = -z.ofLp.1 + (L_op.comp C - K_op) z.ofLp.2) :
    let Phi := blockCLM
      (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)))
      (B.adjoint.comp (P.comp T) + Z_op.comp C - F_op.comp K_op) 0
      (T.adjoint.comp (P.comp (A + B.comp K_op + α • T)))
    Phi + Phi.adjoint =
      sofBlockQ T A B K_op P α ε + U_b.adjoint.comp (F_op.comp V_b) +
        V_b.adjoint.comp (F_op.adjoint.comp U_b) := by
  have hA11_eq : (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u))) +
      (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u))).adjoint =
      ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)) - F_op - F_op.adjoint := by
    have hadj_smul :
        ((ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u))).adjoint =
          (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)) := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro a b
      simp [inner_smul_left, inner_smul_right]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_neg, hadj_smul]
    have hε2 : (ε / 2) • x + (ε / 2) • x = ε • x := by rw [← add_smul, add_halves]
    rw [show -F_op x + (ε / 2) • x + (-F_op.adjoint x + (ε / 2) • x) =
      ((ε / 2) • x + (ε / 2) • x) - F_op x - F_op.adjoint x by abel, hε2]
  have hA12_eq : B.adjoint.comp (P.comp T) + Z_op.comp C - F_op.comp K_op =
      B.adjoint.comp (P.comp T) + F_op.comp (L_op.comp C - K_op) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [← hFL, ContinuousLinearMap.comp_apply]
    abel
  have hadj_BPT : (B.adjoint.comp (P.comp T)).adjoint = T.adjoint.comp (P.comp B) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hPsa, ContinuousLinearMap.comp_assoc]
  have hA22_eq : T.adjoint.comp (P.comp (A + B.comp K_op + α • T)) +
      (T.adjoint.comp (P.comp (A + B.comp K_op + α • T))).adjoint =
      T.adjoint.comp (P.comp (A + B.comp K_op + α • T)) +
        (A + B.comp K_op + α • T).adjoint.comp (P.comp T) := by
    congr 1
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hPsa, ContinuousLinearMap.comp_assoc]
  dsimp only [sofBlockQ]
  exact blockCLM_phi_elim
    (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)))
    (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u))) F_op
    (B.adjoint.comp (P.comp T) + Z_op.comp C - F_op.comp K_op)
    (B.adjoint.comp (P.comp T))
    (T.adjoint.comp (P.comp B))
    (T.adjoint.comp (P.comp (A + B.comp K_op + α • T)))
    (T.adjoint.comp (P.comp (A + B.comp K_op + α • T)) +
      (A + B.comp K_op + α • T).adjoint.comp (P.comp T))
    (L_op.comp C - K_op) U_b V_b hA11_eq hA12_eq hadj_BPT hA22_eq hU_app hV_app

/-- Block operator $\mathcal{U} = \begin{bmatrix} I_{n_u} & 0 \end{bmatrix}$ on `AugState`. -/
@[expose] noncomputable def sofBlockU (n_u m n : ℕ) :
    AugState n_u m n →L[ℝ] EuclideanSpace ℝ (Fin n_u) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u))
      (RL2 m n)).toContinuousLinearMap

/-- Block operator
$\mathcal{V} = \begin{bmatrix} -I_{n_u} & L\mathcal{C} - \mathcal{K} \end{bmatrix}$
on `AugState`. -/
@[expose] noncomputable def sofBlockV {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    AugState n_u m n →L[ℝ] EuclideanSpace ℝ (Fin n_u) :=
  let L_op := (Matrix.toEuclideanLin L).toContinuousLinearMap
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)
  ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)) +
    (L_op.comp C - K_op).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n))).comp
    e.toContinuousLinearMap

/-- Right annihilator
$\mathcal{S} = \begin{bmatrix} L\mathcal{C} - \mathcal{K} \\ I \end{bmatrix}$
of $\mathcal{V}$ in Theorem 11. -/
@[expose] noncomputable def sofBlockS {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    RL2 m n →L[ℝ] AugState n_u m n :=
  let L_op := (Matrix.toEuclideanLin L).toContinuousLinearMap
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)
  e.symm.toContinuousLinearMap.comp
    ((L_op.comp C - K_op).prod (ContinuousLinearMap.id ℝ (RL2 m n)))

@[simp]
theorem sofBlockU_apply (n_u m n : ℕ) (z : AugState n_u m n) :
    sofBlockU n_u m n z = z.ofLp.1 := rfl

@[simp]
theorem sofBlockV_apply {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) (z : AugState n_u m n) :
    sofBlockV C K_op L z =
      -z.ofLp.1 + ((Matrix.toEuclideanLin L).toContinuousLinearMap (C z.ofLp.2) - K_op z.ofLp.2) :=
  rfl

@[simp]
theorem sofBlockS_apply {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) (x : RL2 m n) :
    sofBlockS C K_op L x =
      WithLp.toLp 2 ((Matrix.toEuclideanLin L).toContinuousLinearMap (C x) - K_op x, x) :=
  rfl

theorem sofBlockV_comp_sofBlockS {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) (x : RL2 m n) :
    sofBlockV C K_op L (sofBlockS C K_op L x) = 0 := by
  simp

@[simp]
theorem sofBlockPhi_apply {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Z : Matrix (Fin n_u) (Fin n_y) ℝ)
    (α ε : ℝ) (z : AugState n_u m n) :
    sofBlockPhi T A B C K_op P F Z α ε z = WithLp.toLp 2
      ((-(Matrix.toEuclideanLin F).toContinuousLinearMap z.ofLp.1 + (ε / 2) • z.ofLp.1) +
        (B.adjoint (P (T z.ofLp.2)) +
          (Matrix.toEuclideanLin Z).toContinuousLinearMap (C z.ofLp.2) -
          (Matrix.toEuclideanLin F).toContinuousLinearMap (K_op z.ofLp.2)),
       T.adjoint (P ((A + B.comp K_op + α • T) z.ofLp.2))) := by
  simp only [sofBlockPhi, blockCLM_apply, add_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, zero_apply, zero_add, ContinuousLinearMap.comp_apply]

section FourPIBridge

/-- Isometric linear equivalence identifying `AugState n_u m n` with `RL2 (n_u + m) n`. -/
@[expose] noncomputable def augStateEquivRL2 (n_u m n : ℕ) :
    AugState n_u m n ≃ₗᵢ[ℝ] RL2 (n_u + m) n where
  toFun z := mkRL2
    (WithLp.toLp 2 (Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp.1.ofLp))
    z.ofLp.2.ofLp.2
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 fun i => w.ofLp.1.ofLp (Fin.castAdd m i),
     mkRL2 (WithLp.toLp 2 fun j => w.ofLp.1.ofLp (Fin.natAdd n_u j)) w.ofLp.2)
  left_inv z := by
    refine WithLp.ofLp_injective _ (Prod.ext ?_ (rl2_ext ?_ rfl))
    · ext i; simp [mkRL2_def]
    · ext j; simp [mkRL2_def]
  right_inv w := by
    refine rl2_ext ?_ rfl
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [mkRL2_def]
    · simp [mkRL2_def]
  map_add' z₁ z₂ := by
    refine rl2_ext ?_ rfl
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [mkRL2_def]
    · simp [mkRL2_def]
  map_smul' c z := by
    refine rl2_ext ?_ rfl
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [mkRL2_def]
    · simp [mkRL2_def]
  norm_map' z := by
    let y : RL2 (n_u + m) n :=
      mkRL2 (WithLp.toLp 2 (Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp.1.ofLp)) z.ofLp.2.ofLp.2
    change ‖y‖ = ‖z‖
    have hsq : ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_rl2_sq, WithLp.prod_norm_sq_eq_of_L2, norm_rl2_sq]
      dsimp only [y]
      rw [mkRL2_fst, mkRL2_snd, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      have h1 : ∑ i : Fin n_u, ‖(WithLp.toLp 2
          (Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp.1.ofLp) :
          EuclideanSpace ℝ (Fin (n_u + m))).ofLp (Fin.castAdd m i)‖ ^ 2 =
          ∑ i : Fin n_u, ‖z.ofLp.1.ofLp i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp
      have h2 : ∑ j : Fin m, ‖(WithLp.toLp 2
          (Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp.1.ofLp) :
          EuclideanSpace ℝ (Fin (n_u + m))).ofLp (Fin.natAdd n_u j)‖ ^ 2 =
          ∑ j : Fin m, ‖z.ofLp.2.ofLp.1.ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by simp
      rw [h1, h2]
      change ∑ i, ‖z.ofLp.1.ofLp i‖ ^ 2 + ∑ j, ‖z.ofLp.2.ofLp.1.ofLp j‖ ^ 2 +
          ‖z.ofLp.2.ofLp.2‖ ^ 2 =
        ∑ i, ‖z.ofLp.1.ofLp i‖ ^ 2 +
          (∑ j, ‖z.ofLp.2.ofLp.1.ofLp j‖ ^ 2 + ‖z.ofLp.2.ofLp.2‖ ^ 2)
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric bounded linear map identifying `AugState n_u m n` with `RL2 (n_u + m) n`. -/
@[expose] noncomputable def augToRL2CLM (n_u m n : ℕ) :
    AugState n_u m n →L[ℝ] RL2 (n_u + m) n :=
  (augStateEquivRL2 n_u m n).toLinearIsometry.toContinuousLinearMap

/-- Inverse isometric bounded linear map from `RL2 (n_u + m) n` to `AugState n_u m n`. -/
@[expose] noncomputable def rl2ToAugCLM (n_u m n : ℕ) :
    RL2 (n_u + m) n →L[ℝ] AugState n_u m n :=
  (augStateEquivRL2 n_u m n).symm.toLinearIsometry.toContinuousLinearMap

theorem augToRL2CLM_apply (n_u m n : ℕ) (z : AugState n_u m n) :
    augToRL2CLM n_u m n z = mkRL2
      (WithLp.toLp 2 (Fin.addCases z.ofLp.1.ofLp z.ofLp.2.ofLp.1.ofLp)) z.ofLp.2.ofLp.2 := rfl

theorem rl2ToAugCLM_apply (n_u m n : ℕ) (w : RL2 (n_u + m) n) :
    rl2ToAugCLM n_u m n w = WithLp.toLp 2
      (WithLp.toLp 2 fun i => w.ofLp.1.ofLp (Fin.castAdd m i),
       mkRL2 (WithLp.toLp 2 fun j => w.ofLp.1.ofLp (Fin.natAdd n_u j)) w.ofLp.2) := rfl

@[simp]
theorem rl2ToAugCLM_augToRL2CLM (n_u m n : ℕ) (z : AugState n_u m n) :
    rl2ToAugCLM n_u m n (augToRL2CLM n_u m n z) = z :=
  (augStateEquivRL2 n_u m n).symm_apply_apply z

@[simp]
theorem augToRL2CLM_rl2ToAugCLM (n_u m n : ℕ) (w : RL2 (n_u + m) n) :
    augToRL2CLM n_u m n (rl2ToAugCLM n_u m n w) = w :=
  (augStateEquivRL2 n_u m n).apply_symm_apply w

@[simp]
theorem augToRL2CLM_norm (n_u m n : ℕ) (z : AugState n_u m n) :
    ‖augToRL2CLM n_u m n z‖ = ‖z‖ :=
  (augStateEquivRL2 n_u m n).norm_map z

theorem augToRL2_adjoint (n_u m n : ℕ) :
    (augToRL2CLM n_u m n).adjoint = rl2ToAugCLM n_u m n := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro w z
  have h1 : ⟪w, augToRL2CLM n_u m n z⟫_ℝ =
      ⟪augToRL2CLM n_u m n (rl2ToAugCLM n_u m n w), augToRL2CLM n_u m n z⟫_ℝ := by
    rw [show augToRL2CLM n_u m n (rl2ToAugCLM n_u m n w) = w from
      (augStateEquivRL2 n_u m n).apply_symm_apply w]
  rw [h1]
  exact ((augStateEquivRL2 n_u m n).inner_map_map (rl2ToAugCLM n_u m n w) z).symm

private lemma rl2ToAug_adjoint (n_u m n : ℕ) :
    (rl2ToAugCLM n_u m n).adjoint = augToRL2CLM n_u m n := by
  rw [← augToRL2_adjoint, ContinuousLinearMap.adjoint_adjoint]

private lemma rl2Zero_adjoint (n : ℕ) :
    (rl2ZeroEquiv n).toLinearIsometry.toContinuousLinearMap.adjoint =
      (rl2ZeroEquiv n).symm.toLinearIsometry.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro a b
  exact ((rl2ZeroEquiv n).inner_map_map ((rl2ZeroEquiv n).symm a) b).symm

private lemma rl2Zero_symm_adjoint (n : ℕ) :
    (rl2ZeroEquiv n).symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      (rl2ZeroEquiv n).toLinearIsometry.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro a b
  exact (rl2ZeroEquiv n).inner_map_map a ((rl2ZeroEquiv n).symm b)

private lemma integrable_poly_mul_coord {n : ℕ} (q : Polynomial ℝ) (f : L2Vec n) (j : Fin n) :
    Integrable (fun θ => q.eval θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hf1 : Integrable (f : ℝ → EuclideanSpace ℝ (Fin n)) unitMeasure := hf2.integrable one_le_two
  have hcoord_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) :=
    (continuous_apply j).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
  refine (hf1.norm.const_mul (max M₀ 0)).mono'
    (q.continuous.aestronglyMeasurable.mul
      (hcoord_cont.comp_aestronglyMeasurable hf2.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hM₀ θ hθ) (le_max_left _ _))
    ?_ (abs_nonneg _) (le_max_right _ _)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((f : ℝ → EuclideanSpace ℝ (Fin n)) θ) j

private lemma integral_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitMeasure) :
    Integrable (fun θ => ∑ i ∈ s, f i θ) unitMeasure ∧
      (∫ θ, ∑ i ∈ s, f i θ ∂unitMeasure) = ∑ i ∈ s, ∫ θ, f i θ ∂unitMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) unitMeasure := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]; exact ha_int.add hs_int
    · simp only [Finset.sum_insert ha]; rw [integral_add ha_int hs_int, hs_eq]

private lemma sum_ite_eq_mul {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    (∑ j : Fin n, (if i = j then c else 0) * f j) = c * f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isFourPI_matrix_comp {p q m n : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {T : RL2 m n →L[ℝ] RL2 q 0} (hT : IsFourPI T) :
    IsFourPI (((rl2ZeroEquiv p).toLinearIsometry.toContinuousLinearMap).comp
      ((matCLM M).comp
        (((rl2ZeroEquiv q).symm.toLinearIsometry.toContinuousLinearMap).comp T))) := by
  rcases hT with ⟨a, rfl⟩
  refine ⟨⟨M * a.P, fun i j => ∑ k : Fin q, Polynomial.C (M i k) * a.Q₁ k j, 0, 0, 0, 0⟩, ?_⟩
  ext v
  refine rl2_ext ?_ ?_
  · ext i
    have heval_sum : ∀ (j : Fin n) (θ : ℝ),
        (∑ k : Fin q, Polynomial.C (M i k) * a.Q₁ k j).eval θ =
          ∑ k : Fin q, M i k * (a.Q₁ k j).eval θ := fun j θ => by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, rl2ZeroEquiv_apply, rl2ZeroEquiv_symm_apply,
      mkRL2_fst, WithLp.ofLp_toLp, matCLM_apply, FourPIParams.toCLM_apply_fst,
      Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
      Matrix.mul_apply, Finset.sum_mul, heval_sum]
    have hint : ∀ j : Fin n,
        (∫ θ, (∑ k : Fin q, M i k * (a.Q₁ k j).eval θ) * (v.ofLp.2 θ).ofLp j ∂unitMeasure) =
        ∑ k : Fin q, M i k *
          ∫ θ, (a.Q₁ k j).eval θ * (v.ofLp.2 θ).ofLp j ∂unitMeasure := by
      intro j
      have hint_eq :
          (fun θ => (∑ k : Fin q, M i k * (a.Q₁ k j).eval θ) * (v.ofLp.2 θ).ofLp j) =
          (fun θ => ∑ k : Fin q, M i k *
            ((a.Q₁ k j).eval θ * (v.ofLp.2 θ).ofLp j)) := by
        ext θ; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      rw [hint_eq, (integral_finset_sum_unit Finset.univ _ fun k _ =>
        (integrable_poly_mul_coord (a.Q₁ k j) v.ofLp.2 j).const_mul (M i k)).2]
      simp only [← smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    · calc (∑ j : Fin n, ∫ θ,
            (∑ k : Fin q, M i k * (a.Q₁ k j).eval θ *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) ∂unitMeasure)
          = ∑ j : Fin n, ∫ θ,
              (∑ k : Fin q, M i k * (a.Q₁ k j).eval θ) *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun _ => by
              dsimp only; rw [Finset.sum_mul])
        _ = ∑ j : Fin n, ∑ k : Fin q, M i k *
              ∫ θ, (a.Q₁ k j).eval θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            Finset.sum_congr rfl fun j _ => hint j
        _ = ∑ k : Fin q, ∑ j : Fin n, M i k *
              ∫ θ, (a.Q₁ k j).eval θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            Finset.sum_comm
        _ = ∑ k : Fin q, M i k *
              ∑ j : Fin n, ∫ θ, (a.Q₁ k j).eval θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  · rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2 unitMeasure] with s _
    ext i; exact Fin.elim0 i

private lemma isFourPI_mat_sub {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    IsFourPI (((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap).comp
      ((matCLM L).comp C - K_op)) := by
  have h1 : ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap).comp
      ((matCLM L).comp C - K_op) =
      ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap).comp
        ((matCLM L).comp (((rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap).comp
          ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))) -
      ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op) := by
    ext x
    refine rl2_ext rfl ?_
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2 unitMeasure] with s _
    ext i; exact Fin.elim0 i
  rw [h1]
  exact (isFourPI_matrix_comp L hC).sub hK

private lemma fourPI_snd_diag_eq {p q d : ℕ} (P : Matrix (Fin p) (Fin q) ℝ)
    (Q₁ : Fin p → Fin d → Polynomial ℝ) (v : RL2 q d) :
    (FourPIParams.mk P Q₁ 0 (fun i j => if i = j then 1 else 0) 0 0).toCLM v =
      mkRL2 ((FourPIParams.mk P Q₁ 0 (fun i j => if i = j then 1 else 0) 0 0).toCLM v).ofLp.1
        v.ofLp.2 := by
  refine rl2_ext rfl ?_
  rw [Lp.ext_iff]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae _ v] with s hs
  rw [hs]
  ext i
  simp only [mkRL2_snd, Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
    zero_add, evalPoly2_zero, MeasureTheory.integral_zero, add_zero, apply_ite (Polynomial.eval s),
    Polynomial.eval_one, sum_ite_eq_mul, one_mul]

theorem isFourPI_sofU_rl2 (n_u m n : ℕ) :
    IsFourPI (((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap).comp
      ((sofBlockU n_u m n).comp (rl2ToAugCLM n_u m n))) := by
  let P_u : Matrix (Fin n_u) (Fin (n_u + m)) ℝ :=
    Matrix.of fun i idx => Fin.addCases (fun j => if i = j then (1 : ℝ) else 0) (fun _ => 0) idx
  refine ⟨⟨P_u, 0, 0, 0, 0, 0⟩, ?_⟩
  ext w
  refine rl2_ext ?_ ?_
  · ext i
    simp only [ContinuousLinearMap.comp_apply, sofBlockU_apply, rl2ToAugCLM_apply,
      FourPIParams.toCLM_apply_fst, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
      MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero, P_u, Matrix.of_apply,
      Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, sum_ite_eq_mul, one_mul,
      WithLp.ofLp_toLp]
    rfl
  · rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2 unitMeasure] with s _
    ext i; exact Fin.elim0 i

theorem isFourPI_sofV_rl2 {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    IsFourPI (((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap).comp
      ((sofBlockV C K_op L).comp (rl2ToAugCLM n_u m n))) := by
  rcases isFourPI_mat_sub C hC K_op hK L with ⟨a, ha⟩
  let P_v : Matrix (Fin n_u) (Fin (n_u + m)) ℝ :=
    Matrix.of fun i idx =>
      Fin.addCases (fun j => if i = j then (-1 : ℝ) else 0) (fun j => a.P i j) idx
  refine ⟨⟨P_v, a.Q₁, 0, 0, 0, 0⟩, ?_⟩
  ext w
  refine rl2_ext ?_ ?_
  · ext i
    have ha_fst := congrArg (fun u : RL2 n_u 0 => u.ofLp.1.ofLp i)
      (DFunLike.congr_fun ha ((rl2ToAugCLM n_u m n w).ofLp.2))
    simp only [ContinuousLinearMap.comp_apply, FourPIParams.toCLM_apply_fst, sub_apply] at ha_fst
    simp only [ContinuousLinearMap.comp_apply, sofBlockV_apply,
      FourPIParams.toCLM_apply_fst, P_v, Matrix.of_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, sum_ite_eq_mul, neg_one_mul]
    have hrhs_eq :
        ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin L))
          (C (rl2ToAugCLM n_u m n w).ofLp.2) -
          K_op (rl2ToAugCLM n_u m n w).ofLp.2).ofLp i =
        (∑ j : Fin m, a.P i j * (rl2ToAugCLM n_u m n w).ofLp.2.ofLp.1.ofLp j) +
        ∑ j : Fin n, ∫ θ, (a.Q₁ i j).eval θ *
          ((rl2ToAugCLM n_u m n w).ofLp.2.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
          ∂unitMeasure := ha_fst.symm
    have hrhs_zero : ∀ v : EuclideanSpace ℝ (Fin n_u),
        ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap v).ofLp.1.ofLp i =
          v.ofLp i := fun _ => rfl
    rw [hrhs_zero, PiLp.add_apply, PiLp.neg_apply, hrhs_eq]
    simp only [rl2ToAugCLM_apply, mkRL2_fst, mkRL2_snd, WithLp.ofLp_toLp]
    ring
  · rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2 unitMeasure] with s _
    ext i; exact Fin.elim0 i

theorem isFourPI_sofS_rl2 {n_u n_y m n : ℕ}
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    (L : Matrix (Fin n_u) (Fin n_y) ℝ) :
    IsFourPI ((augToRL2CLM n_u m n).comp (sofBlockS C K_op L)) := by
  rcases isFourPI_mat_sub C hC K_op hK L with ⟨a, ha⟩
  let P_s : Matrix (Fin (n_u + m)) (Fin m) ℝ :=
    Matrix.of fun idx j =>
      Fin.addCases (fun i => a.P i j) (fun i => if i = j then (1 : ℝ) else 0) idx
  let Q1_s : Fin (n_u + m) → Fin n → Polynomial ℝ :=
    fun idx j => Fin.addCases (fun i => a.Q₁ i j) (fun _ => 0) idx
  let R0_s : Fin n → Fin n → Polynomial ℝ := fun i j => if i = j then 1 else 0
  refine ⟨⟨P_s, Q1_s, 0, R0_s, 0, 0⟩, ?_⟩
  ext x
  rw [fourPI_snd_diag_eq P_s Q1_s x]
  refine rl2_ext ?_ rfl
  ext idx
  simp only [ContinuousLinearMap.comp_apply, sofBlockS_apply, augToRL2CLM_apply,
    FourPIParams.toCLM_apply_fst, mkRL2_fst, WithLp.ofLp_toLp]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
  · have ha_fst := congrArg (fun u : RL2 n_u 0 => u.ofLp.1.ofLp i) (DFunLike.congr_fun ha x)
    simp only [ContinuousLinearMap.comp_apply, FourPIParams.toCLM_apply_fst, sub_apply] at ha_fst
    simp only [Fin.addCases_left, P_s, Q1_s, Matrix.of_apply]
    exact ha_fst
  · simp only [Fin.addCases_right, P_s, Q1_s, Matrix.of_apply,
      Polynomial.eval_zero, zero_mul, MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero,
      sum_ite_eq_mul, one_mul]

theorem isFourPI_sofR_rl2 (n_u m n : ℕ) :
    IsFourPI ((augToRL2CLM n_u m n).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u))
          (RL2 m n)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n)))) := by
  let P_r : Matrix (Fin (n_u + m)) (Fin m) ℝ :=
    Matrix.of fun idx j => Fin.addCases (fun _ => 0) (fun i => if i = j then (1 : ℝ) else 0) idx
  let R0_r : Fin n → Fin n → Polynomial ℝ := fun i j => if i = j then 1 else 0
  refine ⟨⟨P_r, 0, 0, R0_r, 0, 0⟩, ?_⟩
  ext x
  rw [fourPI_snd_diag_eq P_r 0 x]
  refine rl2_ext ?_ rfl
  ext idx
  simp only [ContinuousLinearMap.comp_apply, augToRL2CLM_apply,
    FourPIParams.toCLM_apply_fst, Pi.zero_apply, Polynomial.eval_zero, zero_mul,
    MeasureTheory.integral_zero, Finset.sum_const_zero, add_zero, mkRL2_fst, WithLp.ofLp_toLp,
    ContinuousLinearMap.inr_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
  · simp [P_r]
  · simp only [Fin.addCases_right, P_r, Matrix.of_apply, sum_ite_eq_mul, one_mul]
    rfl

end FourPIBridge

private lemma sofBlockQ_adjoint {n_u m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n) (hPsa : P.adjoint = P) (α ε : ℝ) :
    (sofBlockQ T A B K_op P α ε).adjoint = sofBlockQ T A B K_op P α ε := by
  dsimp only [sofBlockQ]
  rw [blockCLM_adjoint]
  congr 1
  · ext x; simp [ContinuousLinearMap.adjoint_id]
  · ext x; simp [ContinuousLinearMap.adjoint_comp, hPsa]
  · ext x; simp [ContinuousLinearMap.adjoint_comp, hPsa]
  · ext x; simp only [map_add, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hPsa, add_apply, ContinuousLinearMap.comp_apply]
    abel

private lemma sof_quad_S_identity {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (L : Matrix (Fin n_u) (Fin n_y) ℝ)
    (L_op : EuclideanSpace ℝ (Fin n_y) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hL_eq : L_op = (Matrix.toEuclideanLin L).toContinuousLinearMap)
    (α ε : ℝ) (x : RL2 m n) :
    let M_op := L_op.comp C - K_op
    let A_cl := A + B.comp (L_op.comp C)
    ⟪sofBlockS C K_op L x, sofBlockQ T A B K_op P α ε (sofBlockS C K_op L x)⟫_ℝ =
      ε * ‖M_op x‖ ^ 2 +
        ⟪x, (A_cl.adjoint.comp (P.comp T) + T.adjoint.comp (P.comp A_cl) +
          (2 * α) • (T.adjoint.comp (P.comp T))) x⟫_ℝ := by
  intro M_op A_cl
  obtain ⟨A_sf, hAsf_eq⟩ : ∃ A_sf, A_sf = A + B.comp K_op + α • T := ⟨_, rfl⟩
  have hAcl_eq : A_sf + B.comp M_op = A_cl + α • T := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp only [hAsf_eq, A_cl, M_op, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hS_eval : sofBlockS C K_op L x = WithLp.toLp 2 (M_op x, x) := by
    rw [sofBlockS_apply, ← hL_eq]; rfl
  rw [hS_eval]; dsimp only [sofBlockQ]
  rw [blockCLM_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.comp_apply, ← hAsf_eq]
  have h1 : ⟪M_op x, B.adjoint (P (T x))⟫_ℝ + ⟪x, A_sf.adjoint (P (T x))⟫_ℝ =
      ⟪x, (A_sf + B.comp M_op).adjoint (P (T x))⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right B, ContinuousLinearMap.adjoint_inner_right A_sf,
      ContinuousLinearMap.adjoint_inner_right (A_sf + B.comp M_op), add_apply,
      ContinuousLinearMap.comp_apply, inner_add_left]
    ring
  have h2 : ⟪x, T.adjoint (P (B (M_op x)))⟫_ℝ + ⟪x, T.adjoint (P (A_sf x))⟫_ℝ =
      ⟪x, T.adjoint (P ((A_sf + B.comp M_op) x))⟫_ℝ := by
    simp_rw [ContinuousLinearMap.adjoint_inner_right T]
    rw [add_apply, ContinuousLinearMap.comp_apply, map_add, inner_add_right]
    ring
  have h3 : ⟪x, (A_sf + B.comp M_op).adjoint (P (T x))⟫_ℝ +
      ⟪x, T.adjoint (P ((A_sf + B.comp M_op) x))⟫_ℝ =
      ⟪x, A_cl.adjoint (P (T x))⟫_ℝ + ⟪x, T.adjoint (P (A_cl x))⟫_ℝ +
        2 * α * ⟪x, T.adjoint (P (T x))⟫_ℝ := by
    rw [hAcl_eq, ContinuousLinearMap.adjoint_inner_right (A_cl + α • T)]
    simp only [add_apply, smul_apply, map_add, map_smul,
      inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
      RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_right A_cl,
      ContinuousLinearMap.adjoint_inner_right T]
    ring
  linarith

private lemma comp_three_adjoint {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    [NormedAddCommGroup E₄] [InnerProductSpace ℝ E₄] [CompleteSpace E₄]
    (f : E₃ →L[ℝ] E₄) (g : E₂ →L[ℝ] E₃) (h : E₁ →L[ℝ] E₂) :
    (f.comp (g.comp h)).adjoint = h.adjoint.comp (g.adjoint.comp f.adjoint) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc]

private lemma hilbert_lmi_conj {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (eA : E₁ →L[ℝ] E₂) (eAinv : E₂ →L[ℝ] E₁)
    (heA : eA.adjoint = eAinv) (heAinv : eAinv.adjoint = eA)
    (eZ : F₁ →L[ℝ] F₂) (eZinv : F₂ →L[ℝ] F₁)
    (heZ : eZ.adjoint = eZinv) (heZinv : eZinv.adjoint = eZ)
    (hZid : ∀ u : F₁, eZinv (eZ u) = u)
    (Q_b : E₁ →L[ℝ] E₁) (U_b V_b : E₁ →L[ℝ] F₁) (F_op : F₁ →L[ℝ] F₁)
    (hNonpos : OpNonpos (Q_b + U_b.adjoint.comp (F_op.comp V_b) +
      V_b.adjoint.comp (F_op.adjoint.comp U_b))) :
    OpNonpos (eA.comp (Q_b.comp eAinv) +
      (eZ.comp (U_b.comp eAinv)).adjoint.comp
        ((eZ.comp (F_op.comp eZinv)).comp (eZ.comp (V_b.comp eAinv))) +
      (eZ.comp (V_b.comp eAinv)).adjoint.comp
        ((eZ.comp (F_op.comp eZinv)).adjoint.comp (eZ.comp (U_b.comp eAinv)))) := by
  intro w
  have hU_adj : (eZ.comp (U_b.comp eAinv)).adjoint = eA.comp (U_b.adjoint.comp eZinv) := by
    rw [comp_three_adjoint, heAinv, heZ]
  have hV_adj : (eZ.comp (V_b.comp eAinv)).adjoint = eA.comp (V_b.adjoint.comp eZinv) := by
    rw [comp_three_adjoint, heAinv, heZ]
  have hX_adj : (eZ.comp (F_op.comp eZinv)).adjoint = eZ.comp (F_op.adjoint.comp eZinv) := by
    rw [comp_three_adjoint, heZinv, heZ]
  have hconj : (eA.comp (Q_b.comp eAinv) +
      (eZ.comp (U_b.comp eAinv)).adjoint.comp
        ((eZ.comp (F_op.comp eZinv)).comp (eZ.comp (V_b.comp eAinv))) +
      (eZ.comp (V_b.comp eAinv)).adjoint.comp
        ((eZ.comp (F_op.comp eZinv)).adjoint.comp (eZ.comp (U_b.comp eAinv)))) w =
      eA ((Q_b + U_b.adjoint.comp (F_op.comp V_b) +
        V_b.adjoint.comp (F_op.adjoint.comp U_b)) (eAinv w)) := by
    rw [hU_adj, hV_adj, hX_adj]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hZid, map_add]
  rw [hconj, ← ContinuousLinearMap.adjoint_inner_left eA, heA]
  exact hNonpos (eAinv w)

private lemma sof_projection_step_aux {n_u m n : ℕ}
    (Q_b : AugState n_u m n →L[ℝ] AugState n_u m n)
    (U_b V_b : AugState n_u m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (S_b : RL2 m n →L[ℝ] AugState n_u m n)
    (F_op : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (eAug : AugState n_u m n →L[ℝ] RL2 (n_u + m) n)
    (eAugInv : RL2 (n_u + m) n →L[ℝ] AugState n_u m n)
    (eZero : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 n_u 0)
    (eZeroInv : RL2 n_u 0 →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (R_rl2 : RL2 m n →L[ℝ] RL2 (n_u + m) n)
    (hQ_sa : Q_b.adjoint = Q_b)
    (heAug_adj : eAug.adjoint = eAugInv)
    (heAugInv_adj : eAugInv.adjoint = eAug)
    (heZero_adj : eZero.adjoint = eZeroInv)
    (heZeroInv_adj : eZeroInv.adjoint = eZero)
    (hAug_inv : ∀ z : AugState n_u m n, eAugInv (eAug z) = z)
    (hzero_id : ∀ u : EuclideanSpace ℝ (Fin n_u), eZeroInv (eZero u) = u)
    (hU_pi : IsFourPI (eZero.comp (U_b.comp eAugInv)))
    (hR_pi : IsFourPI R_rl2)
    (hV_pi : IsFourPI (eZero.comp (V_b.comp eAugInv)))
    (hS_pi : IsFourPI (eAug.comp S_b))
    (hX_pi : IsFourPI (eZero.comp (F_op.comp eZeroInv)))
    (hUR : ∀ x : RL2 m n, eZero (U_b (eAugInv (R_rl2 x))) = 0)
    (hVS : ∀ x : RL2 m n, eZero (V_b (eAugInv (eAug (S_b x)))) = 0)
    (hNonpos : OpNonpos (Q_b + U_b.adjoint.comp (F_op.comp V_b) +
      V_b.adjoint.comp (F_op.adjoint.comp U_b))) :
    OpNonpos (S_b.adjoint.comp (Q_b.comp S_b)) := by
  have hQ_rl2_sa : (eAug.comp (Q_b.comp eAugInv)).adjoint = eAug.comp (Q_b.comp eAugInv) := by
    rw [comp_three_adjoint, heAugInv_adj, heAug_adj, hQ_sa]
  have hR_ann : IsRightAnnihilator (eZero.comp (U_b.comp eAugInv)) R_rl2 :=
    ⟨hU_pi, hR_pi, fun x => hUR x⟩
  have hS_ann : IsRightAnnihilator (eZero.comp (V_b.comp eAugInv)) (eAug.comp S_b) :=
    ⟨hV_pi, hS_pi, fun x => hVS x⟩
  have hLMI_rl2 := hilbert_lmi_conj eAug eAugInv heAug_adj heAugInv_adj eZero eZeroInv
    heZero_adj heZeroInv_adj hzero_id Q_b U_b V_b F_op hNonpos
  obtain ⟨hS_nonpos, _⟩ := fourPI_projection_lemma (eZero.comp (V_b.comp eAugInv))
    (eZero.comp (U_b.comp eAugInv)) (eAug.comp (Q_b.comp eAugInv)) hQ_rl2_sa
    R_rl2 (eAug.comp S_b) hR_ann hS_ann (eZero.comp (F_op.comp eZeroInv)) hX_pi hLMI_rl2
  intro x
  have hSx := hS_nonpos x
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right (eAug.comp S_b)] at hSx
  rw [hAug_inv, ← ContinuousLinearMap.adjoint_inner_left eAug, heAug_adj, hAug_inv] at hSx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right S_b]
  exact hSx

private lemma sof_projection_step {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    (P : RL2 m n →L[ℝ] RL2 m n) (hPsa : P.adjoint = P)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ) (L : Matrix (Fin n_u) (Fin n_y) ℝ)
    (F_op : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (L_op : EuclideanSpace ℝ (Fin n_y) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hF_eq : F_op = (Matrix.toEuclideanLin F).toContinuousLinearMap)
    (hL_eq : L_op = (Matrix.toEuclideanLin L).toContinuousLinearMap)
    {α ε : ℝ} (hε : 0 < ε)
    (hNonpos : OpNonpos (sofBlockQ T A B K_op P α ε +
      (sofBlockU n_u m n).adjoint.comp (F_op.comp (sofBlockV C K_op L)) +
      (sofBlockV C K_op L).adjoint.comp (F_op.adjoint.comp (sofBlockU n_u m n)))) :
    let A_cl := A + B.comp (L_op.comp C)
    OpNonpos (A_cl.adjoint.comp (P.comp T) + T.adjoint.comp (P.comp A_cl) +
      (2 * α) • (T.adjoint.comp (P.comp T))) := by
  intro A_cl
  have hX_pi : IsFourPI
      ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp
        (F_op.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap)) := by
    rw [hF_eq]
    have hcomp : (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap =
        ((rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap).comp
          (ContinuousLinearMap.id ℝ (RL2 n_u 0)) :=
      (ContinuousLinearMap.comp_id _).symm
    rw [hcomp]
    exact isFourPI_matrix_comp F (isFourPI_id n_u 0)
  have hS_nonpos := sof_projection_step_aux
    (sofBlockQ T A B K_op P α ε) (sofBlockU n_u m n) (sofBlockV C K_op L)
    (sofBlockS C K_op L) F_op (augToRL2CLM n_u m n) (rl2ToAugCLM n_u m n)
    ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap)
    ((rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap)
    ((augToRL2CLM n_u m n).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n_u))
        (RL2 m n)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_u)) (RL2 m n))))
    (sofBlockQ_adjoint T A B K_op P hPsa α ε)
    (augToRL2_adjoint n_u m n) (rl2ToAug_adjoint n_u m n)
    (rl2Zero_adjoint n_u) (rl2Zero_symm_adjoint n_u)
    (fun z => (augStateEquivRL2 n_u m n).symm_apply_apply z)
    (fun _ => rfl)
    (isFourPI_sofU_rl2 n_u m n) (isFourPI_sofR_rl2 n_u m n)
    (isFourPI_sofV_rl2 C hC K_op hK L) (isFourPI_sofS_rl2 C hC K_op hK L)
    hX_pi
    (fun x => by
      simp only [ContinuousLinearMap.comp_apply, augToRL2CLM, rl2ToAugCLM,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply, sofBlockU_apply,
        ContinuousLinearMap.inr_apply]
      change (rl2ZeroEquiv n_u) (0 : EuclideanSpace ℝ (Fin n_u)) = 0
      exact map_zero _)
    (fun x => by
      simp only [augToRL2CLM, rl2ToAugCLM,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply, sofBlockV_comp_sofBlockS, map_zero])
    hNonpos
  intro x
  have hSx := hS_nonpos x
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right (sofBlockS C K_op L)] at hSx
  rw [sof_quad_S_identity T A B C K_op P L L_op hL_eq α ε x] at hSx
  have hM_nonneg : 0 ≤ ε * ‖(L_op.comp C - K_op) x‖ ^ 2 := mul_nonneg (le_of_lt hε) (sq_nonneg _)
  linarith

/-- Main Static Output Feedback (SOF) stabilization LPI theorem (Theorem 11,
of Braghini, Tognetti, and Peet, `arXiv:2605.16631v1`): given 4-PI operators
$\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}$ and a stabilizing state-feedback 4-PI
operator $\mathcal{K}$, suppose there exist a self-adjoint coercive 4-PI operator
$\mathcal{P} \succcurlyeq \delta I$, matrices $F \in \mathbb{R}^{n_u \times n_u}$ and
$Z \in \mathbb{R}^{n_u \times n_y}$, and constants $\alpha, \delta, \epsilon > 0$ such that
$\Phi + \Phi^* \preccurlyeq 0$. Then $F$ is invertible (`IsUnit F`), and for $L = F^{-1} Z$ and
$\mathcal{A}_{\mathrm{cl}} = \mathcal{A} + \mathcal{B} L \mathcal{C}$, the closed-loop
Lyapunov dissipation LPI $\mathcal{A}_{\mathrm{cl}}^* \mathcal{P} \mathcal{T}
  + \mathcal{T}^* \mathcal{P} \mathcal{A}_{\mathrm{cl}}
  + 2\alpha \mathcal{T}^* \mathcal{P} \mathcal{T} \preccurlyeq 0$ holds. -/
theorem sof_stabilization_lpi_step {n_u n_y m n : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (_hT : IsFourPI T) (_hA : IsFourPI A)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (_hB : IsFourPI (B.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap))
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (hC : IsFourPI ((rl2ZeroEquiv n_y).toLinearIsometry.toContinuousLinearMap.comp C))
    (K_op : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hK : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp K_op))
    {α δ ε : ℝ} (_hα : 0 < α) (_hδ : 0 < δ) (hε : 0 < ε)
    (P : RL2 m n →L[ℝ] RL2 m n)
    (_hP_pi : IsFourPI P) (hPsa : P.adjoint = P) (_hP_coerc : OpCoercive P δ)
    (F : Matrix (Fin n_u) (Fin n_u) ℝ) (Z : Matrix (Fin n_u) (Fin n_y) ℝ)
    (hPhi : OpNonpos (sofBlockPhi T A B C K_op P F Z α ε +
      (sofBlockPhi T A B C K_op P F Z α ε).adjoint)) :
    IsUnit F ∧
      let L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
      let A_cl := A + B.comp ((Matrix.toEuclideanLin L).toContinuousLinearMap.comp C)
      OpNonpos (A_cl.adjoint.comp (P.comp T) + T.adjoint.comp (P.comp A_cl) +
        (2 * α) • (T.adjoint.comp (P.comp T))) := by
  obtain ⟨F_op, hF_eq⟩ :
      ∃ F_op, F_op = (Matrix.toEuclideanLin F).toContinuousLinearMap := ⟨_, rfl⟩
  have hF_coerc : ∀ x : EuclideanSpace ℝ (Fin n_u), (ε / 2) * ‖x‖ ^ 2 ≤ ⟪x, F_op x⟫_ℝ := by
    intro x; let z : AugState n_u m n := WithLp.toLp 2 (x, (0 : RL2 m n)); have h1 := hPhi z
    simp only [add_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right (sofBlockPhi T A B C K_op P F Z α ε),
      real_inner_comm (sofBlockPhi T A B C K_op P F Z α ε z) z] at h1
    have hPhi_z : sofBlockPhi T A B C K_op P F Z α ε z =
        WithLp.toLp 2 (-F_op x + (ε / 2) • x, 0) := by
      dsimp only [sofBlockPhi, z]; rw [blockCLM_apply]
      simp only [← hF_eq, add_apply, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
        zero_apply, map_zero, add_zero]
    rw [hPhi_z] at h1; dsimp only [z] at h1
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero, inner_add_left,
      inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real] at h1
    rw [real_inner_comm x (F_op x)] at h1; linarith
  have hF_inj : Function.Injective (Matrix.toEuclideanLin F) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have h1 := hF_coerc x; have hFx0 : F_op x = 0 := by rw [hF_eq]; exact hx
    rw [hFx0, inner_zero_right] at h1
    have hsq0 : ‖x‖ ^ 2 ≤ 0 := by nlinarith [half_pos hε, sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  have hF_unit : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv0
    have hx0 : WithLp.toLp 2 v = (0 : EuclideanSpace ℝ (Fin n_u)) := by
      apply hF_inj
      refine WithLp.ofLp_injective _ (funext fun i => ?_)
      rw [map_zero]
      exact congrFun hFv i
    exact congrArg WithLp.ofLp hx0
  refine ⟨hF_unit, ?_⟩; dsimp only
  set L : Matrix (Fin n_u) (Fin n_y) ℝ := F⁻¹ * Z
  obtain ⟨L_op, hL_eq⟩ : ∃ L_op, L_op = (Matrix.toEuclideanLin L).toContinuousLinearMap := ⟨_, rfl⟩
  obtain ⟨Z_op, hZ_eq⟩ : ∃ Z_op, Z_op = (Matrix.toEuclideanLin Z).toContinuousLinearMap := ⟨_, rfl⟩
  have hFL : F * L = Z := by
    dsimp only [L]; rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF_unit), Matrix.one_mul]
  have hFL_op : F_op.comp L_op = Z_op := by
    rw [hF_eq, hL_eq, hZ_eq]; change matCLM F ∘L matCLM L = matCLM Z; rw [← matCLM_mul, hFL]
  have hPhi_def : sofBlockPhi T A B C K_op P F Z α ε = blockCLM
      (-F_op + (ε / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n_u)))
      (B.adjoint.comp (P.comp T) + Z_op.comp C - F_op.comp K_op) 0
      (T.adjoint.comp (P.comp (A + B.comp K_op + α • T))) := by
    dsimp only [sofBlockPhi]
    rw [← hF_eq, ← hZ_eq]
  have hPhi_factor : sofBlockPhi T A B C K_op P F Z α ε +
      (sofBlockPhi T A B C K_op P F Z α ε).adjoint =
      sofBlockQ T A B K_op P α ε +
        (sofBlockU n_u m n).adjoint.comp (F_op.comp (sofBlockV C K_op L)) +
        (sofBlockV C K_op L).adjoint.comp (F_op.adjoint.comp (sofBlockU n_u m n)) := by
    rw [hPhi_def]
    exact sofBlockPhi_add_adjoint T A B C K_op P F_op Z_op L_op α ε
      (sofBlockU n_u m n) (sofBlockV C K_op L) hPsa hFL_op
      (fun _ => rfl) (fun z => by rw [sofBlockV_apply, ← hL_eq]; rfl)
  have hNonpos : OpNonpos (sofBlockQ T A B K_op P α ε +
      (sofBlockU n_u m n).adjoint.comp (F_op.comp (sofBlockV C K_op L)) +
      (sofBlockV C K_op L).adjoint.comp (F_op.adjoint.comp (sofBlockU n_u m n))) := by
    intro w; rw [← hPhi_factor]; exact hPhi w
  rw [← hL_eq]
  exact sof_projection_step T A B C hC K_op hK P hPsa F L F_op L_op hF_eq hL_eq hε hNonpos

end

end Papers.arxiv_2605_16631
