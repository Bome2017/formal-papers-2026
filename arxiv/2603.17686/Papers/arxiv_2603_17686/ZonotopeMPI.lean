module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Gheorghe, Daniel Ioan, Cristian
   Flutur, Ionela Prodan, Florin Stoican, "On maximal positive invariant set computation for
   rank-deficient linear systems", arXiv:2603.17686 (v1), https://arxiv.org/abs/2603.17686.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17686.PolyhedralMPI

/-!
# Constrained-Zonotope MPI Set Computation and Structural Analysis

This module formalizes Section 4.2 and Section 4.3
(`\label{alg:MPI_poles_in_zero}` and Remarks 1–3) of `arXiv:2603.17686v1`:
- Transformed constrained-zonotope membership in Schur coordinates $y = U^\top x$
  (`\eqref{eq:y_cz}`, `\eqref{eq:y_cz_1}`, `\eqref{eq:y_cz_2}`).
- The reduced constrained-zonotope constraint set
  $\mathcal{Z} = \left\langle U_1^\top c, U_1^\top G, \begin{bmatrix} F \\ U_2^\top G \end{bmatrix},
  \begin{bmatrix} \theta \\ -U_2^\top c \end{bmatrix} \right\rangle$ (`\eqref{eq:z-cz}`) and its
  exact geometric coincidence with $\{z \in \mathbb{R}^{d_1} : U_1 z \in \overline{\mathcal{X}}\}$.
- Proposition 2 (`\label{prop:cz}`, eqs. `\eqref{eq:mpi-schur-cz}`--`\eqref{eq:z-cz}`), expressing
  the full MPI set $\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$ as a single constrained zonotope,
  together with the $(S_{22})^{p+1} = 0$ variant and a counterexample demonstrating why $U^\top$ is
  required before $c^{[1]}$ in the center offset of `\eqref{eq:mpi-schur-cz}`.
- Algorithm 1 geometric equivalence between the polyhedral and
  constrained-zonotope computation branches.
- Remark 1 (early termination when $\bar k < p$), Remark 2 (invariance of $\Phi_x^{[2]}$ along an
  embedded copy of $\mathbb{R}^{d_2}$), and Remark 3 (Jordan block nilpotency filtration of
  $S_{22}^k$).

## Main declarations

- `Papers.arxiv_2603_17686.mem_constrainedZonotope_schur_coords`: Schur coordinate decomposition
  of a constrained zonotope (`\eqref{eq:y_cz}`).
- `Papers.arxiv_2603_17686.reducedCZConstraintSet`: reduced constrained zonotope $\mathcal{Z}$
  (`\eqref{eq:z-cz}`).
- `Papers.arxiv_2603_17686.reducedCZConstraintSet_eq_preimage`:
  $\mathcal{Z} = \{z : U_1 z \in \langle c, G, F, \theta \rangle\}$.
- `Papers.arxiv_2603_17686.prop_cz_mpi`: Proposition 2 (`\label{prop:cz}`,
  eqs. `\eqref{eq:mpi-schur-cz}`--`\eqref{eq:z-cz}`).
- `Papers.arxiv_2603_17686.counterexample_prop_cz_missing_U_transpose_on_center`: counterexample
  for the omitted $U^\top$ factor before $c^{[1]}$ in `\eqref{eq:mpi-schur-cz}`.
- `Papers.arxiv_2603_17686.algorithm1_polyhedral_cz_equivalence`: geometric equivalence of the
  polyhedral and constrained-zonotope branches in Algorithm 1.
- `Papers.arxiv_2603_17686.remark1_early_termination`: Remark 1 (`chapters/4_main_idea.tex:216`).
- `Papers.arxiv_2603_17686.remark2_phiX2_translation_invariant_along_d2`: Remark 2
  (`chapters/4_main_idea.tex:219`).
- `Papers.arxiv_2603_17686.remark3_block_diagonal_nilpotent_filtration`: Remark 3
  (`chapters/4_main_idea.tex:227`).

## Source correspondence

- `chapters/4_main_idea.tex:118-162`: Proposition 2, eqs.
  `\eqref{eq:mpi-schur-cz}`, `\eqref{eq:omega_x_1_cz}`, `\eqref{eq:omega_x_2_cz}`,
  `\eqref{eq:mpi_z_cz}`, `\eqref{eq:z-cz}`, `\eqref{eq:y_cz}`.
- `chapters/4_main_idea.tex:164-233`: Section 4.3 Analysis, Algorithm 1, and Remarks 1–3.

## Formalization Notes

- In Proposition 2 (`\eqref{eq:mpi-schur-cz}`, `chapters/4_main_idea.tex:124`), the third block of
  the equality right-hand side vector is written as
  $c^{[2]} - \begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} c^{[1]}$, omitting
  $U^\top$ before $c^{[1]}$ (whereas line 123 includes $U^\top$ before $G^{[1]}$ and line 135
  includes $U^\top$ before $x$). The sharp center offset is
  $c^{[2]} - \begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} U^\top c^{[1]}$; see
  `counterexample_prop_cz_missing_U_transpose_on_center`.
-/

public section

namespace Papers.arxiv_2603_17686

open Matrix Set

/-! ### Section 4.2: Constrained-zonotope Schur reduction and Proposition 2 -/

section ConstrainedZonotopeSchurMPI

variable {n d₁ d₂ D D₁ D₂ pC p₁ p₂ : Type*}

/-- Schur coordinate characterization of membership in a constrained zonotope
$\overline{\mathcal{X}} = \langle c, G, F, \theta \rangle$ (`\eqref{eq:y_cz}`,
`\eqref{eq:y_cz_1}`, `\eqref{eq:y_cz_2}`): when $U = \begin{bmatrix} U_1 & U_2 \end{bmatrix}$ is
orthogonal ($U U^\top = I$), $x \in \langle c, G, F, \theta \rangle$ if and only if there exists
$\|\lambda\|_\infty \le 1$ with $F \lambda = \theta$,
$U_1^\top x = U_1^\top c + U_1^\top G \lambda$, and
$U_2^\top x = U_2^\top c + U_2^\top G \lambda$. -/
theorem mem_constrainedZonotope_schur_coords [Fintype n] [DecidableEq n] [Fintype d₁]
    [Fintype d₂] [Fintype D]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (hUUt : U * Uᵀ = 1)
    (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ) (x : n → ℝ) :
    x ∈ constrainedZonotope c G F θ ↔
      ∃ lam : D → ℝ, inUnitBox lam ∧ F *ᵥ lam = θ ∧
        (firstCols U)ᵀ *ᵥ x = (firstCols U)ᵀ *ᵥ c + ((firstCols U)ᵀ * G) *ᵥ lam ∧
        (secondCols U)ᵀ *ᵥ x = (secondCols U)ᵀ *ᵥ c + ((secondCols U)ᵀ * G) *ᵥ lam := by
  simp only [mem_constrainedZonotope_iff]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro rfl
    simp [mulVec_add, mulVec_mulVec]
  · rintro ⟨h₁, h₂⟩
    have hUt : Uᵀ *ᵥ x = Uᵀ *ᵥ (c + G *ᵥ lam) := by
      ext (j | j)
      · have h₁j := congr_fun h₁ j
        simp only [Pi.add_apply, ← mulVec_mulVec, ← transpose_mulVec_comp_inl] at h₁j
        simp only [mulVec_add, Pi.add_apply]
        exact h₁j
      · have h₂j := congr_fun h₂ j
        simp only [Pi.add_apply, ← mulVec_mulVec, ← transpose_mulVec_comp_inr] at h₂j
        simp only [mulVec_add, Pi.add_apply]
        exact h₂j
    have h := congr_arg (U *ᵥ ·) hUt
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hUUt] using h

/-- Reduced constrained-zonotope constraint set (`\eqref{eq:z-cz}`,
`chapters/4_main_idea.tex:144-145`):
$$\mathcal{Z} = \left\langle U_1^\top c, U_1^\top G,
\begin{bmatrix} F \\ U_2^\top G \end{bmatrix},
\begin{bmatrix} \theta \\ -U_2^\top c \end{bmatrix} \right\rangle.$$ -/
def reducedCZConstraintSet [Fintype n] [Fintype D] (U : Matrix n (d₁ ⊕ d₂) ℝ)
    (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ) : Set (d₁ → ℝ) :=
  constrainedZonotope ((firstCols U)ᵀ *ᵥ c) ((firstCols U)ᵀ * G)
    (stackRows F ((secondCols U)ᵀ * G)) (stackVec θ (-((secondCols U)ᵀ *ᵥ c)))

lemma reducedCZConstraintSet_def [Fintype n] [Fintype D] (U : Matrix n (d₁ ⊕ d₂) ℝ)
    (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ) :
    reducedCZConstraintSet U c G F θ =
      constrainedZonotope ((firstCols U)ᵀ *ᵥ c) ((firstCols U)ᵀ * G)
        (stackRows F ((secondCols U)ᵀ * G)) (stackVec θ (-((secondCols U)ᵀ *ᵥ c))) := by rfl

/-- Exact geometric identity for the reduced constrained-zonotope constraint set `\eqref{eq:z-cz}`:
when $U = \begin{bmatrix} U_1 & U_2 \end{bmatrix}$ is orthogonal ($U^\top U = I$ and
$U U^\top = I$), $\mathcal{Z} = \{z \in \mathbb{R}^{d_1} : U_1 z \in \langle c, G, F, \theta
\rangle\}$. -/
theorem reducedCZConstraintSet_eq_preimage [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype D]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ) :
    reducedCZConstraintSet U c G F θ =
      {z | firstCols U *ᵥ z ∈ constrainedZonotope c G F θ} := by
  have h11 := firstCols_transpose_mul_firstCols U hUtU
  have h21 := secondCols_transpose_mul_firstCols U hUtU
  ext z
  simp only [reducedCZConstraintSet, mem_ofPred_eq, mem_constrainedZonotope_schur_coords U hUUt,
    mem_constrainedZonotope_iff]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [mulVec_mulVec, h11, one_mulVec, mulVec_mulVec, h21, zero_mulVec,
    stackRows_mulVec, stackVec_def]
  constructor
  · rintro ⟨hF, hz⟩
    have hF₁ : F *ᵥ lam = θ := by
      ext i
      exact congr_fun hF (Sum.inl i)
    have hF₂ : ((secondCols U)ᵀ * G) *ᵥ lam = -((secondCols U)ᵀ *ᵥ c) := by
      ext j
      exact congr_fun hF (Sum.inr j)
    refine ⟨hF₁, hz, ?_⟩
    rw [hF₂, add_neg_cancel]
  · rintro ⟨hF₁, hz, h₂⟩
    refine ⟨?_, hz⟩
    ext (i | j)
    · exact congr_fun hF₁ i
    · have hj := congr_fun h₂ j
      simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hj ⊢
      linarith

/-- **Proposition 2** (`\label{prop:cz}`, eqs. `\eqref{eq:mpi-schur-cz}`--`\eqref{eq:z-cz}`,
`chapters/4_main_idea.tex:118-162`):
Let $A_\circ = U \begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix} U^\top$ with
$U^\top U = U U^\top = I$, $S_{11}$ invertible ($S_{11} S_{11}^{-1} = I$), and $S_{22}$ nilpotent
of degree $p \ge 1$ ($(S_{22})^p = 0$). Let $\overline{\mathcal{X}} = \langle c, G, F, \theta
\rangle$, $\Phi_x^{[1]} = \bigcap_{k=0}^{p-1} \{x : A_\circ^k x \in \overline{\mathcal{X}}\} =
\langle c^{[1]}, G^{[1]}, F^{[1]}, \theta^{[1]} \rangle$ (`\eqref{eq:omega_x_1_cz}`), and
$\Phi_z = \bigcap_{k=0}^{\bar k} \{z : S_{11}^k z \in \mathcal{Z}\} =
\langle c^{[2]}, G^{[2]}, F^{[2]}, \theta^{[2]} \rangle$ (`\eqref{eq:mpi_z_cz}`) where
$\mathcal{Z}$ is given by `\eqref{eq:z-cz}`. Then:
1. $\Phi_x^{[2]} = \bigcap_{k=p}^{\bar k + p} \{x : A_\circ^k x \in \overline{\mathcal{X}}\} =
   \left\{x : \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top x \in \Phi_z\right\}$
   (`\eqref{eq:omega_x_2_cz}`), and
2. the $(\bar k + p)$-step MPI set $\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$ is the constrained
   zonotope (`\eqref{eq:mpi-schur-cz}`):
   $$\Phi_x = \left\langle c^{[1]}, \begin{bmatrix} G^{[1]} & 0 \end{bmatrix},
   \begin{bmatrix} F^{[1]} & 0 \\ 0 & F^{[2]} \\
   \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top G^{[1]} & -G^{[2]} \end{bmatrix},
   \begin{bmatrix} \theta^{[1]} \\ \theta^{[2]} \\
   c^{[2]} - \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top c^{[1]}
   \end{bmatrix} \right\rangle.$$ -/
theorem prop_cz_mpi [Fintype n] [DecidableEq n] [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] [Fintype D] [Fintype D₁] [Fintype D₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ)
    (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
    (c₂ : d₁ → ℝ) (G₂ : Matrix d₁ D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ)
    {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0)
    (hPhiX1 : phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) p =
      constrainedZonotope c₁ G₁ F₁ θ₁)
    (hPhiZ : mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F θ) kbar =
      constrainedZonotope c₂ G₂ F₂ θ₂) :
    phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) p kbar =
        {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈ constrainedZonotope c₂ G₂ F₂ θ₂} ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ)
          (kbar + p) =
        constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
          (czInterF F₁ F₂ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p * G₁) G₂)
          (czInterTheta θ₁ θ₂ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ c₁) c₂) := by
  have hPhiX2 :
      phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) p kbar =
        {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈ constrainedZonotope c₂ G₂ F₂ θ₂} := by
    rw [phiX2_eq_preimage_reduced_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ (constrainedZonotope c G F θ) hp kbar
      hUtU hUUt hR hnil, ← reducedCZConstraintSet_eq_preimage U hUtU hUUt c G F θ, hPhiZ]
  refine ⟨hPhiX2, ?_⟩
  rw [mpiFiniteSet_eq_phiX1_inter_phiX2, hPhiX1, hPhiX2,
    constrainedZonotope_inter_preimage (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p)]

/-- Variant of **Proposition 2** under the literal nilpotency hypothesis $(S_{22})^{p+1} = 0$ of
`\eqref{eq:nilpotent}` (valid for all $p \in \mathbb{N}$, including $p = 0$), splitting at step
$p + 1$ with lifting matrix $\begin{bmatrix} S_{11}^{p+1} & S_{11}^p T \end{bmatrix} U^\top$. -/
theorem prop_cz_mpi_of_pow_succ_eq_zero [Fintype n] [DecidableEq n] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype D] [Fintype D₁] [Fintype D₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ)
    (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
    (c₂ : d₁ → ℝ) (G₂ : Matrix d₁ D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ)
    (p kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1)
    (hnil : S₂₂ ^ (p + 1) = 0)
    (hPhiX1 : phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ)
        (p + 1) =
      constrainedZonotope c₁ G₁ F₁ θ₁)
    (hPhiZ : mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F θ) kbar =
      constrainedZonotope c₂ G₂ F₂ θ₂) :
    let L := stackCols (S₁₁ ^ (p + 1)) ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) * Uᵀ
    mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ)
        (kbar + (p + 1)) =
      constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
        (czInterF F₁ F₂ (L * G₁) G₂) (czInterTheta θ₁ θ₂ (L *ᵥ c₁) c₂) := by
  dsimp only
  have hT_eq : schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ (p + 1) =
      schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p := by
    rw [schurTransitionMatrix_def, schurTransitionMatrix_def, Finset.sum_range_succ, hnil,
      Matrix.mul_zero, add_zero]
  have hLift_eq : schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U (p + 1) =
      stackCols (S₁₁ ^ (p + 1)) ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) * Uᵀ := by
    simp [schurLiftingMap_def, schurLiftingBlock_def, hT_eq]
  have hMain := (prop_cz_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ c G F θ c₁ G₁ F₁ θ₁ c₂ G₂ F₂ θ₂
    (Nat.le_add_left 1 p) kbar hUtU hUUt hR hnil hPhiX1 hPhiZ).2
  rwa [hLift_eq] at hMain

/-- Explicit recursive constrained-zonotope presentation of `phiX1 A₀ (constrainedZonotope c G F θ)
p` constructed via `mpiStep_constrainedZonotope_of_singular` without assuming invertibility of
$A_\circ$. -/
theorem phiX1_constrainedZonotope_exists.{u} {n D pC : Type u} [Fintype n] [DecidableEq n]
    [Fintype D] (A₀ : Matrix n n ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ)
    (θ : pC → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (D₁ p₁ : Type u) (_ : Fintype D₁) (c₁ : n → ℝ)
        (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ),
      phiX1 A₀ (constrainedZonotope c G F θ) p = constrainedZonotope c₁ G₁ F₁ θ₁ := by
  classical
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨D, pC, inferInstance, c, G, F, θ, ?_⟩
    ext x
    simp only [mem_phiX1_iff, Nat.lt_one_iff]
    exact ⟨fun h ↦ by simpa using h 0 rfl, fun hx k hk ↦ by subst hk; simpa using hx⟩
  | succ p _ ih =>
    rcases ih with ⟨D₁, p₁, instD₁, c₁, G₁, F₁, θ₁, hih⟩
    have hsplit :
        phiX1 A₀ (constrainedZonotope c G F θ) (p + 1) =
          {x | A₀ *ᵥ x ∈ phiX1 A₀ (constrainedZonotope c G F θ) p} ∩
            constrainedZonotope c G F θ := by
      ext x
      simp only [mem_phiX1_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun k hk ↦ ?_, by simpa using h 0 (Nat.zero_lt_succ p)⟩
        have hk' : k + 1 < p + 1 := Nat.succ_lt_succ hk
        simpa [pow_succ, mulVec_mulVec] using h (k + 1) hk'
      · rintro ⟨hstep, hx0⟩ k hk
        cases k with
        | zero => simpa using hx0
        | succ k =>
          simpa [pow_succ, mulVec_mulVec] using hstep k (Nat.lt_of_succ_lt_succ hk)
    rw [hsplit, hih, mpiStep_constrainedZonotope_of_singular]
    exact ⟨_, _, inferInstance, _, _, _, _, rfl⟩

/-- Explicit recursive constrained-zonotope presentation of
`mpiFiniteSet A₀ (constrainedZonotope c G F θ) kbar`. -/
theorem mpiFiniteSet_constrainedZonotope_exists.{u} {n D pC : Type u} [Fintype n] [DecidableEq n]
    [Fintype D] (A₀ : Matrix n n ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ)
    (θ : pC → ℝ) (kbar : ℕ) :
    ∃ (D₂ p₂ : Type u) (_ : Fintype D₂) (c₂ : n → ℝ)
        (G₂ : Matrix n D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ),
      mpiFiniteSet A₀ (constrainedZonotope c G F θ) kbar =
        constrainedZonotope c₂ G₂ F₂ θ₂ := by
  have heq : mpiFiniteSet A₀ (constrainedZonotope c G F θ) kbar =
      phiX1 A₀ (constrainedZonotope c G F θ) (kbar + 1) := by
    ext x
    simp only [mem_mpiFiniteSet_iff, mem_phiX1_iff, Nat.lt_succ_iff]
  rw [heq]
  exact phiX1_constrainedZonotope_exists A₀ c G F θ (Nat.le_add_left 1 kbar)

/-- Constructive variant of **Proposition 2** requiring no external
representation hypotheses `hPhiX1` or `hPhiZ`: explicit constrained-zonotope tuples
$\langle c^{[1]}, G^{[1]}, F^{[1]}, \theta^{[1]} \rangle$ for $\Phi_x^{[1]}$ and
$\langle c^{[2]}, G^{[2]}, F^{[2]}, \theta^{[2]} \rangle$ for $\Phi_z$ always exist and combine
into the exact `\eqref{eq:mpi-schur-cz}` representation of $\Phi_x$. -/
theorem prop_cz_mpi_exists.{u} {n d₁ d₂ D pC : Type u} [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype D]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ)
    {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0) :
    ∃ (D₁ p₁ D₂ p₂ : Type u) (_ : Fintype D₁) (_ : Fintype D₂)
        (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
        (c₂ : d₁ → ℝ) (G₂ : Matrix d₁ D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ),
      phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) p =
        constrainedZonotope c₁ G₁ F₁ θ₁ ∧
      mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F θ) kbar =
        constrainedZonotope c₂ G₂ F₂ θ₂ ∧
      phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) p kbar =
        {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈ constrainedZonotope c₂ G₂ F₂ θ₂} ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ)
          (kbar + p) =
        constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
          (czInterF F₁ F₂ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p * G₁) G₂)
          (czInterTheta θ₁ θ₂ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ c₁) c₂) := by
  classical
  obtain ⟨D₁, p₁, instD₁, c₁, G₁, F₁, θ₁, hPhiX1⟩ :=
    phiX1_constrainedZonotope_exists (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) c G F θ hp
  obtain ⟨D₂, p₂, instD₂, c₂, G₂, F₂, θ₂, hPhiZ⟩ :=
    mpiFiniteSet_constrainedZonotope_exists S₁₁ ((firstCols U)ᵀ *ᵥ c) ((firstCols U)ᵀ * G)
      (stackRows F ((secondCols U)ᵀ * G)) (stackVec θ (-((secondCols U)ᵀ *ᵥ c))) kbar
  rw [← reducedCZConstraintSet_def] at hPhiZ
  have hMain := prop_cz_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ c G F θ c₁ G₁ F₁ θ₁ c₂ G₂ F₂ θ₂ hp kbar
    hUtU hUUt hR hnil hPhiX1 hPhiZ
  exact ⟨D₁, p₁, D₂, p₂, instD₁, instD₂, c₁, G₁, F₁, θ₁, c₂, G₂, F₂, θ₂,
    hPhiX1, hPhiZ, hMain.1, hMain.2⟩

/-- Constructive variant of **Proposition 2** under the literal nilpotency hypothesis
$(S_{22})^{p+1} = 0$ of `\eqref{eq:nilpotent}` without external representation premises. -/
theorem prop_cz_mpi_of_pow_succ_eq_zero_exists.{u} {n d₁ d₂ D pC : Type u} [Fintype n]
    [DecidableEq n] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype D]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (c : n → ℝ) (G : Matrix n D ℝ) (F : Matrix pC D ℝ) (θ : pC → ℝ)
    (p kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1)
    (hnil : S₂₂ ^ (p + 1) = 0) :
    ∃ (D₁ p₁ D₂ p₂ : Type u) (_ : Fintype D₁) (_ : Fintype D₂)
        (c₁ : n → ℝ) (G₁ : Matrix n D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ)
        (c₂ : d₁ → ℝ) (G₂ : Matrix d₁ D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ),
      let L := stackCols (S₁₁ ^ (p + 1)) ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) *
        Uᵀ
      phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ) (p + 1) =
        constrainedZonotope c₁ G₁ F₁ θ₁ ∧
      mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F θ) kbar =
        constrainedZonotope c₂ G₂ F₂ θ₂ ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (constrainedZonotope c G F θ)
          (kbar + (p + 1)) =
        constrainedZonotope c₁ (stackCols G₁ (0 : Matrix n D₂ ℝ))
          (czInterF F₁ F₂ (L * G₁) G₂) (czInterTheta θ₁ θ₂ (L *ᵥ c₁) c₂) := by
  classical
  obtain ⟨D₁, p₁, instD₁, c₁, G₁, F₁, θ₁, hPhiX1⟩ :=
    phiX1_constrainedZonotope_exists (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) c G F θ
      (Nat.le_add_left 1 p)
  obtain ⟨D₂, p₂, instD₂, c₂, G₂, F₂, θ₂, hPhiZ⟩ :=
    mpiFiniteSet_constrainedZonotope_exists S₁₁ ((firstCols U)ᵀ *ᵥ c) ((firstCols U)ᵀ * G)
      (stackRows F ((secondCols U)ᵀ * G)) (stackVec θ (-((secondCols U)ᵀ *ᵥ c))) kbar
  rw [← reducedCZConstraintSet_def] at hPhiZ
  have hMain := prop_cz_mpi_of_pow_succ_eq_zero U S₁₁ S₁₁_inv S₁₂ S₂₂ c G F θ c₁ G₁ F₁ θ₁ c₂ G₂
    F₂ θ₂ p kbar hUtU hUUt hR hnil hPhiX1 hPhiZ
  exact ⟨D₁, p₁, D₂, p₂, instD₁, instD₂, c₁, G₁, F₁, θ₁, c₂, G₂, F₂, θ₂,
    hPhiX1, hPhiZ, hMain⟩

/-- Counterexample showing that omitting $U^\top$ before $c^{[1]}$ in the center offset
$c^{[2]} - \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} c^{[1]}$ of Proposition 2,
eq. `\eqref{eq:mpi-schur-cz}` (`chapters/4_main_idea.tex:124`), disagrees with the true MPI set
$\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$ when $d_1 = 2, d_2 = 1, n = 3, p = 1$ ($p + 1 < n$),
$U = \begin{bmatrix} R & 0 \\ 0 & 1 \end{bmatrix}$ with
$R = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, and $c^{[1]} = ((0, 1), 0) \ne 0$. -/
theorem counterexample_prop_cz_missing_U_transpose_on_center :
    let S₁₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let S₁₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    let S₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks errataRotU 0 0 1
    let L := schurLiftingBlock S₁₁ S₁₁ S₁₂ S₂₂ 1
    let c₁ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
    let G₁ : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 1) ℝ := 0
    let F₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let θ₁ : Fin 1 → ℝ := 0
    let c₂ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let G₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    let F₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let θ₂ : Fin 1 → ℝ := 0
    c₁ ∈ constrainedZonotope c₁ G₁ F₁ θ₁ ∩
        {x | (L * Uᵀ) *ᵥ x ∈ constrainedZonotope c₂ G₂ F₂ θ₂} ∧
      c₁ ∈ constrainedZonotope c₁ (stackCols G₁ (0 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 1) ℝ))
        (czInterF F₁ F₂ ((L * Uᵀ) * G₁) G₂) (czInterTheta θ₁ θ₂ ((L * Uᵀ) *ᵥ c₁) c₂) ∧
      c₁ ∉ constrainedZonotope c₁ (stackCols G₁ (0 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 1) ℝ))
        (czInterF F₁ F₂ ((L * Uᵀ) * G₁) G₂) (czInterTheta θ₁ θ₂ (L *ᵥ c₁) c₂) := by
  dsimp only
  have hmem :
      (Sum.elim (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
        (fun _ : Fin 1 ↦ (0 : ℝ))) ∈
        constrainedZonotope
            (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0))
            (0 : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ∩
          {x | (schurLiftingBlock (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 0 0 1 *
              (Matrix.fromBlocks errataRotU (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) 0
                (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) *ᵥ x ∈
            constrainedZonotope (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
              (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_constrainedZonotope_iff]
      exact ⟨0, (inUnitBox_iff _).2 fun _ ↦ by simp, by simp, by simp⟩
    · rw [mem_ofPred_eq, mem_constrainedZonotope_iff]
      refine ⟨0, (inUnitBox_iff _).2 fun _ ↦ by simp, by simp, ?_⟩
      ext (i | i) <;> fin_cases i <;>
        simp [schurLiftingBlock_def, errataRotU_def, Matrix.fromBlocks_transpose,
          Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨hmem, ?_, ?_⟩
  · rwa [← constrainedZonotope_inter_preimage]
  · rw [mem_constrainedZonotope_iff]
    rintro ⟨lam, _, hF, _⟩
    have hEq := congr_fun hF (Sum.inr (Sum.inl 0))
    revert hEq
    simp [czInterF_def, schurLiftingBlock_def, schurTransitionMatrix_def,
      mulVec, dotProduct, Fintype.sum_sum_type]

end ConstrainedZonotopeSchurMPI

/-! ### Section 4.3: Algorithm 1 equivalence and Remarks 1–3 -/

section AnalysisAndRemarks

variable {n q d₁ d₂ D : Type*}

/-- **Algorithm 1 Equivalence** (`\label{alg:MPI_poles_in_zero}`,
`chapters/4_main_idea.tex:166-211`):
When the polyhedral description $\overline{\mathcal{X}}_{\mathrm{poly}} = \{x : F_{\mathrm{poly}} x
\le \theta_{\mathrm{poly}}\}$ and the constrained-zonotope description
$\overline{\mathcal{X}}_{\mathrm{cz}} = \langle c, G, F_{\mathrm{cz}}, \theta_{\mathrm{cz}} \rangle$
define the same closed-loop constraint set ($\overline{\mathcal{X}}_{\mathrm{poly}} =
\overline{\mathcal{X}}_{\mathrm{cz}}$) and $U$ is orthogonal ($U^\top U = U U^\top = I$), the
polyhedral and constrained-zonotope branches of Algorithm 1 produce identical geometric sets at
every step:
$\mathcal{Z}_{\mathrm{poly}} = \mathcal{Z}_{\mathrm{cz}}$,
$\Phi_{z, \mathrm{poly}} = \Phi_{z, \mathrm{cz}}$,
$\Phi_{x, \mathrm{poly}}^{[1]} = \Phi_{x, \mathrm{cz}}^{[1]}$,
$\Phi_{x, \mathrm{poly}}^{[2]} = \Phi_{x, \mathrm{cz}}^{[2]}$, and
$\Phi_{x, \mathrm{poly}} = \Phi_{x, \mathrm{cz}}$. -/
theorem algorithm1_polyhedral_cz_equivalence [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype D] {pC : Type*}
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (F_poly : Matrix q n ℝ) (θ_poly : q → ℝ)
    (c : n → ℝ) (G : Matrix n D ℝ) (F_cz : Matrix pC D ℝ) (θ_cz : pC → ℝ)
    (p kbar : ℕ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hXbar : F_poly.halfspacePolyhedron θ_poly = constrainedZonotope c G F_cz θ_cz) :
    let A₀ := U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ
    reducedPolyhedralConstraintSet F_poly U θ_poly = reducedCZConstraintSet U c G F_cz θ_cz ∧
      mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F_poly U θ_poly) kbar =
        mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F_cz θ_cz) kbar ∧
      phiX1 A₀ (F_poly.halfspacePolyhedron θ_poly) p =
        phiX1 A₀ (constrainedZonotope c G F_cz θ_cz) p ∧
      phiX2 A₀ (F_poly.halfspacePolyhedron θ_poly) p kbar =
        phiX2 A₀ (constrainedZonotope c G F_cz θ_cz) p kbar ∧
      mpiFiniteSet A₀ (F_poly.halfspacePolyhedron θ_poly) (kbar + p) =
        mpiFiniteSet A₀ (constrainedZonotope c G F_cz θ_cz) (kbar + p) := by
  dsimp only
  have hZ : reducedPolyhedralConstraintSet F_poly U θ_poly =
      reducedCZConstraintSet U c G F_cz θ_cz := by
    rw [reducedPolyhedralConstraintSet_eq_preimage,
      reducedCZConstraintSet_eq_preimage U hUtU hUUt c G F_cz θ_cz, hXbar]
  exact ⟨hZ, by rw [hZ], by rw [hXbar], by rw [hXbar], by rw [hXbar]⟩

/-- **Remark 1** (`chapters/4_main_idea.tex:216-218`):
If the standard set recurrence `\eqref{eq:mpi_rec_standard}` terminates at an index $\bar k < p$
($\Omega_{\bar k} = \Omega_{\bar k + 1}$), then $\Omega_{\bar k} = \Phi_x^{[1]} = \Omega_\infty$, so
the MPI set is already determined by the first $\bar k + 1$ steps without computing $\Phi_z$ or
steps $\bar k + 1, \dots, p - 1$. -/
theorem remark1_early_termination [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) {kbar p : ℕ} (hkp : kbar < p)
    (hfix : mpiSeq A₀ Xbar kbar = mpiSeq A₀ Xbar (kbar + 1)) :
    mpiSeq A₀ Xbar kbar = phiX1 A₀ Xbar p ∧
      mpiSeq A₀ Xbar kbar = maximalPositivelyInvariantSet A₀ Xbar := by
  have hinf := mpiSeq_eq_maximalPositivelyInvariantSet_of_fixed A₀ Xbar kbar hfix
  refine ⟨?_, hinf⟩
  apply Subset.antisymm
  · intro x hx
    rw [hinf, mem_maximalPositivelyInvariantSet_iff] at hx
    rw [mem_phiX1_iff]
    intro k _
    exact hx k
  · intro x hx
    rw [mpiSeq_eq_mpiFiniteSet, mem_mpiFiniteSet_iff]
    rw [mem_phiX1_iff] at hx
    intro k hk
    exact hx k (Nat.lt_of_le_of_lt hk hkp)

/-- Embedding $\mathbb{R}^{d_2} \hookrightarrow \mathbb{R}^n$ into the null space of the lifting
map $\begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top$
(`chapters/4_main_idea.tex:219-221`, Remark 2):
$y_2 \mapsto U \begin{bmatrix} -S_{11}^{-1} T y_2 \\ y_2 \end{bmatrix}$. -/
def schurNullEmbedding [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (p : ℕ) (y₂ : d₂ → ℝ) : n → ℝ :=
  U *ᵥ Sum.elim (-((S₁₁_inv * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) *ᵥ y₂)) y₂

/-- **Remark 2** (`chapters/4_main_idea.tex:219-221`):
When $\Phi_z \subseteq \mathbb{R}^{d_1}$ is lifted to $\mathbb{R}^n$ as
$\Phi_x^{[2]} = \{x : \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top x \in
\Phi_z\}$, it is invariant under arbitrary translations along the $d_2$-dimensional subspace
embedded by `schurNullEmbedding` (whose projection $U_2^\top$ recovers $y_2 \in
\mathbb{R}^{d_2}$). -/
theorem remark2_phiX2_translation_invariant_along_d2 [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (Xbar : Set (n → ℝ)) {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0) :
    (∀ y₂ : d₂ → ℝ,
      (secondCols U)ᵀ *ᵥ schurNullEmbedding S₁₁_inv S₁₂ S₂₂ U p y₂ = y₂) ∧
    (∀ x ∈ phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) Xbar p kbar, ∀ y₂ : d₂ → ℝ,
      x + schurNullEmbedding S₁₁_inv S₁₂ S₂₂ U p y₂ ∈
        phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) Xbar p kbar) := by
  refine ⟨fun y₂ ↦ ?_, fun x hx y₂ ↦ ?_⟩
  · rw [schurNullEmbedding, ← transpose_mulVec_comp_inr, mulVec_mulVec, hUtU, one_mulVec]
    rfl
  · rw [phiX2_eq_preimage_reduced_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ Xbar hp kbar hUtU hUUt hR hnil] at hx ⊢
    simp only [mem_ofPred_eq] at hx ⊢
    have hker : schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ
        schurNullEmbedding S₁₁_inv S₁₂ S₂₂ U p y₂ = 0 := by
      rw [schurLiftingMap_def, schurNullEmbedding,
        ← mulVec_mulVec (U *ᵥ _) (schurLiftingBlock _ _ _ _ _) Uᵀ,
        mulVec_mulVec _ Uᵀ U, hUtU, one_mulVec, schurLiftingBlock_mulVec, mulVec_neg]
      have hpow : S₁₁ ^ p * S₁₁_inv = S₁₁ ^ (p - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
        rw [pow_succ, Matrix.mul_assoc, hR, Matrix.mul_one, Nat.add_sub_cancel]
      rw [mulVec_mulVec y₂ (S₁₁ ^ p) (S₁₁_inv * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p),
        ← Matrix.mul_assoc, hpow, neg_add_cancel]
    rw [mulVec_add, hker, add_zero]
    exact hx

/-- **Remark 3** (`chapters/4_main_idea.tex:227-233`):
For a family of Jordan/Schur blocks $\{J_\ell\}_{\ell \in \iota}$ of $S_{22}$ with nilpotency
indices $\{p_\ell\}_{\ell \in \iota}$ ($J_\ell^{p_\ell} = 0$), the block-diagonal power
$(\mathrm{blockDiagonal'}\ J)^k$ vanishes on every block $\ell$ with $p_\ell \le k$, and vanishes
identically once $k \ge p$ where $p \ge p_\ell$ for all $\ell$. -/
theorem remark3_block_diagonal_nilpotent_filtration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dim : ι → Type*} [∀ l, Fintype (dim l)] [∀ l, DecidableEq (dim l)]
    (J : ∀ l, Matrix (dim l) (dim l) ℝ) (p_idx : ι → ℕ)
    (hnil_block : ∀ l, J l ^ p_idx l = 0) :
    (∀ k l, p_idx l ≤ k → ∀ i j : dim l,
      ((Matrix.blockDiagonal' J ^ k) ⟨l, i⟩ ⟨l, j⟩) = 0) ∧
    (∀ p, (∀ l, p_idx l ≤ p) → ∀ k ≥ p, Matrix.blockDiagonal' J ^ k = 0) := by
  have hblock_zero : ∀ k l, p_idx l ≤ k → J l ^ k = 0 := fun k l hle ↦ by
    rw [← Nat.add_sub_of_le hle, pow_add, hnil_block l, Matrix.zero_mul]
  refine ⟨fun k l hle i j ↦ ?_, fun p hp k hk ↦ ?_⟩
  · rw [← Matrix.blockDiagonal'_pow]
    simp [Matrix.blockDiagonal'_apply, hblock_zero k l hle]
  · rw [← Matrix.blockDiagonal'_pow]
    ext ⟨l, i⟩ ⟨l', j⟩
    by_cases hll : l = l'
    · subst hll
      simp [Matrix.blockDiagonal'_apply, hblock_zero k l ((hp l).trans hk)]
    · simp [Matrix.blockDiagonal'_apply, hll]

end AnalysisAndRemarks

end Papers.arxiv_2603_17686
