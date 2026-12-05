module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2608_03318.ConvexSeparation
public import Papers.arxiv_2608_03318.Defs

/-!
# Box RLT Relaxation, Experimental Geometric Cases, and Instance Generator Invariants

Formalization of Section 6 and Appendix B of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `boxRLTPolytope`, `projectedRLTSet`, `mem_boxRLTPolytope_outerSelf`,
  `jointRangeSet_subset_projectedRLT_of_unitBox`: first-level box RLT polyhedron on $[0, 1]^n$
  and containment of sparsely lifted unit-box QCQP points in $H_{\mathrm{RLT}}$ (Section 6).
- `nonconvexCaseHull`, `case7_spectrahedralShadow_closure_eq`: the six nonconvex parabolic hull
  cases and Case 7 convex spectrahedral shadow intersection identity (Section 6.2).
- `hyperbolicRot2`, `minkowskiMetric2`, `hyperbolic_rotation_preserves_minkowski`,
  `case7Eig₁`, `case7Eig₂`, `case7_eigenvalue_bounds`: hyperbolic-rotation invariance and
  spectrum bounds for the Appendix B instance generators.

## Source correspondence

- `main.tex`, Section 6 (`sec:experimental`) and Appendix B
  (`sec:app-experiment-generation`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped Matrix

noncomputable section

public section

/-! ### Section 6: First-Level Box RLT Relaxation and Seven Geometric Cases -/

/-- Standard first-level box RLT polyhedron $\mathcal{R}_{\mathrm{RLT}}$ on $[0, 1]^n$
(Section 6). -/
def boxRLTPolytope (n : ℕ) :
    Set (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | (∀ i : Fin n, 0 ≤ p.2.ofLp i ∧ p.2.ofLp i ≤ 1) ∧
       (∀ i j : Fin n, i ≤ j →
         0 ≤ p.1.toMatrix i j ∧ p.1.toMatrix i j ≤ p.2.ofLp i ∧
         p.2.ofLp i + p.2.ofLp j - 1 ≤ p.1.toMatrix i j ∧
         p.1.toMatrix i j ≤ p.2.ofLp j)}

/-- Projected RLT set $H_{\mathrm{RLT}} = \mathcal{A}_{\mathrm{JR}}(\mathcal{R}_{\mathrm{RLT}})
\cap K_{\mathrm{JR}}$ in $\mathbb{R}^2$ (Section 6). -/
def projectedRLTSet {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : ℝ) : Set (ℝ × ℝ) :=
  {y | ∃ p ∈ boxRLTPolytope n, affineJR Θ₁ Θ₂ θ₁ θ₂ p = y ∧ y ∈ coneJR φ₁ φ₂}

/-- Every rank-one outer product $(xx^\top, x)$ with $x \in [0, 1]^n$ lies in
$\mathcal{R}_{\mathrm{RLT}}$. -/
theorem mem_boxRLTPolytope_outerSelf {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, x.ofLp i ∈ Set.Icc (0 : ℝ) 1) :
    (Matrix.SymmFrobenius.outerSelf x, x) ∈ boxRLTPolytope n := by
  refine ⟨fun i ↦ hx i, fun i j _ ↦ ?_⟩
  rcases hx i with ⟨hi0, hi1⟩
  rcases hx j with ⟨hj0, hj1⟩
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  refine ⟨mul_nonneg hi0 hj0, mul_le_of_le_one_right hi0 hj1, ?_, mul_le_of_le_one_left hj0 hi1⟩
  nlinarith

/-- Every sparsely lifted feasible point with $x \in [0, 1]^n$ projects into the projected RLT
relaxation $H_{\mathrm{RLT}}$ (Section 6). -/
theorem jointRangeSet_subset_projectedRLT_of_unitBox {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : ℝ)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hLift : IsSparseLifted E X x)
    (hx : ∀ i : Fin n, x.ofLp i ∈ Set.Icc (0 : ℝ) 1)
    (hCone : affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ coneJR φ₁ φ₂) :
    affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ projectedRLTSet Θ₁ Θ₂ θ₁ θ₂ φ₁ φ₂ := by
  refine ⟨(Matrix.SymmFrobenius.outerSelf x, x), mem_boxRLTPolytope_outerSelf hx, ?_, hCone⟩
  rw [affineJR_outerSelf, affineJR_eq_quadMap_of_isSparseLifted hΘ₁ hΘ₂ θ₁ θ₂ hLift]

/-- Canonical hull forms for the six nonconvex parabolic cases in Section 6.2:
Case 1 ($\mathcal{P}_{\mathrm{full}}$), Case 2 ($\mathcal{K}_{\mathrm{full}}$),
Case 3 ($\mathcal{P}_{\mathrm{trunc}}$), Case 4 ($\mathcal{K}_{\mathrm{trunc}}$),
Case 5 ($\mathcal{P}_{\mathrm{ray}}$), and Case 6 ($\mathcal{K}_{\mathrm{ray}}$). -/
def nonconvexCaseHull (Δ : ℝ) (K_tilde H_cut : Set (ℝ × ℝ)) : Fin 6 → Set (ℝ × ℝ)
  | 0 => parabolicBowl Δ
  | 1 => K_tilde
  | 2 => parabolicBowl Δ ∩ H_cut
  | 3 => K_tilde ∩ H_cut
  | 4 => parabolicBowl Δ ∩ H_cut
  | 5 => K_tilde ∩ H_cut

/-- Case 7 (Convex Spectrahedral Shadow, Section 6.2): when $S_{\mathrm{JR}}$ is convex,
intersecting the Shor spectrahedral shadow of Corollary `cor:sdp-lifted-joint-range` with
$K_{\mathrm{JR}}$ recovers $\mathrm{cl}(H_{\mathrm{JR}})$. -/
theorem case7_spectrahedralShadow_closure_eq {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : ℝ)
    (hConv : Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂))
    {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0) :
    let sdpShadow : Set (ℝ × ℝ) :=
      {y | ∃ (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
        (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
          (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
          (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1).PosSemidef ∧
        affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) = y}
    closure (sdpShadow ∩ coneJR φ₁ φ₂) = closure (jointRange Θ₁ Θ₂ θ₁ θ₂ ∩ coneJR φ₁ φ₂) := by
  intro sdpShadow
  dsimp only [sdpShadow]
  rw [sdpShadow_eq_jointRange_of_convex θ₁ θ₂ hConv hSupp₁ hSupp₂]

/-! ### Appendix B: Experimental Instance Generator Invariants -/

/-- Two-by-two hyperbolic rotation matrix
$H(\eta) = \begin{pmatrix} \cosh \eta & \sinh \eta \\ \sinh \eta & \cosh \eta \end{pmatrix}$
used in Appendix B to generate active pre-reduction linear vectors. -/
def hyperbolicRot2 (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then Real.cosh η else Real.sinh η

/-- Two-dimensional Minkowski metric $\mathrm{diag}(1, -1)$ preserved by `hyperbolicRot2`. -/
def minkowskiMetric2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -1

/-- Algebraic invariants of the hyperbolic rotation $H(\eta)$ in Appendix B:
$H(\eta)^\top \mathrm{diag}(1, -1) H(\eta) = \mathrm{diag}(1, -1)$,
$H(\eta) H(-\eta) = I_2$, and $H(\eta)^\top (H(-\eta) v) = v$. -/
theorem hyperbolic_rotation_preserves_minkowski (η : ℝ) (v : Fin 2 → ℝ) :
    (hyperbolicRot2 η)ᵀ * minkowskiMetric2 * hyperbolicRot2 η = minkowskiMetric2 ∧
      hyperbolicRot2 η * hyperbolicRot2 (-η) = 1 ∧
      (hyperbolicRot2 η)ᵀ *ᵥ (hyperbolicRot2 (-η) *ᵥ v) = v := by
  have hsq : Real.cosh η * Real.cosh η - Real.sinh η * Real.sinh η = 1 := by
    have hc := Real.cosh_sq_sub_sinh_sq η
    nlinarith [sq (Real.cosh η), sq (Real.sinh η)]
  have h1 : (hyperbolicRot2 η)ᵀ * minkowskiMetric2 * hyperbolicRot2 η = minkowskiMetric2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hyperbolicRot2, minkowskiMetric2, Matrix.mul_apply, Fin.sum_univ_two]
    · linarith
    · ring
    · ring
    · linarith
  have h2 : hyperbolicRot2 η * hyperbolicRot2 (-η) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hyperbolicRot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_neg, Real.sinh_neg]
    · linarith
    · ring
    · ring
    · linarith
  have hT : (hyperbolicRot2 η)ᵀ = hyperbolicRot2 η := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h1, h2, ?_⟩
  rw [hT, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]

/-- Eigenvalues $\lambda_j^{(1)} = 1 + \frac{j}{n - 1}$ ($j = 0, \dots, n - 1$) of $\Theta_1$ in the
Case 7 instance generator (Appendix B). -/
def case7Eig₁ (n : ℕ) (j : Fin n) : ℝ :=
  1 + (j.1 : ℝ) / ((n : ℝ) - 1)

/-- Eigenvalues $\lambda_j^{(2)} = 2 - \frac{j}{n - 1}$ ($j = 0, \dots, n - 1$) of $\Theta_2$ in the
Case 7 instance generator (Appendix B). -/
def case7Eig₂ (n : ℕ) (j : Fin n) : ℝ :=
  2 - (j.1 : ℝ) / ((n : ℝ) - 1)

/-- Spectrum bounds $1 \le \lambda_j^{(1)}, \lambda_j^{(2)} \le 2$ and complementarity
$\lambda_j^{(1)} + \lambda_j^{(2)} = 3$ for the Case 7 positive-definite generator when $n \ge 2$
(Appendix B). -/
theorem case7_eigenvalue_bounds {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (1 ≤ case7Eig₁ n j ∧ case7Eig₁ n j ≤ 2) ∧
      (1 ≤ case7Eig₂ n j ∧ case7Eig₂ n j ≤ 2) ∧
      case7Eig₁ n j + case7Eig₂ n j = 3 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  have hj_le : (j.1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hj1 : j.1 + 1 ≤ n := j.2
    have hj1R : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj1
    linarith
  have hdiv_nonneg : 0 ≤ (j.1 : ℝ) / ((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hden.le
  have hdiv_le_one : (j.1 : ℝ) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hden).mpr hj_le
  dsimp [case7Eig₁, case7Eig₂]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring⟩

end

end

end Papers.arxiv_2608_03318
