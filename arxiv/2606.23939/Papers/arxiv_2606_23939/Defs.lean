module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zangrando, Sara Venturini,
   Francesco Rinaldi, Francesco Tudisco, "Constrained Variable Projection for Structured
   Problems", arXiv:2606.23939, https://arxiv.org/abs/2606.23939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.Normed.BestApproximation
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Constrained Variable Projection (`arXiv:2606.23939`)

This module defines the mathematical objects of Zangrando, Venturini, Rinaldi, and Tudisco,
*Constrained Variable Projection for Structured Problems* (`arXiv:2606.23939`), Sections 3–5:

- Tikhonov-regularized and augmented separable nonlinear least-squares formulations
  (equations (2)–(8));
- Full-column-rank normal matrices, closed-form lower-level solutions, and orthogonal range
  projectors;
- Structured $Q$-weighted metric projections and the lower-level solution map $\Pi(M, y)$
  of Section 3.4 and Proposition 3.1;
- The Block Linear Minimization Oracle (Algorithm 2), Constrained Regularized Variable
  Projection (Algorithm 1), Frank–Wolfe stationarity gap $g_t$, canonical stepsize
  $\bar\alpha_t$, and Armijo backtracking line search (Sections 4–5).
-/

namespace Papers.arxiv_2606_23939

open scoped InnerProductSpace Matrix MatrixOrder

public section

/-! ### Section 3.2: Augmented least-squares and bilevel VarPro definitions -/

/-- Row-stacked augmented matrix $M_\lambda = [M^\top,\; \sqrt{\lambda}\,\Omega^\top]^\top$
for $M \in \mathbb{R}^{d \times N}$, $\Omega \in \mathbb{R}^{N \times N}$, and $\lambda \ge 0$
(`arxiv_preprint.tex`, Section 3.2, equation (3)). -/
noncomputable def augMatrix {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : Matrix (Fin d ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | Sum.inl r => M r j
    | Sum.inr r => Real.sqrt lam * Ω r j

@[simp]
lemma augMatrix_inl {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (r : Fin d) (j : Fin N) :
    augMatrix M Ω lam (Sum.inl r) j = M r j := by
  rfl

@[simp]
lemma augMatrix_inr {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) (r : Fin N) (j : Fin N) :
    augMatrix M Ω lam (Sum.inr r) j = Real.sqrt lam * Ω r j := by
  rfl

/-- Augmented right-hand side $y_\lambda = [y^\top,\; 0_N^\top]^\top$
(`arxiv_preprint.tex`, Section 3.2, equation (3)). -/
noncomputable def augTarget {d N : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin N) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | Sum.inl r => y.ofLp r
    | Sum.inr _ => 0

@[simp]
lemma augTarget_inl {d N : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (augTarget (N := N) y).ofLp (Sum.inl r) = y.ofLp r := by
  rfl

@[simp]
lemma augTarget_inr {d N : ℕ} (y : EuclideanSpace ℝ (Fin d)) (r : Fin N) :
    (augTarget (N := N) y).ofLp (Sum.inr r) = 0 := by
  rfl

/-- Joint Tikhonov-regularized least-squares objective (equation (2) of `arxiv_preprint.tex`):
$$\frac12 \|M(\theta) w - y(\theta)\|^2 + \frac{\lambda}{2}\|\Omega w\|^2
  + \frac{\mu}{2}R(\theta).$$ -/
noncomputable def jointObj {p d N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin d) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    (lam mu : ℝ) (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 +
    (lam / 2) * ‖Ω.toEuclideanLin w‖ ^ 2 + (mu / 2) * R θ

lemma jointObj_def {p d N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin d) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    (lam mu : ℝ) (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    jointObj M y Ω R lam mu w θ =
      (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 +
        (lam / 2) * ‖Ω.toEuclideanLin w‖ ^ 2 + (mu / 2) * R θ := by
  rfl

/-- Augmented least-squares objective (equation (3) of `arxiv_preprint.tex`):
$$\frac12 \|M_\lambda(\theta) w - y_\lambda(\theta)\|^2 + \frac{\mu}{2} R(\theta).$$ -/
noncomputable def augObj {p d N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin d) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    (lam mu : ℝ) (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖(augMatrix (M θ) Ω lam).toEuclideanLin w - augTarget (N := N) (y θ)‖ ^ 2 +
    (mu / 2) * R θ

lemma augObj_def {p d N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin d) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (R : EuclideanSpace ℝ (Fin p) → ℝ)
    (lam mu : ℝ) (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    augObj M y Ω R lam mu w θ =
      (1 / 2 : ℝ) * ‖(augMatrix (M θ) Ω lam).toEuclideanLin w - augTarget (N := N) (y θ)‖ ^ 2 +
        (mu / 2) * R θ := by
  rfl

/-- Normal matrix $M^\top M \in \mathbb{R}^{N \times N}$. -/
def normalMatrix {ι N : Type*} [Fintype ι] (M : Matrix ι N ℝ) : Matrix N N ℝ :=
  Mᵀ * M

lemma normalMatrix_def {ι N : Type*} [Fintype ι] (M : Matrix ι N ℝ) :
    normalMatrix M = Mᵀ * M := by
  rfl

/-- Closed-form least-squares pseudoinverse matrix $M^+ = (M^\top M)^{-1} M^\top$ for full
column-rank matrices (equation (6) of `arxiv_preprint.tex`). -/
noncomputable def fullColRankPinv {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) : Matrix N ι ℝ :=
  (normalMatrix M)⁻¹ * Mᵀ

lemma fullColRankPinv_def {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) :
    fullColRankPinv M = (Mᵀ * M)⁻¹ * Mᵀ := by
  rfl

/-- Closed-form lower-level solution $\widehat w = (M^\top M)^{-1} M^\top y$
(equation (6) of `arxiv_preprint.tex`). -/
noncomputable def lowerSol {ι N : Type*} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ N :=
  (fullColRankPinv M).toEuclideanLin y

lemma lowerSol_def {ι N : Type*} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) (y : EuclideanSpace ℝ ι) :
    lowerSol M y = (fullColRankPinv M).toEuclideanLin y := by
  rfl

/-- Orthogonal range projector $\mathcal{P}(M) = M M^+ = M (M^\top M)^{-1} M^\top$
(Section 3.1 and equation (7) of `arxiv_preprint.tex`). -/
noncomputable def rangeProj {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) : Matrix ι ι ℝ :=
  M * fullColRankPinv M

lemma rangeProj_def {ι N : Type*} [Fintype ι] [Fintype N] [DecidableEq N]
    (M : Matrix ι N ℝ) :
    rangeProj M = M * fullColRankPinv M := by
  rfl

/-- Lower-level least-squares objective $f_L(w, \theta) = \frac12 \|M_L(\theta) w - y_L(\theta)\|^2$
(equation (8) of `arxiv_preprint.tex`). -/
noncomputable def lowerObj {p m N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2

lemma lowerObj_def {p m N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    lowerObj M y w θ = (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 := by
  rfl

/-- Upper-level objective $f_U(w, \theta) = \frac12 \|M_U(\theta) w - y_U(\theta)\|^2 +
\frac{\mu}{2} R(\theta)$ (equation (8) of `arxiv_preprint.tex`). -/
noncomputable def upperObj {p m N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 + (mu / 2) * R θ

lemma upperObj_def {p m N : ℕ}
    (M : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    upperObj M y R mu w θ =
      (1 / 2 : ℝ) * ‖(M θ).toEuclideanLin w - y θ‖ ^ 2 + (mu / 2) * R θ := by
  rfl

/-- Collapsed single-level reduced objective
$\widehat f_U(\theta) = f_U(\widehat w(\theta), \theta)$ with
$\widehat w(\theta) = M_L(\theta)^+ y_L(\theta)$ (equations (7)–(8) of `arxiv_preprint.tex`). -/
noncomputable def reducedUpperObj {p m N : ℕ}
    (M_U M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y_U y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  upperObj M_U y_U R mu (lowerSol (M_L θ) (y_L θ)) θ

lemma reducedUpperObj_def {p m N : ℕ}
    (M_U M_L : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin N) ℝ)
    (y_U y_L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin p) → ℝ) (mu : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    reducedUpperObj M_U M_L y_U y_L R mu θ =
      upperObj M_U y_U R mu (lowerSol (M_L θ) (y_L θ)) θ := by
  rfl

/-- Auxiliary matrix $\Gamma(\theta) = M_U(\theta)(M_L(\theta)^\top M_L(\theta))^{-1}$
appearing in the hypergradient formula (equation (10) of `arxiv_preprint.tex`). -/
noncomputable def couplingMatrix {m N : ℕ}
    (M_U M_L : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin N) ℝ :=
  M_U * (normalMatrix M_L)⁻¹

lemma couplingMatrix_def {m N : ℕ} (M_U M_L : Matrix (Fin m) (Fin N) ℝ) :
    couplingMatrix M_U M_L = M_U * (M_Lᵀ * M_L)⁻¹ := by
  rfl

/-! ### Section 3.4: Structured lower-level constraints and $Q$-metric projection -/

/-- Regularized normal matrix $Q(M) = M^\top M + \lambda \Omega^\top \Omega$
(Section 3.4 and Proposition 3.1 of `arxiv_preprint.tex`). -/
def qMatrix {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Mᵀ * M + lam • (Ωᵀ * Ω)

lemma qMatrix_def {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ) :
    qMatrix M Ω lam = Mᵀ * M + lam • (Ωᵀ * Ω) := by
  rfl

/-- Squared $Q$-norm $\|x\|_Q^2 = \langle x, Q x \rangle$ for $Q \in \mathbb{R}^{N \times N}$
(Section 3.4 of `arxiv_preprint.tex`). -/
noncomputable def qNormSq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪x, Q.toEuclideanLin x⟫_ℝ

lemma qNormSq_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    qNormSq Q x = ⟪x, Q.toEuclideanLin x⟫_ℝ := by
  rfl

/-- Unconstrained Tikhonov minimizer $\widehat w(M, y) = Q(M)^{-1} M^\top y$
(Section 3.4 and Proposition 3.1 of `arxiv_preprint.tex`). -/
noncomputable def tikhonovSol {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (M : Matrix (Fin m) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin N) :=
  ((qMatrix M Ω lam)⁻¹ * Mᵀ).toEuclideanLin y

lemma tikhonovSol_def {m N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (M : Matrix (Fin m) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    tikhonovSol Ω lam M y = ((qMatrix M Ω lam)⁻¹ * Mᵀ).toEuclideanLin y := by
  rfl

/-- Set of $Q$-metric minimizers $\arg\min_{w \in \mathscr{W}} \|w - \widehat w\|_Q^2$. -/
def qProjSet {N : ℕ} (W : Set (EuclideanSpace ℝ (Fin N)))
    (Q : Matrix (Fin N) (Fin N) ℝ) (wHat : EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {w ∈ W | ∀ z ∈ W, qNormSq Q (w - wHat) ≤ qNormSq Q (z - wHat)}

lemma mem_qProjSet_iff {N : ℕ} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Q : Matrix (Fin N) (Fin N) ℝ} {wHat w : EuclideanSpace ℝ (Fin N)} :
    w ∈ qProjSet W Q wHat ↔ w ∈ W ∧ ∀ z ∈ W, qNormSq Q (w - wHat) ≤ qNormSq Q (z - wHat) := by
  rfl

/-- $Q$-metric projection $\mathcal{P}_{\mathscr{W}}^Q(\widehat w)$ defined via the unique
minimizer of $\|w - \widehat w\|_Q^2$ on $\mathscr{W}$ when it exists (defaulting to $\widehat w$
otherwise). For positive definite $Q$ and Chebyshev (hence closed convex nonempty) $\mathscr{W}$,
this coincides with the unique minimizer. -/
noncomputable def qProj {N : ℕ} (W : Set (EuclideanSpace ℝ (Fin N)))
    (Q : Matrix (Fin N) (Fin N) ℝ) (wHat : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  by
    classical
    exact if h : (qProjSet W Q wHat).Nonempty then h.choose else wHat

lemma qProj_def {N : ℕ} (W : Set (EuclideanSpace ℝ (Fin N)))
    (Q : Matrix (Fin N) (Fin N) ℝ) (wHat : EuclideanSpace ℝ (Fin N)) :
    qProj W Q wHat =
      @dite _ (qProjSet W Q wHat).Nonempty (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ wHat) := by
  rfl

/-- Lower-level optimal solution map $\Pi : \mathbb{R}^{m \times N} \times \mathbb{R}^m \to
\mathbb{R}^N$, $\Pi(M, y) = \mathcal{P}_{\mathscr{W}}^{Q(M)}(\widehat w(M, y))$ of Proposition 3.1
(`arxiv_preprint.tex:362–365`). -/
noncomputable def structuredSolMap {m N : ℕ} (W : Set (EuclideanSpace ℝ (Fin N)))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin N) :=
  qProj W (qMatrix p.1 Ω lam) (tikhonovSol Ω lam p.1 p.2)

lemma structuredSolMap_def {m N : ℕ} (W : Set (EuclideanSpace ℝ (Fin N)))
    (Ω : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (M : Matrix (Fin m) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    structuredSolMap W Ω lam (M, y) =
      qProj W (qMatrix M Ω lam) (tikhonovSol Ω lam M y) := by
  rfl

/-! ### Sections 4–5: Product feasible set, BLMO (Algorithm 2), CR-VarPro (Algorithm 1), Armijo -/

/-- Product Euclidean space $\mathbb{R}^{p_A} \times \mathbb{R}^{p_B}$ endowed with the $\ell^2$
product inner product and norm $\|(u_A, u_B)\|^2 = \|u_A\|^2 + \|u_B\|^2$. -/
abbrev BlockSpace (E₁ E₂ : Type*) := WithLp 2 (E₁ × E₂)

/-- Product feasible set $\mathcal{C} = \mathcal{C}_A \times \mathbb{R}^{p_B}$ inside
`BlockSpace E₁ E₂`. -/
def prodFeasible {E₁ E₂ : Type*} (CA : Set E₁) : Set (BlockSpace E₁ E₂) :=
  {θ | θ.ofLp.1 ∈ CA}

@[simp]
lemma mem_prodFeasible_iff {E₁ E₂ : Type*} {CA : Set E₁} {θ : BlockSpace E₁ E₂} :
    θ ∈ prodFeasible CA ↔ θ.ofLp.1 ∈ CA := by
  rfl

/-- Augmented diameter $\bar\Delta = \sqrt{\Delta_A^2 + 1}$ where
$\Delta_A = \mathrm{diam}(\mathcal{C}_A)$ (`arxiv_preprint.tex:741–743`). -/
noncomputable def augDiam {E₁ : Type*} [PseudoMetricSpace E₁] (CA : Set E₁) : ℝ :=
  Real.sqrt (Metric.diam CA ^ 2 + 1)

lemma augDiam_def {E₁ : Type*} [PseudoMetricSpace E₁] (CA : Set E₁) :
    augDiam CA = Real.sqrt (Metric.diam CA ^ 2 + 1) := by
  rfl

lemma augDiam_sq {E₁ : Type*} [PseudoMetricSpace E₁] (CA : Set E₁) :
    augDiam CA ^ 2 = Metric.diam CA ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

lemma augDiam_pos {E₁ : Type*} [PseudoMetricSpace E₁] (CA : Set E₁) :
    0 < augDiam CA :=
  Real.sqrt_pos.mpr (by positivity)

/-- Specification of Algorithm 2 (Block Linear Minimization Oracle, `alg:BLMO`,
`arxiv_preprint.tex:632–641`): given current iterate
$\tilde\theta = (\tilde\theta_A, \tilde\theta_B)$ and hypergradient $g = (g_A, g_B)$,
$\bar\theta = (\bar\theta_A, \bar\theta_B)$ minimizes $\langle \theta_A, g_A \rangle$ over
$\mathcal{C}_A$ and $\langle \theta_B, g_B \rangle$ over the closed unit ball
$\|\theta_B - \tilde\theta_B\| \le 1$. -/
def IsBLMOOutput {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (CA : Set E₁) (g : BlockSpace E₁ E₂) (θ θBar : BlockSpace E₁ E₂) : Prop :=
  θBar.ofLp.1 ∈ CA ∧
  (∀ x ∈ CA, ⟪θBar.ofLp.1, g.ofLp.1⟫_ℝ ≤ ⟪x, g.ofLp.1⟫_ℝ) ∧
  ‖θBar.ofLp.2 - θ.ofLp.2‖ ≤ 1 ∧
  (∀ y : E₂, ‖y - θ.ofLp.2‖ ≤ 1 → ⟪θBar.ofLp.2, g.ofLp.2⟫_ℝ ≤ ⟪y, g.ofLp.2⟫_ℝ)

lemma isBLMOOutput_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (CA : Set E₁) (g θ θBar : BlockSpace E₁ E₂) :
    IsBLMOOutput CA g θ θBar ↔
      θBar.ofLp.1 ∈ CA ∧
      (∀ x ∈ CA, ⟪θBar.ofLp.1, g.ofLp.1⟫_ℝ ≤ ⟪x, g.ofLp.1⟫_ℝ) ∧
      ‖θBar.ofLp.2 - θ.ofLp.2‖ ≤ 1 ∧
      (∀ y : E₂, ‖y - θ.ofLp.2‖ ≤ 1 →
        ⟪θBar.ofLp.2, g.ofLp.2⟫_ℝ ≤ ⟪y, g.ofLp.2⟫_ℝ) := by
  rfl

/-- Explicit normalized-gradient step on the unconstrained block
(`arxiv_preprint.tex:689–705`):
$\bar\theta_B = \tilde\theta_B - g_B / \|g_B\|$ if $g_B \ne 0$,
and $\tilde\theta_B$ if $g_B = 0$. -/
noncomputable def blmoUnconstrainedStep {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (θB gB : E₂) : E₂ :=
  by
    classical
    exact if gB = 0 then θB else θB - (‖gB‖⁻¹) • gB

lemma blmoUnconstrainedStep_zero {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (θB : E₂) :
    blmoUnconstrainedStep θB 0 = θB := by
  simp [blmoUnconstrainedStep]

lemma blmoUnconstrainedStep_of_ne_zero {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (θB : E₂) {gB : E₂} (hg : gB ≠ 0) :
    blmoUnconstrainedStep θB gB = θB - (‖gB‖⁻¹) • gB := by
  simp [blmoUnconstrainedStep, hg]

/-- Frank–Wolfe stationarity gap $g_t = -\langle \nabla \widehat f_U(\theta^{(t)}),
\bar\theta^{(t)} - \theta^{(t)} \rangle$ (`arxiv_preprint.tex:609–619`). -/
noncomputable def fwGap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (g θ θBar : BlockSpace E₁ E₂) : ℝ :=
  -⟪g, θBar - θ⟫_ℝ

lemma fwGap_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (g θ θBar : BlockSpace E₁ E₂) :
    fwGap g θ θBar = -⟪g, θBar - θ⟫_ℝ := by
  rfl

/-- First-order stationarity on the product feasible set $\mathcal{C}_A \times E_2$:
$\langle g_A, x - \theta_A \rangle \ge 0$ for all $x \in \mathcal{C}_A$ and $g_B = 0$
(`arxiv_preprint.tex:771–778, 1166–1179`). -/
def IsStationary {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [Zero E₂] (CA : Set E₁) (g θ : BlockSpace E₁ E₂) : Prop :=
  (∀ x ∈ CA, 0 ≤ ⟪g.ofLp.1, x - θ.ofLp.1⟫_ℝ) ∧ g.ofLp.2 = 0

lemma isStationary_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [Zero E₂] (CA : Set E₁) (g θ : BlockSpace E₁ E₂) :
    IsStationary CA g θ ↔ (∀ x ∈ CA, 0 ≤ ⟪g.ofLp.1, x - θ.ofLp.1⟫_ℝ) ∧ g.ofLp.2 = 0 := by
  rfl

/-- Canonical Frank–Wolfe stepsize threshold
$\bar\alpha_t = \min\{1, g_t / (L \bar\Delta^2)\}$ (`arxiv_preprint.tex:782–789`). -/
noncomputable def alphaBar {E₁ : Type*} [PseudoMetricSpace E₁] (L : ℝ) (CA : Set E₁)
    (g : ℝ) : ℝ :=
  min 1 (g / (L * augDiam CA ^ 2))

lemma alphaBar_def {E₁ : Type*} [PseudoMetricSpace E₁] (L : ℝ) (CA : Set E₁) (g : ℝ) :
    alphaBar L CA g = min 1 (g / (L * augDiam CA ^ 2)) := by
  rfl

/-- Specification of an iterate sequence generated by Algorithm 1 (CR-VarPro,
`alg:constrained_varpro`, `arxiv_preprint.tex:575–592`):
$\theta^{(0)} \in \mathcal{C}_A \times E_2$, $\bar\theta^{(t)}$ is a BLMO output at $\theta^{(t)}$
with gradient $\nabla \widehat f_U(\theta^{(t)})$, $\alpha_t \in (0, 1]$, and
$\theta^{(t+1)} = \theta^{(t)} + \alpha_t (\bar\theta^{(t)} - \theta^{(t)})$. -/
def IsCRVarProSeq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (CA : Set E₁) (grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂)
    (θ θBar : ℕ → BlockSpace E₁ E₂) (α : ℕ → ℝ) : Prop :=
  θ 0 ∈ prodFeasible CA ∧
  (∀ t, IsBLMOOutput CA (grad (θ t)) (θ t) (θBar t)) ∧
  (∀ t, α t ∈ Set.Ioc (0 : ℝ) 1) ∧
  (∀ t, θ (t + 1) = θ t + α t • (θBar t - θ t))

lemma isCRVarProSeq_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (CA : Set E₁) (grad : BlockSpace E₁ E₂ → BlockSpace E₁ E₂)
    (θ θBar : ℕ → BlockSpace E₁ E₂) (α : ℕ → ℝ) :
    IsCRVarProSeq CA grad θ θBar α ↔
      θ 0 ∈ prodFeasible CA ∧
      (∀ t, IsBLMOOutput CA (grad (θ t)) (θ t) (θBar t)) ∧
      (∀ t, α t ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ t, θ (t + 1) = θ t + α t • (θBar t - θ t)) := by
  rfl

/-- Armijo sufficient-decrease condition for a candidate stepsize $\alpha$
(equation (16) / `Armijo`, `arxiv_preprint.tex:1190–1196`):
$f(\theta) - f(\theta + \alpha d) \ge \gamma \alpha g$. -/
def SatisfiesArmijo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (θ d : E) (g γ α : ℝ) : Prop :=
  γ * α * g ≤ f θ - f (θ + α • d)

lemma satisfiesArmijo_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (θ d : E) (g γ α : ℝ) :
    SatisfiesArmijo f θ d g γ α ↔ γ * α * g ≤ f θ - f (θ + α • d) := by
  rfl

/-- Predicate that $\alpha = \delta^j$ is chosen by the Armijo backtracking rule
(equations (15)–(16), `arxiv_preprint.tex:1186–1197`): $j \in \mathbb{N}$ is the smallest
nonnegative integer such that $\delta^j$ satisfies `SatisfiesArmijo`. -/
def IsArmijoStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (θ d : E) (g γ δ α : ℝ) : Prop :=
  ∃ j : ℕ, α = δ ^ j ∧ SatisfiesArmijo f θ d g γ (δ ^ j) ∧
    ∀ k < j, ¬ SatisfiesArmijo f θ d g γ (δ ^ k)

lemma isArmijoStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (θ d : E) (g γ δ α : ℝ) :
    IsArmijoStep f θ d g γ δ α ↔
      ∃ j : ℕ, α = δ ^ j ∧ SatisfiesArmijo f θ d g γ (δ ^ j) ∧
        ∀ k < j, ¬ SatisfiesArmijo f θ d g γ (δ ^ k) := by
  rfl

end

end Papers.arxiv_2606_23939
