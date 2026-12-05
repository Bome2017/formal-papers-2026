module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.Positivity

/-!
# Finite-Data CSA Transfer Matrix as an Empirical Orthogonal Projection

This module formalizes the finite-sample part of Appendix H
(`\label{app:CSA_projected_composition_operator}`), specifically Equation (25)
(`\label{eq:CSA_empirical_transfer}`) and Proposition 2
(`\label{prop:finite_data_transfer_projection}`), of Godara, Tay, and Mattar, *"Beyond DSA:
Conjugacy-based Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`).

## Main declarations

* `Papers.«arxiv-2607.04493».empiricalGramMatrix`,
  `Papers.«arxiv-2607.04493».empiricalCrossVector`,
  `Papers.«arxiv-2607.04493».empiricalCrossMatrix`,
  `Papers.«arxiv-2607.04493».empiricalTransferRow`,
  `Papers.«arxiv-2607.04493».empiricalTransferMatrix`: empirical Gram matrix $G_{\Phi,M}$,
  cross-covariance, and closed-form empirical CSA transfer matrix $P_{\theta,M}$.
* `Papers.«arxiv-2607.04493».empiricalInner`,
  `Papers.«arxiv-2607.04493».empiricalNormSq`,
  `Papers.«arxiv-2607.04493».empiricalRowLoss`,
  `Papers.«arxiv-2607.04493».empiricalMeanSqLoss`: empirical $L^2(\widehat{\mu}_M)$ pairing,
  seminorm squared, and least-squares objectives (`\label{eq:CSA_empirical_transfer}`).
* `Papers.«arxiv-2607.04493».reconstructObs`, `Papers.«arxiv-2607.04493».dictSpan`:
  reconstructed dictionary observable $p^\top \Phi$ and span $V_\Phi$.
* `Papers.«arxiv-2607.04493».empiricalInner_residual_eq_zero`,
  `Papers.«arxiv-2607.04493».isLeast_empiricalRowLoss`,
  `Papers.«arxiv-2607.04493».empiricalMeanSqLoss_ge`,
  `Papers.«arxiv-2607.04493».empiricalMeanSqLoss_eq_iff`,
  `Papers.«arxiv-2607.04493».empiricalProjection_unique`,
  `Papers.«arxiv-2607.04493».empiricalTransferMatrix_mulVec_orthogonal`: Proposition 2
  (`\label{prop:finite_data_transfer_projection}`).

## Source correspondence

* Equation (25) (`\label{eq:CSA_empirical_transfer}`) $\leftrightarrow$ `empiricalMeanSqLoss`,
  `empiricalTransferMatrix`.
* Proposition 2 (`\label{prop:finite_data_transfer_projection}`) $\leftrightarrow$
  `empiricalInner_residual_eq_zero`, `isLeast_empiricalRowLoss`, `empiricalMeanSqLoss_ge`,
  `empiricalMeanSqLoss_eq_iff`, `empiricalProjection_unique`,
  `empiricalTransferMatrix_mulVec_orthogonal`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_04493

/-! ### 1. Empirical Gram Matrix, Transfer Matrix, and Empirical Inner Product -/

/-- The empirical Gram matrix
$G_{\Phi,M} = \frac{1}{M} \sum_{\ell=1}^M \Phi(x_\ell)\Phi(x_\ell)^\top \in \mathbb{R}^{m\times m}$
of a dictionary $\Phi : X \to \mathrm{Fin}\, m \to \mathbb{R}$ evaluated at sample points
$x : \mathrm{Fin}\, M \to X$ (Proposition 2, `\label{prop:finite_data_transfer_projection}`). -/
noncomputable def empiricalGramMatrix {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Φ (x ℓ) k

theorem empiricalGramMatrix_def {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) :
    empiricalGramMatrix Φ x =
      Matrix.of fun i k ↦ (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Φ (x ℓ) k := by
  rfl

@[simp, grind =]
theorem empiricalGramMatrix_apply {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) (i k : Fin m) :
    empiricalGramMatrix Φ x i k = (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Φ (x ℓ) k := by
  rfl

/-- The empirical Gram matrix $G_{\Phi,M}$ is symmetric. -/
@[simp]
theorem empiricalGramMatrix_transpose {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) :
    (empiricalGramMatrix Φ x)ᵀ = empiricalGramMatrix Φ x := by
  ext i k
  simp [mul_comm]

/-- The $j$-th empirical cross-covariance vector
$\frac{1}{M} \sum_{\ell=1}^M \Phi(x_\ell) \psi_j(h(x_\ell)) \in \mathbb{R}^m$ between the source
dictionary $\Phi$ and the $j$-th pulled-back target observable $\psi_j \circ h$. -/
noncomputable def empiricalCrossVector {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) (j : Fin n) :
    Fin m → ℝ :=
  fun i ↦ (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Ψ (h (x ℓ)) j

theorem empiricalCrossVector_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) (j : Fin n) :
    empiricalCrossVector Φ Ψ h x j =
      fun i ↦ (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Ψ (h (x ℓ)) j := by
  rfl

@[simp, grind =]
theorem empiricalCrossVector_apply {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (j : Fin n) (i : Fin m) :
    empiricalCrossVector Φ Ψ h x j i =
      (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * Ψ (h (x ℓ)) j := by
  rfl

/-- The empirical cross-covariance matrix
$\frac{1}{M} \sum_{\ell=1}^M \Phi(x_\ell)\Psi(h(x_\ell))^\top \in \mathbb{R}^{m\times n}$
whose $j$-th column is `empiricalCrossVector Φ Ψ h x j`. -/
noncomputable def empiricalCrossMatrix {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ empiricalCrossVector Φ Ψ h x j i

theorem empiricalCrossMatrix_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) :
    empiricalCrossMatrix Φ Ψ h x = Matrix.of fun i j ↦ empiricalCrossVector Φ Ψ h x j i := by
  rfl

@[simp, grind =]
theorem empiricalCrossMatrix_apply {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (i : Fin m) (j : Fin n) :
    empiricalCrossMatrix Φ Ψ h x i j = empiricalCrossVector Φ Ψ h x j i := by
  rfl

/-- The $j$-th row
$p_{j,M} = G_{\Phi,M}^{-1} \frac{1}{M}\sum_{\ell=1}^M \Phi(x_\ell)\psi_j(h(x_\ell))$
of the empirical CSA transfer matrix $P_{\theta,M}$ (proof of Proposition 2,
`\label{prop:finite_data_transfer_projection}`). -/
noncomputable def empiricalTransferRow {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) (j : Fin n) :
    Fin m → ℝ :=
  (empiricalGramMatrix Φ x)⁻¹.mulVec (empiricalCrossVector Φ Ψ h x j)

theorem empiricalTransferRow_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) (j : Fin n) :
    empiricalTransferRow Φ Ψ h x j =
      (empiricalGramMatrix Φ x)⁻¹.mulVec (empiricalCrossVector Φ Ψ h x j) := by
  rfl

/-- The empirical CSA basis-transfer matrix $P_{\theta,M} \in \mathbb{R}^{n\times m}$ whose
$j$-th row is `empiricalTransferRow Φ Ψ h x j` (`\label{eq:CSA_empirical_transfer}`,
`\label{prop:finite_data_transfer_projection}`). -/
noncomputable def empiricalTransferMatrix {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ empiricalTransferRow Φ Ψ h x j i

theorem empiricalTransferMatrix_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X) :
    empiricalTransferMatrix Φ Ψ h x =
      Matrix.of fun j i ↦ empiricalTransferRow Φ Ψ h x j i := by
  rfl

@[simp, grind =]
theorem empiricalTransferMatrix_apply {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (j : Fin n) (i : Fin m) :
    empiricalTransferMatrix Φ Ψ h x j i = empiricalTransferRow Φ Ψ h x j i := by
  rfl

/-- The empirical $L^2(\widehat{\mu}_M)$ bilinear pairing
$\langle u, v \rangle_{L^2(\widehat{\mu}_M)} = \frac{1}{M} \sum_{\ell=1}^M u(x_\ell) v(x_\ell)$
associated with the empirical measure
$\widehat{\mu}_M = \frac{1}{M}\sum_{\ell=1}^M \delta_{x_\ell}$. -/
noncomputable def empiricalInner {X : Type*} {M : ℕ}
    (x : Fin M → X) (u v : X → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ ℓ : Fin M, u (x ℓ) * v (x ℓ)

theorem empiricalInner_def {X : Type*} {M : ℕ} (x : Fin M → X) (u v : X → ℝ) :
    empiricalInner x u v = (1 / (M : ℝ)) * ∑ ℓ : Fin M, u (x ℓ) * v (x ℓ) := by
  rfl

theorem empiricalInner_comm {X : Type*} {M : ℕ} (x : Fin M → X) (u v : X → ℝ) :
    empiricalInner x u v = empiricalInner x v u := by
  simp only [empiricalInner, mul_comm (u _)]

@[simp]
theorem empiricalInner_zero_right {X : Type*} {M : ℕ} (x : Fin M → X) (u : X → ℝ) :
    empiricalInner x u 0 = 0 := by
  simp [empiricalInner]

@[simp]
theorem empiricalInner_zero_left {X : Type*} {M : ℕ} (x : Fin M → X) (v : X → ℝ) :
    empiricalInner x 0 v = 0 := by
  simp [empiricalInner]

theorem empiricalInner_add_right {X : Type*} {M : ℕ} (x : Fin M → X) (u v₁ v₂ : X → ℝ) :
    empiricalInner x u (v₁ + v₂) = empiricalInner x u v₁ + empiricalInner x u v₂ := by
  simp only [empiricalInner, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

theorem empiricalInner_add_left {X : Type*} {M : ℕ} (x : Fin M → X) (u₁ u₂ v : X → ℝ) :
    empiricalInner x (u₁ + u₂) v = empiricalInner x u₁ v + empiricalInner x u₂ v := by
  rw [empiricalInner_comm, empiricalInner_add_right, empiricalInner_comm x v u₁,
    empiricalInner_comm x v u₂]

theorem empiricalInner_sub_left {X : Type*} {M : ℕ} (x : Fin M → X) (u₁ u₂ v : X → ℝ) :
    empiricalInner x (u₁ - u₂) v = empiricalInner x u₁ v - empiricalInner x u₂ v := by
  have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by
    ext z
    simp [sub_eq_add_neg]
  have hsmul : empiricalInner x ((-1 : ℝ) • u₂) v = -empiricalInner x u₂ v := by
    simp only [empiricalInner, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, Finset.sum_neg_distrib,
      mul_neg]
  rw [hsub, empiricalInner_add_left, hsmul, sub_eq_add_neg]

theorem empiricalInner_smul_right {X : Type*} {M : ℕ} (x : Fin M → X) (c : ℝ) (u v : X → ℝ) :
    empiricalInner x u (c • v) = c * empiricalInner x u v := by
  simp only [empiricalInner, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

theorem empiricalInner_smul_left {X : Type*} {M : ℕ} (x : Fin M → X) (c : ℝ) (u v : X → ℝ) :
    empiricalInner x (c • u) v = c * empiricalInner x u v := by
  rw [empiricalInner_comm, empiricalInner_smul_right, empiricalInner_comm]

/-- The empirical $L^2(\widehat{\mu}_M)$ squared seminorm
$\|u\|_{L^2(\widehat{\mu}_M)}^2 = \frac{1}{M}\sum_{\ell=1}^M u(x_\ell)^2$. -/
noncomputable def empiricalNormSq {X : Type*} {M : ℕ} (x : Fin M → X) (u : X → ℝ) : ℝ :=
  empiricalInner x u u

theorem empiricalNormSq_def {X : Type*} {M : ℕ} (x : Fin M → X) (u : X → ℝ) :
    empiricalNormSq x u = empiricalInner x u u := by
  rfl

theorem empiricalNormSq_eq_sum_sq {X : Type*} {M : ℕ} (x : Fin M → X) (u : X → ℝ) :
    empiricalNormSq x u = (1 / (M : ℝ)) * ∑ ℓ : Fin M, u (x ℓ) ^ 2 := by
  simp only [empiricalNormSq, empiricalInner, sq]

theorem empiricalNormSq_nonneg {X : Type*} {M : ℕ} (x : Fin M → X) (u : X → ℝ) :
    0 ≤ empiricalNormSq x u := by
  rw [empiricalNormSq_eq_sum_sq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _)

/-! ### 2. Dictionary Subspace, Losses, and Proposition 2 -/

/-- The empirical row least-squares loss
$\frac{1}{M} \sum_{\ell=1}^M (\psi_j(h(x_\ell)) - p^\top \Phi(x_\ell))^2$ for approximating
$\mathcal{C}_h \psi_j$ by $p^\top \Phi$ (proof of Proposition 2,
`\label{prop:finite_data_transfer_projection}`). -/
noncomputable def empiricalRowLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (j : Fin n) (p : Fin m → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ ℓ : Fin M, (Ψ (h (x ℓ)) j - dotProduct p (Φ (x ℓ))) ^ 2

theorem empiricalRowLoss_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (j : Fin n) (p : Fin m → ℝ) :
    empiricalRowLoss Φ Ψ h x j p =
      (1 / (M : ℝ)) * ∑ ℓ : Fin M, (Ψ (h (x ℓ)) j - dotProduct p (Φ (x ℓ))) ^ 2 := by
  rfl

/-- The full empirical CSA least-squares objective
$\frac{1}{M} \sum_{\ell=1}^M \|\Psi(h(x_\ell)) - P\Phi(x_\ell)\|_2^2$
(Equation (25), `\label{eq:CSA_empirical_transfer}`). -/
noncomputable def empiricalMeanSqLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ ℓ : Fin M, ∑ j : Fin n, (Ψ (h (x ℓ)) j - P.mulVec (Φ (x ℓ)) j) ^ 2

theorem empiricalMeanSqLoss_def {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    empiricalMeanSqLoss Φ Ψ h x P =
      (1 / (M : ℝ)) * ∑ ℓ : Fin M, ∑ j : Fin n, (Ψ (h (x ℓ)) j - P.mulVec (Φ (x ℓ)) j) ^ 2 := by
  rfl

/-- The empirical CSA least-squares objective separates into the sum of row least-squares
objectives over $j \in \mathrm{Fin}\, n$. -/
theorem empiricalMeanSqLoss_eq_sum_empiricalRowLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (P : Matrix (Fin n) (Fin m) ℝ) :
    empiricalMeanSqLoss Φ Ψ h x P = ∑ j : Fin n, empiricalRowLoss Φ Ψ h x j (P j) := by
  simp only [empiricalMeanSqLoss, empiricalRowLoss, Matrix.mulVec]
  rw [Finset.sum_comm, Finset.mul_sum]

/-- The scalar observable $z \mapsto p^\top \Phi(z) = \sum_{i=1}^m p_i \phi_i(z)$ reconstructed
from coefficient vector $p \in \mathbb{R}^m$ in the dictionary $\Phi$. -/
def reconstructObs {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (p : Fin m → ℝ) : X → ℝ :=
  fun z ↦ dotProduct p (Φ z)

theorem reconstructObs_def {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (p : Fin m → ℝ) :
    reconstructObs Φ p = fun z ↦ dotProduct p (Φ z) := by
  rfl

@[simp, grind =]
theorem reconstructObs_apply {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (p : Fin m → ℝ) (z : X) :
    reconstructObs Φ p z = dotProduct p (Φ z) := by
  rfl

@[simp]
theorem reconstructObs_zero {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) :
    reconstructObs Φ 0 = 0 := by
  ext z
  simp [reconstructObs]

theorem reconstructObs_add {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (p q : Fin m → ℝ) :
    reconstructObs Φ (p + q) = reconstructObs Φ p + reconstructObs Φ q := by
  ext z
  simp [reconstructObs, add_dotProduct]

theorem reconstructObs_sub {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (p q : Fin m → ℝ) :
    reconstructObs Φ (p - q) = reconstructObs Φ p - reconstructObs Φ q := by
  ext z
  simp [reconstructObs, sub_dotProduct]

theorem reconstructObs_smul {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (c : ℝ) (p : Fin m → ℝ) :
    reconstructObs Φ (c • p) = c • reconstructObs Φ p := by
  ext z
  simp [reconstructObs, smul_dotProduct]

/-- The finite-dimensional dictionary subspace
$V_\Phi = \mathrm{span}\{\phi_1,\ldots,\phi_m\} \subset \mathbb{R}^X$. -/
def dictSpan {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ fun z ↦ Φ z i)

theorem dictSpan_def {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) :
    dictSpan Φ = Submodule.span ℝ (Set.range fun i : Fin m ↦ fun z ↦ Φ z i) := by
  rfl

/-- Every linear combination `reconstructObs Φ p` lies in `dictSpan Φ`. -/
theorem reconstructObs_mem_dictSpan {X : Type*} {m : ℕ}
    (Φ : X → Fin m → ℝ) (p : Fin m → ℝ) :
    reconstructObs Φ p ∈ dictSpan Φ := by
  have h_eq : reconstructObs Φ p = ∑ i : Fin m, p i • (fun z ↦ Φ z i) := by
    ext z
    simp [reconstructObs, dotProduct]
  rw [h_eq, dictSpan]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.smul_mem _ (p i) (Submodule.subset_span ⟨i, rfl⟩)

/-- An observable lies in `dictSpan Φ` if and only if it is of the form `reconstructObs Φ p`
for some coefficient vector $p \in \mathbb{R}^m$. -/
theorem mem_dictSpan_iff {X : Type*} {m : ℕ} (Φ : X → Fin m → ℝ) (g : X → ℝ) :
    g ∈ dictSpan Φ ↔ ∃ p : Fin m → ℝ, g = reconstructObs Φ p := by
  constructor
  · intro hg
    let S : Submodule ℝ (X → ℝ) :=
      { carrier := {f | ∃ p : Fin m → ℝ, f = reconstructObs Φ p}
        add_mem' := by
          rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
          exact ⟨p + q, (reconstructObs_add Φ p q).symm⟩
        zero_mem' := ⟨0, (reconstructObs_zero Φ).symm⟩
        smul_mem' := by
          rintro c _ ⟨p, rfl⟩
          exact ⟨c • p, (reconstructObs_smul Φ c p).symm⟩ }
    have hle : dictSpan Φ ≤ S := by
      rw [dictSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext z
      simp [reconstructObs]
    exact hle hg
  · rintro ⟨p, rfl⟩
    exact reconstructObs_mem_dictSpan Φ p

/-- The empirical inner product of two dictionary reconstructions is the quadratic form defined
by `empiricalGramMatrix Φ x`. -/
theorem empiricalInner_reconstructObs {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) (p q : Fin m → ℝ) :
    empiricalInner x (reconstructObs Φ p) (reconstructObs Φ q) =
      dotProduct p ((empiricalGramMatrix Φ x).mulVec q) := by
  simp only [empiricalInner, reconstructObs, dotProduct, Matrix.mulVec, empiricalGramMatrix_apply]
  have h_pt (ℓ : Fin M) :
      (∑ i : Fin m, p i * Φ (x ℓ) i) * (∑ k : Fin m, q k * Φ (x ℓ) k) =
        ∑ i : Fin m, ∑ k : Fin m, p i * (Φ (x ℓ) i * Φ (x ℓ) k) * q k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [h_pt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- The empirical inner product of a pulled-back target observable $\psi_j \circ h$ with a
dictionary reconstruction `reconstructObs Φ q` is the dot product with
`empiricalCrossVector Φ Ψ h x j`. -/
theorem empiricalInner_pullback_reconstructObs {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (j : Fin n) (q : Fin m → ℝ) :
    empiricalInner x (fun z ↦ Ψ (h z) j) (reconstructObs Φ q) =
      dotProduct (empiricalCrossVector Φ Ψ h x j) q := by
  simp only [empiricalInner, reconstructObs, dotProduct, empiricalCrossVector_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Normal equation for the $j$-th empirical transfer row: when $G_{\Phi,M}$ is invertible,
$G_{\Phi,M} p_{j,M}$ equals the empirical cross-covariance vector. -/
theorem empiricalGramMatrix_mulVec_empiricalTransferRow {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n) :
    (empiricalGramMatrix Φ x).mulVec (empiricalTransferRow Φ Ψ h x j) =
      empiricalCrossVector Φ Ψ h x j := by
  rw [empiricalTransferRow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
    Matrix.one_mulVec]

/-- Proposition 2 (`\label{prop:finite_data_transfer_projection}`), normal-equations form:
the empirical projection residual $\psi_j \circ h - p_{j,M}^\top \Phi$ is orthogonal in
$L^2(\widehat{\mu}_M)$ to every dictionary reconstruction $q^\top \Phi$. -/
theorem empiricalInner_residual_reconstructObs_eq_zero {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n) (q : Fin m → ℝ) :
    empiricalInner x
      (fun z ↦ Ψ (h z) j - reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z)
      (reconstructObs Φ q) = 0 := by
  have hsub : (fun z ↦ Ψ (h z) j - reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z) =
      (fun z ↦ Ψ (h z) j) + (-1 : ℝ) • reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) := by
    ext z
    simp [sub_eq_add_neg]
  have hsymm :
      dotProduct (empiricalTransferRow Φ Ψ h x j) ((empiricalGramMatrix Φ x).mulVec q) =
        dotProduct ((empiricalGramMatrix Φ x).mulVec (empiricalTransferRow Φ Ψ h x j)) q := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, empiricalGramMatrix_transpose]
  rw [hsub, empiricalInner_add_left, empiricalInner_smul_left,
    empiricalInner_pullback_reconstructObs, empiricalInner_reconstructObs, hsymm,
    empiricalGramMatrix_mulVec_empiricalTransferRow Φ Ψ h x hG j]
  ring

/-- **Proposition 2** (`\label{prop:finite_data_transfer_projection}`): when the empirical Gram
matrix $G_{\Phi,M}$ is invertible, the residual
$\mathcal{C}_h \psi_j - \sum_{i=1}^m (P_{\theta,M})_{ji} \phi_i$ is
$L^2(\widehat{\mu}_M)$-orthogonal to every observable $g \in V_\Phi = \mathrm{dictSpan}\,\Phi$.
Thus $\sum_{i=1}^m (P_{\theta,M})_{ji} \phi_i = \Pi_\Phi^{\widehat{\mu}_M} \mathcal{C}_h \psi_j$. -/
theorem empiricalInner_residual_eq_zero {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n)
    {g : X → ℝ} (hg : g ∈ dictSpan Φ) :
    empiricalInner x
      (fun z ↦ Ψ (h z) j - reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z) g = 0 := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨q, rfl⟩
  exact empiricalInner_residual_reconstructObs_eq_zero Φ Ψ h x hG j q

/-- The quadratic form of `empiricalGramMatrix Φ x` is nonnegative. -/
theorem empiricalGramMatrix_quad_nonneg {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) (d : Fin m → ℝ) :
    0 ≤ dotProduct d ((empiricalGramMatrix Φ x).mulVec d) := by
  rw [← empiricalInner_reconstructObs]
  exact empiricalNormSq_nonneg x (reconstructObs Φ d)

/-- The empirical Gram matrix `empiricalGramMatrix Φ x` is symmetric positive semidefinite. -/
theorem empiricalGramMatrix_posSemidef {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X) :
    (empiricalGramMatrix Φ x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun d ↦ ?_)
  · simp [Matrix.IsHermitian]
  · simpa using empiricalGramMatrix_quad_nonneg Φ x d

/-- When `empiricalGramMatrix Φ x` is invertible, its quadratic form vanishes if and only if
the vector vanishes. -/
theorem empiricalGramMatrix_quad_eq_zero_iff {X : Type*} {m M : ℕ}
    (Φ : X → Fin m → ℝ) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (d : Fin m → ℝ) :
    dotProduct d ((empiricalGramMatrix Φ x).mulVec d) = 0 ↔ d = 0 := by
  constructor
  · intro hd
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Subsingleton.elim d 0
      · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        have hG0 : empiricalGramMatrix Φ x = 0 := by
          ext i k
          simp [empiricalGramMatrix]
        rw [hG0, Matrix.det_zero] at hG
        exact False.elim (not_isUnit_zero hG)
    · rw [← empiricalInner_reconstructObs, ← empiricalNormSq_def,
        empiricalNormSq_eq_sum_sq] at hd
      have hM_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      have hsum : ∑ ℓ : Fin M, reconstructObs Φ d (x ℓ) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hd with h1 | h2
        · linarith
        · exact h2
      have hterm : ∀ ℓ : Fin M, reconstructObs Φ d (x ℓ) = 0 := by
        intro ℓ
        have hsq : reconstructObs Φ d (x ℓ) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ ↦ sq_nonneg _).mp hsum ℓ (Finset.mem_univ ℓ)
        exact sq_eq_zero_iff.mp hsq
      have hmul0 : (empiricalGramMatrix Φ x).mulVec d = 0 := by
        ext i
        have h_entry :
            (empiricalGramMatrix Φ x).mulVec d i =
              (1 / (M : ℝ)) * ∑ ℓ : Fin M, Φ (x ℓ) i * reconstructObs Φ d (x ℓ) := by
          simp only [Matrix.mulVec, dotProduct, empiricalGramMatrix_apply, reconstructObs_apply]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h_entry]
        have hzero : ∑ ℓ : Fin M, Φ (x ℓ) i * reconstructObs Φ d (x ℓ) = 0 :=
          Finset.sum_eq_zero fun ℓ _ ↦ by
            have hℓ : reconstructObs Φ d (x ℓ) = 0 := hterm ℓ
            rw [hℓ, mul_zero]
        rw [hzero, mul_zero, Pi.zero_apply]
      calc
        d = ((empiricalGramMatrix Φ x)⁻¹ * empiricalGramMatrix Φ x).mulVec d := by
          rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
        _ = (empiricalGramMatrix Φ x)⁻¹.mulVec ((empiricalGramMatrix Φ x).mulVec d) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [hmul0]
  · rintro rfl
    simp

/-- Pythagorean decomposition of the empirical row loss around `empiricalTransferRow Φ Ψ h x j`. -/
theorem empiricalRowLoss_eq_add_quad {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n) (p : Fin m → ℝ) :
    empiricalRowLoss Φ Ψ h x j p =
      empiricalRowLoss Φ Ψ h x j (empiricalTransferRow Φ Ψ h x j) +
        dotProduct (p - empiricalTransferRow Φ Ψ h x j)
          ((empiricalGramMatrix Φ x).mulVec (p - empiricalTransferRow Φ Ψ h x j)) := by
  let p_star := empiricalTransferRow Φ Ψ h x j
  let r : X → ℝ := fun z ↦ Ψ (h z) j - reconstructObs Φ p_star z
  let δ : X → ℝ := reconstructObs Φ (p - p_star)
  have horth : empiricalInner x r δ = 0 :=
    empiricalInner_residual_reconstructObs_eq_zero Φ Ψ h x hG j (p - p_star)
  have hquad : empiricalInner x δ δ =
      dotProduct (p - p_star) ((empiricalGramMatrix Φ x).mulVec (p - p_star)) :=
    empiricalInner_reconstructObs Φ x (p - p_star) (p - p_star)
  have hdecomp :
      empiricalRowLoss Φ Ψ h x j p =
        empiricalRowLoss Φ Ψ h x j p_star - 2 * empiricalInner x r δ + empiricalInner x δ δ := by
    simp only [empiricalRowLoss, empiricalInner, r, δ, reconstructObs_apply]
    have hpt (ℓ : Fin M) :
        dotProduct (p - p_star) (Φ (x ℓ)) =
          dotProduct p (Φ (x ℓ)) - dotProduct p_star (Φ (x ℓ)) :=
      sub_dotProduct p p_star (Φ (x ℓ))
    simp_rw [hpt]
    rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc, ← mul_sub, ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [hdecomp, horth, hquad]
  ring

/-- `empiricalTransferRow Φ Ψ h x j` minimizes `empiricalRowLoss Φ Ψ h x j`. -/
theorem isLeast_empiricalRowLoss {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n) (p : Fin m → ℝ) :
    empiricalRowLoss Φ Ψ h x j (empiricalTransferRow Φ Ψ h x j) ≤
      empiricalRowLoss Φ Ψ h x j p := by
  rw [empiricalRowLoss_eq_add_quad Φ Ψ h x hG j p]
  linarith [empiricalGramMatrix_quad_nonneg Φ x (p - empiricalTransferRow Φ Ψ h x j)]

/-- `empiricalTransferRow Φ Ψ h x j` is the unique minimizer of `empiricalRowLoss Φ Ψ h x j`. -/
theorem empiricalRowLoss_eq_iff {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n) (p : Fin m → ℝ) :
    empiricalRowLoss Φ Ψ h x j p =
      empiricalRowLoss Φ Ψ h x j (empiricalTransferRow Φ Ψ h x j) ↔
        p = empiricalTransferRow Φ Ψ h x j := by
  rw [empiricalRowLoss_eq_add_quad Φ Ψ h x hG j p, add_eq_left,
    empiricalGramMatrix_quad_eq_zero_iff Φ x hG, sub_eq_zero]

/-- In $L^2(\widehat{\mu}_M)$, `reconstructObs Φ (empiricalTransferRow Φ Ψ h x j)` is the
closest element of `dictSpan Φ` to the pulled-back observable $\psi_j \circ h$
(Proposition 2, `\label{prop:finite_data_transfer_projection}`). -/
theorem empiricalNormSq_projection_le {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n)
    {g : X → ℝ} (hg : g ∈ dictSpan Φ) :
    empiricalNormSq x
      (fun z ↦ reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z - Ψ (h z) j) ≤
      empiricalNormSq x (fun z ↦ g z - Ψ (h z) j) := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨p, rfl⟩
  have h_eq (q : Fin m → ℝ) :
      empiricalNormSq x (fun z ↦ reconstructObs Φ q z - Ψ (h z) j) =
        empiricalRowLoss Φ Ψ h x j q := by
    simp only [empiricalNormSq_eq_sum_sq, empiricalRowLoss, reconstructObs_apply]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [h_eq, h_eq]
  exact isLeast_empiricalRowLoss Φ Ψ h x hG j p

/-- Uniqueness of the empirical $L^2(\widehat{\mu}_M)$-orthogonal projection onto `dictSpan Φ`
when $G_{\Phi,M}$ is invertible: any $g \in \mathrm{dictSpan}\,\Phi$ with
$L^2(\widehat{\mu}_M)$-orthogonal residual agrees identically with
`reconstructObs Φ (empiricalTransferRow Φ Ψ h x j)`. -/
theorem empiricalProjection_unique {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (j : Fin n)
    {g : X → ℝ} (hg : g ∈ dictSpan Φ)
    (horth : ∀ w ∈ dictSpan Φ, empiricalInner x (fun z ↦ Ψ (h z) j - g z) w = 0) :
    g = reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) := by
  rcases (mem_dictSpan_iff Φ g).mp hg with ⟨p, rfl⟩
  let p_star := empiricalTransferRow Φ Ψ h x j
  have h1 := horth (reconstructObs Φ (p - p_star)) (reconstructObs_mem_dictSpan Φ (p - p_star))
  have h2 := empiricalInner_residual_reconstructObs_eq_zero Φ Ψ h x hG j (p - p_star)
  have hdiff :
      empiricalInner x (reconstructObs Φ (p - p_star)) (reconstructObs Φ (p - p_star)) = 0 := by
    have hfun :
        reconstructObs Φ (p - p_star) =
          (fun z ↦ Ψ (h z) j - reconstructObs Φ p_star z) -
            (fun z ↦ Ψ (h z) j - reconstructObs Φ p z) := by
      ext z
      simp only [reconstructObs_apply, Pi.sub_apply, sub_dotProduct]
      ring
    have heq := congrArg (fun u ↦ empiricalInner x u (reconstructObs Φ (p - p_star))) hfun
    rw [heq, empiricalInner_sub_left, h2, h1, sub_zero]
  rw [empiricalInner_reconstructObs, empiricalGramMatrix_quad_eq_zero_iff Φ x hG] at hdiff
  rw [sub_eq_zero.mp hdiff]

/-- Operator-matrix characterization in Proposition 2
(`\label{prop:finite_data_transfer_projection}`): for any observable
$v = \sum_{j=1}^n q_j \psi_j \in V_\Psi$, the observable reconstructed with coefficients
$P_{\theta,M}^\top q \in \mathbb{R}^m$ has $L^2(\widehat{\mu}_M)$-orthogonal residual from
$\mathcal{C}_h v$ against $V_\Phi$; thus $P_{\theta,M}$ is the row-coefficient matrix of
$\Pi_\Phi^{\widehat{\mu}_M} \mathcal{C}_h|_{V_\Psi} : V_\Psi \to V_\Phi$. -/
theorem empiricalTransferMatrix_mulVec_orthogonal {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (q : Fin n → ℝ)
    {g : X → ℝ} (hg : g ∈ dictSpan Φ) :
    empiricalInner x
      (fun z ↦ reconstructObs Ψ q (h z) -
        reconstructObs Φ ((empiricalTransferMatrix Φ Ψ h x)ᵀ.mulVec q) z)
      g = 0 := by
  have h_lin :
      (fun z ↦ reconstructObs Ψ q (h z) -
        reconstructObs Φ ((empiricalTransferMatrix Φ Ψ h x)ᵀ.mulVec q) z) =
        ∑ j : Fin n, q j •
          (fun z ↦ Ψ (h z) j - reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z) := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reconstructObs_apply, dotProduct,
      Matrix.mulVec_transpose, Matrix.vecMul, empiricalTransferMatrix_apply]
    have hswap :
        ∑ i : Fin m, (∑ j : Fin n, q j * empiricalTransferRow Φ Ψ h x j i) * Φ z i =
          ∑ j : Fin n, q j * ∑ i : Fin m, empiricalTransferRow Φ Ψ h x j i * Φ z i := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_lin]
  clear h_lin
  have h_sum (s : Finset (Fin n)) :
      empiricalInner x
        (∑ j ∈ s, q j •
          (fun z ↦ Ψ (h z) j - reconstructObs Φ (empiricalTransferRow Φ Ψ h x j) z))
        g = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, empiricalInner_add_left, empiricalInner_smul_left,
        empiricalInner_residual_eq_zero Φ Ψ h x hG j hg, mul_zero, zero_add]
      exact ih
  exact h_sum Finset.univ

/-- `empiricalTransferMatrix Φ Ψ h x` minimizes the full empirical CSA least-squares objective
`empiricalMeanSqLoss Φ Ψ h x` (`\label{eq:CSA_empirical_transfer}`). -/
theorem empiricalMeanSqLoss_ge {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (P : Matrix (Fin n) (Fin m) ℝ) :
    empiricalMeanSqLoss Φ Ψ h x (empiricalTransferMatrix Φ Ψ h x) ≤
      empiricalMeanSqLoss Φ Ψ h x P := by
  rw [empiricalMeanSqLoss_eq_sum_empiricalRowLoss, empiricalMeanSqLoss_eq_sum_empiricalRowLoss]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact isLeast_empiricalRowLoss Φ Ψ h x hG j (P j)

/-- `empiricalTransferMatrix Φ Ψ h x` is the unique minimizer of `empiricalMeanSqLoss Φ Ψ h x`
when $G_{\Phi,M}$ is invertible (`\label{eq:CSA_empirical_transfer}`,
`\label{prop:finite_data_transfer_projection}`). -/
theorem empiricalMeanSqLoss_eq_iff {X Y : Type*} {m n M : ℕ}
    (Φ : X → Fin m → ℝ) (Ψ : Y → Fin n → ℝ) (h : X → Y) (x : Fin M → X)
    (hG : IsUnit (empiricalGramMatrix Φ x).det) (P : Matrix (Fin n) (Fin m) ℝ) :
    empiricalMeanSqLoss Φ Ψ h x P =
      empiricalMeanSqLoss Φ Ψ h x (empiricalTransferMatrix Φ Ψ h x) ↔
        P = empiricalTransferMatrix Φ Ψ h x := by
  constructor
  · intro h_eq
    rw [empiricalMeanSqLoss_eq_sum_empiricalRowLoss,
      empiricalMeanSqLoss_eq_sum_empiricalRowLoss] at h_eq
    have h_row : ∀ j : Fin n,
        empiricalRowLoss Φ Ψ h x j (P j) =
          empiricalRowLoss Φ Ψ h x j (empiricalTransferRow Φ Ψ h x j) := by
      have h_diff :
          ∑ j : Fin n,
            (empiricalRowLoss Φ Ψ h x j (P j) -
              empiricalRowLoss Φ Ψ h x j (empiricalTransferRow Φ Ψ h x j)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact h_eq
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        sub_nonneg.mpr (isLeast_empiricalRowLoss Φ Ψ h x hG j' (P j'))).mp h_diff j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp hj
    ext j i
    have hj := (empiricalRowLoss_eq_iff Φ Ψ h x hG j (P j)).mp (h_row j)
    exact congr_fun hj i
  · rintro rfl
    rfl

end Papers.arxiv_2607_04493
