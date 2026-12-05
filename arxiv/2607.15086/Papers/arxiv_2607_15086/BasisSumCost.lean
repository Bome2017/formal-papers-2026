module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_15086.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Additive Basis-Sum Residual Decompositions and Component Wirtinger Gradients

Formalization of the additive basis-sum ansatz `u θ = ∑ l, b (θ l)`, the summand multipliers
for the discretize-then and parametrize-then $\zeta$-method residuals, the unified quadratic
residual cost expansion, and the component Wirtinger derivatives with respect to an individual
summand parameter vector.

## Main declarations

* **Additive basis-sum ansatz and summand multipliers**:
  `Papers.arxiv_2607_15086.basisSumAnsatz`,
  `Papers.arxiv_2607_15086.discrOptSumFactor₁`,
  `Papers.arxiv_2607_15086.discrOptSumFactor₁_def`,
  `Papers.arxiv_2607_15086.discrOptSumFactor₂`,
  `Papers.arxiv_2607_15086.discrOptSumFactor₂_def`,
  `Papers.arxiv_2607_15086.optDiscrSumFactor₁`,
  `Papers.arxiv_2607_15086.optDiscrSumFactor₁_def`,
  `Papers.arxiv_2607_15086.optDiscrSumFactor₂`,
  `Papers.arxiv_2607_15086.optDiscrSumFactor₂_def`.
* **Basis-sum residual decompositions**:
  `Papers.arxiv_2607_15086.discrOptResidual_basisSum_eq`,
  `Papers.arxiv_2607_15086.optDiscrResidual_basisSum_eq`.
* **Quadratic cost expansion and component Wirtinger gradients**:
  `Papers.arxiv_2607_15086.basisSumTerm`,
  `Papers.arxiv_2607_15086.basisSumCost_eq`,
  `Papers.arxiv_2607_15086.basisSumCost_eq_real`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_basisSumCost_component`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_basisSumCost_component_eq_inner`,
  `Papers.arxiv_2607_15086.wirtingerDeriv_basisSumCost_component_of_const_Q₁`.

## Source correspondence

Corresponds to Section 3.3 of `main.tex`
(`arXiv:2607.15086v1`), under standard Lean axioms:
* `\label{eq:sum}`, `\label{eq:residual_sum}`:
  `basisSumAnsatz`, `discrOptSumFactor₁`, `discrOptSumFactor₂`, `discrOptResidual_basisSum_eq`,
  `optDiscrSumFactor₁`, `optDiscrSumFactor₂`, `optDiscrResidual_basisSum_eq`.
* `\label{eq:grad_b}` and cost expansion in `\label{sec:sum}`:
  `basisSumTerm`, `basisSumCost_eq`, `basisSumCost_eq_real`,
  `wirtingerDeriv_basisSumCost_component`, `wirtingerDeriv_basisSumCost_component_eq_inner`,
  `wirtingerDeriv_basisSumCost_component_of_const_Q₁`.

## Formalization Notes

In `main.tex` (`arXiv:2607.15086v1`), the unified component
Wirtinger gradient formula in `\label{sec:sum}` keeps only the right-slot derivatives against
$Q_2(\theta_k^r, \theta^r, \cdot) b(\theta^r, \cdot)$ and omits the corresponding terms with
$Q_1(\theta_k^r, \theta^r, \cdot) b(\theta_k^r, \cdot)$ in the second argument of the inner
product. That reduced formula holds when $Q_1(\theta_k^r, \theta^r, \cdot)$ is independent of
$\theta^r$ (`wirtingerDeriv_basisSumCost_component_of_const_Q₁`), covering the discretize-then
formulation and backward Euler ($\zeta = 0$) in the parametrize-then formulation. For
parametrize-then with $\zeta > 0$, $Q_1$ depends affinely on $\theta^r$ and contributes a
nonzero gradient term; the general four-term formula over $(\alpha, \beta) \in \{0, 1\}^2$ is
`wirtingerDeriv_basisSumCost_component`.
-/

public section

namespace Papers.arxiv_2607_15086

open scoped InnerProductSpace

/-! ### Explicit Basis-Sum Residual, Cost Expansion, and Component Wirtinger Gradient -/

section BasisSum

variable {L : ℕ} {P H : Type*} [AddCommMonoid H]

/-- Additive basis-sum ansatz `u θ = ∑ l : Fin L, b (θ l)`. -/
def basisSumAnsatz (b : P → H) (θ : Fin L → P) : H := ∑ l : Fin L, b (θ l)

lemma basisSumAnsatz_def (b : P → H) (θ : Fin L → P) :
    basisSumAnsatz b θ = ∑ l : Fin L, b (θ l) := by rfl

@[simp, grind =] lemma basisSumAnsatz_apply (b : P → H) (θ : Fin L → P) :
    basisSumAnsatz b θ = ∑ l : Fin L, b (θ l) := by rfl

lemma basisSumAnsatz_zero (b : P → H) (θ : Fin 0 → P) : basisSumAnsatz b θ = 0 := by simp

end BasisSum

section SumFactors

variable {P Φ : Type*} [One Φ] [AddCommGroup Φ] [Module ℂ Φ]

/-- First discretize-then summand multiplier `Q₁(θ_k^l, θ^l) = -1 - h * ζ • φ θ_k^l t_k`. -/
noncomputable def discrOptSumFactor₁ (φ : P → ℝ → Φ) (ζ h t_k : ℝ) (θ_k _θ : P) : Φ :=
  -(1 : Φ) - ((h * ζ : ℝ) : ℂ) • φ θ_k t_k

lemma discrOptSumFactor₁_def (φ : P → ℝ → Φ) (ζ h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₁ φ ζ h t_k θ_k θ = -(1 : Φ) - ((h * ζ : ℝ) : ℂ) • φ θ_k t_k := by rfl

/-- Second discretize-then summand multiplier
`Q₂(θ_k^l, θ^l) = 1 - h * (1 - ζ) • φ θ^l (t_k + h)`. -/
noncomputable def discrOptSumFactor₂ (φ : P → ℝ → Φ) (ζ h t_k : ℝ) (_θ_k θ : P) : Φ :=
  (1 : Φ) - ((h * (1 - ζ) : ℝ) : ℂ) • φ θ (t_k + h)

lemma discrOptSumFactor₂_def (φ : P → ℝ → Φ) (ζ h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₂ φ ζ h t_k θ_k θ =
      (1 : Φ) - ((h * (1 - ζ) : ℝ) : ℂ) • φ θ (t_k + h) := by rfl

@[simp, grind =] lemma discrOptSumFactor₁_zero (φ : P → ℝ → Φ) (h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₁ φ 0 h t_k θ_k θ = -(1 : Φ) := by simp [discrOptSumFactor₁_def]

@[simp, grind =] lemma discrOptSumFactor₁_one (φ : P → ℝ → Φ) (h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₁ φ 1 h t_k θ_k θ = -(1 : Φ) - (h : ℂ) • φ θ_k t_k := by
  simp [discrOptSumFactor₁_def]

@[simp, grind =] lemma discrOptSumFactor₂_one (φ : P → ℝ → Φ) (h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₂ φ 1 h t_k θ_k θ = (1 : Φ) := by simp [discrOptSumFactor₂_def]

@[simp, grind =] lemma discrOptSumFactor₂_zero (φ : P → ℝ → Φ) (h t_k : ℝ) (θ_k θ : P) :
    discrOptSumFactor₂ φ 0 h t_k θ_k θ = (1 : Φ) - (h : ℂ) • φ θ (t_k + h) := by
  simp [discrOptSumFactor₂_def]

end SumFactors

section OptSumFactors

variable {p : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ]

/-- First parametrize-then summand multiplier
`Q₁(θ_k^l, θ^l) = ζ • (∑ j, (θ^l j - θ_k^l j) • v j - h • φ θ_k^l t_k)`. -/
noncomputable def optDiscrSumFactor₁ (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (ζ h t_k : ℝ)
    (θ_k θ : EuclideanSpace ℂ (Fin p)) : Φ :=
  (ζ : ℂ) • ((∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ_k t_k)

lemma optDiscrSumFactor₁_def (v : Fin p → Φ) (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ)
    (ζ h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₁ v φ ζ h t_k θ_k θ =
      (ζ : ℂ) • ((∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ_k t_k) := by rfl

/-- Second parametrize-then summand multiplier
`Q₂(θ_k^l, θ^l) = (1 - ζ) • (∑ j, (θ^l j - θ_k^l j) • v j - h • φ θ^l (t_k + h))`. -/
noncomputable def optDiscrSumFactor₂ (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (ζ h t_k : ℝ)
    (θ_k θ : EuclideanSpace ℂ (Fin p)) : Φ :=
  ((1 - ζ : ℝ) : ℂ) • ((∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ (t_k + h))

lemma optDiscrSumFactor₂_def (v : Fin p → Φ) (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ)
    (ζ h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₂ v φ ζ h t_k θ_k θ =
      ((1 - ζ : ℝ) : ℂ) • ((∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ (t_k + h)) := by
  rfl

@[simp, grind =] lemma optDiscrSumFactor₁_zero (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₁ v φ 0 h t_k θ_k θ = 0 := by simp [optDiscrSumFactor₁_def]

@[simp, grind =] lemma optDiscrSumFactor₁_one (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₁ v φ 1 h t_k θ_k θ =
      (∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ_k t_k := by
  simp [optDiscrSumFactor₁_def]

@[simp, grind =] lemma optDiscrSumFactor₂_one (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₂ v φ 1 h t_k θ_k θ = 0 := by simp [optDiscrSumFactor₂_def]

@[simp, grind =] lemma optDiscrSumFactor₂_zero (v : Fin p → Φ)
    (φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ) (h t_k : ℝ) (θ_k θ : EuclideanSpace ℂ (Fin p)) :
    optDiscrSumFactor₂ v φ 0 h t_k θ_k θ =
      (∑ j : Fin p, (θ j - θ_k j) • v j) - (h : ℂ) • φ θ (t_k + h) := by
  simp [optDiscrSumFactor₂_def]

end OptSumFactors

section BasisSumDecomposition

private lemma mulOp_sub_of_submodule {Φ H : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    [AddCommGroup H] [Module ℂ H] (mulOp : Φ → H → H) (S : Submodule ℂ Φ) (y : H)
    (h_add : ∀ g₁ g₂, g₁ ∈ S → g₂ ∈ S → mulOp (g₁ + g₂) y = mulOp g₁ y + mulOp g₂ y)
    (h_smul : ∀ (c : ℂ) g, g ∈ S → mulOp (c • g) y = c • mulOp g y)
    {g₁ g₂ : Φ} (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) :
    mulOp (g₁ - g₂) y = mulOp g₁ y - mulOp g₂ y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g₂, h_add g₁ ((-1 : ℂ) • g₂) hg₁ (S.smul_mem _ hg₂),
    h_smul (-1 : ℂ) g₂ hg₂, neg_one_smul, sub_eq_add_neg]

private lemma mulOp_sum_of_submodule {ι Φ H : Type*} [AddCommGroup Φ] [Module ℂ Φ]
    [AddCommGroup H] (mulOp : Φ → H → H) (S : Submodule ℂ Φ) (y : H)
    (h_zero : mulOp 0 y = 0)
    (h_add : ∀ g₁ g₂, g₁ ∈ S → g₂ ∈ S → mulOp (g₁ + g₂) y = mulOp g₁ y + mulOp g₂ y)
    (s : Finset ι) (g : ι → Φ) (hg : ∀ i ∈ s, g i ∈ S) :
    mulOp (∑ i ∈ s, g i) y = ∑ i ∈ s, mulOp (g i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h_add (g a) (∑ i ∈ s, g i) (hg a (Finset.mem_insert_self a s))
        (S.sum_mem fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Under the basis-sum ansatz and `f t (basisSumAnsatz b θ) = ∑ l, mulOp (φ (θ l) t) (b (θ l))`,
the discretize-then residual decomposes into the finite sum
`∑ l, (mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) + mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)))`. -/
theorem discrOptResidual_basisSum_eq {L : ℕ} {P Φ H : Type*}
    [One Φ] [AddCommGroup Φ] [Module ℂ Φ] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : P → H} {f : ℝ → H → H} {φ : P → ℝ → Φ} {mulOp : Φ → H → H} (S : H → Submodule ℂ Φ)
    (hS_one : ∀ ϑ, (1 : Φ) ∈ S (b ϑ) ∧ mulOp 1 (b ϑ) = b ϑ)
    (hS_add : ∀ ϑ g₁ g₂, g₁ ∈ S (b ϑ) → g₂ ∈ S (b ϑ) →
      mulOp (g₁ + g₂) (b ϑ) = mulOp g₁ (b ϑ) + mulOp g₂ (b ϑ))
    (hS_smul : ∀ ϑ (c : ℂ) g, g ∈ S (b ϑ) → mulOp (c • g) (b ϑ) = c • mulOp g (b ϑ))
    (ζ h t_k : ℝ) (θ_k θ : Fin L → P)
    (hφ₁ : ∀ l, φ (θ_k l) t_k ∈ S (b (θ_k l)))
    (hφ₂ : ∀ l, φ (θ l) (t_k + h) ∈ S (b (θ l)))
    (hf_k : f t_k (basisSumAnsatz b θ_k) = ∑ l : Fin L, mulOp (φ (θ_k l) t_k) (b (θ_k l)))
    (hf_next : f (t_k + h) (basisSumAnsatz b θ) =
      ∑ l : Fin L, mulOp (φ (θ l) (t_k + h)) (b (θ l))) :
    discrOptResidual (basisSumAnsatz b) f ζ h t_k θ_k θ =
      ∑ l : Fin L,
        (mulOp (discrOptSumFactor₁ φ ζ h t_k (θ_k l) (θ l)) (b (θ_k l)) +
         mulOp (discrOptSumFactor₂ φ ζ h t_k (θ_k l) (θ l)) (b (θ l))) := by
  rw [discrOptResidual_def, hf_k, hf_next, basisSumAnsatz_apply, basisSumAnsatz_apply]
  have h1 (l : Fin L) : mulOp (discrOptSumFactor₁ φ ζ h t_k (θ_k l) (θ l)) (b (θ_k l)) =
      -b (θ_k l) - (h * ζ) • mulOp (φ (θ_k l) t_k) (b (θ_k l)) := by
    rw [discrOptSumFactor₁_def,
      mulOp_sub_of_submodule mulOp (S (b (θ_k l))) (b (θ_k l))
        (hS_add (θ_k l)) (hS_smul (θ_k l)) (S (b (θ_k l)) |>.neg_mem (hS_one (θ_k l)).1)
        (S (b (θ_k l)) |>.smul_mem _ (hφ₁ l)),
      ← neg_one_smul ℂ (1 : Φ), hS_smul (θ_k l) (-1) 1 (hS_one (θ_k l)).1,
      (hS_one (θ_k l)).2, neg_one_smul,
      hS_smul (θ_k l) ((h * ζ : ℝ) : ℂ) (φ (θ_k l) t_k) (hφ₁ l),
      ← Complex.coe_smul]
  have h2 (l : Fin L) : mulOp (discrOptSumFactor₂ φ ζ h t_k (θ_k l) (θ l)) (b (θ l)) =
      b (θ l) - (h * (1 - ζ)) • mulOp (φ (θ l) (t_k + h)) (b (θ l)) := by
    rw [discrOptSumFactor₂_def,
      mulOp_sub_of_submodule mulOp (S (b (θ l))) (b (θ l))
        (hS_add (θ l)) (hS_smul (θ l)) (hS_one (θ l)).1
        (S (b (θ l)) |>.smul_mem _ (hφ₂ l)),
      (hS_one (θ l)).2,
      hS_smul (θ l) ((h * (1 - ζ) : ℝ) : ℂ) (φ (θ l) (t_k + h)) (hφ₂ l),
      ← Complex.coe_smul]
  simp_rw [h1, h2]
  simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  abel

private lemma fderiv_basisSumAnsatz_apply {L : ℕ} {P H : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : P → H} {θ : Fin L → P} (hb : ∀ l, DifferentiableAt ℂ b (θ l)) (δ : Fin L → P) :
    fderiv ℂ (basisSumAnsatz b) θ δ = ∑ l : Fin L, fderiv ℂ b (θ l) (δ l) := by
  have hterm : ∀ l ∈ Finset.univ, HasFDerivAt (fun ϑ : Fin L → P ↦ b (ϑ l))
      ((fderiv ℂ b (θ l)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L ↦ P) l)) θ :=
    fun l _ ↦ (hb l).hasFDerivAt.comp θ
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L ↦ P) l).hasFDerivAt
  have hfn : basisSumAnsatz b = fun ϑ : Fin L → P ↦ ∑ l : Fin L, b (ϑ l) :=
    funext (basisSumAnsatz_def b)
  rw [hfn, (HasFDerivAt.fun_sum hterm).fderiv]
  simp

private lemma mulOp_optDiscrWeight_eq {p : ℕ} {Φ H : Type*}
    [AddCommGroup Φ] [Module ℂ Φ] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : EuclideanSpace ℂ (Fin p) → H} {v : Fin p → Φ} {mulOp : Φ → H → H}
    (S : H → Submodule ℂ Φ)
    (hS_add : ∀ ϑ g₁ g₂, g₁ ∈ S (b ϑ) → g₂ ∈ S (b ϑ) →
      mulOp (g₁ + g₂) (b ϑ) = mulOp g₁ (b ϑ) + mulOp g₂ (b ϑ))
    (hS_smul : ∀ ϑ (c : ℂ) g, g ∈ S (b ϑ) → mulOp (c • g) (b ϑ) = c • mulOp g (b ϑ))
    (hderiv : ∀ ϑ (δ : EuclideanSpace ℂ (Fin p)),
      fderiv ℂ b ϑ δ = ∑ j : Fin p, δ j • mulOp (v j) (b ϑ))
    {ϑ δ : EuclideanSpace ℂ (Fin p)} {w : ℂ} {h : ℝ} {ψ : Φ}
    (hv : ∀ j, v j ∈ S (b ϑ)) (hψ : ψ ∈ S (b ϑ)) :
    mulOp (w • ((∑ j : Fin p, δ j • v j) - (h : ℂ) • ψ)) (b ϑ) =
      w • (fderiv ℂ b ϑ δ - (h : ℂ) • mulOp ψ (b ϑ)) := by
  have hzero : mulOp 0 (b ϑ) = 0 := by
    have hz := hS_smul ϑ 0 0 (S (b ϑ)).zero_mem; simpa only [zero_smul] using hz
  have hsum_mem : (∑ j : Fin p, δ j • v j) ∈ S (b ϑ) :=
    (S (b ϑ)).sum_mem fun j _ ↦ (S (b ϑ)).smul_mem _ (hv j)
  rw [hS_smul ϑ w _ (sub_mem hsum_mem ((S (b ϑ)).smul_mem _ hψ)),
    mulOp_sub_of_submodule mulOp (S (b ϑ)) (b ϑ) (hS_add ϑ) (hS_smul ϑ) hsum_mem
      ((S (b ϑ)).smul_mem _ hψ),
    mulOp_sum_of_submodule mulOp (S (b ϑ)) (b ϑ) hzero (hS_add ϑ) Finset.univ _
      fun j _ ↦ (S (b ϑ)).smul_mem _ (hv j),
    hS_smul ϑ (h : ℂ) ψ hψ, hderiv ϑ δ]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ hS_smul ϑ (δ j) (v j) (hv j)

/-- Under the basis-sum ansatz, derivative condition
`fderiv ℂ b ϑ δ = ∑ j, δ j • mulOp (v j) (b ϑ)`, and multiplier condition
`f t (basisSumAnsatz b θ) = ∑ l, mulOp (φ (θ l) t) (b (θ l))`, the parametrize-then residual
decomposes into the finite sum
`∑ l, (mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) + mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)))`. -/
theorem optDiscrResidual_basisSum_eq {L p : ℕ} {Φ H : Type*}
    [AddCommGroup Φ] [Module ℂ Φ] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : EuclideanSpace ℂ (Fin p) → H} {f : ℝ → H → H}
    {v : Fin p → Φ} {φ : EuclideanSpace ℂ (Fin p) → ℝ → Φ} {mulOp : Φ → H → H}
    (S : H → Submodule ℂ Φ)
    (hS_add : ∀ ϑ g₁ g₂, g₁ ∈ S (b ϑ) → g₂ ∈ S (b ϑ) →
      mulOp (g₁ + g₂) (b ϑ) = mulOp g₁ (b ϑ) + mulOp g₂ (b ϑ))
    (hS_smul : ∀ ϑ (c : ℂ) g, g ∈ S (b ϑ) → mulOp (c • g) (b ϑ) = c • mulOp g (b ϑ))
    (ζ h t_k : ℝ) (θ_k θ : Fin L → EuclideanSpace ℂ (Fin p))
    (hb_k : ∀ l, DifferentiableAt ℂ b (θ_k l)) (hb : ∀ l, DifferentiableAt ℂ b (θ l))
    (hderiv : ∀ ϑ (δ : EuclideanSpace ℂ (Fin p)),
      fderiv ℂ b ϑ δ = ∑ j : Fin p, δ j • mulOp (v j) (b ϑ))
    (hv₁ : ∀ l j, v j ∈ S (b (θ_k l))) (hv₂ : ∀ l j, v j ∈ S (b (θ l)))
    (hφ₁ : ∀ l, φ (θ_k l) t_k ∈ S (b (θ_k l))) (hφ₂ : ∀ l, φ (θ l) (t_k + h) ∈ S (b (θ l)))
    (hf_k : f t_k (basisSumAnsatz b θ_k) = ∑ l : Fin L, mulOp (φ (θ_k l) t_k) (b (θ_k l)))
    (hf_next : f (t_k + h) (basisSumAnsatz b θ) =
      ∑ l : Fin L, mulOp (φ (θ l) (t_k + h)) (b (θ l))) :
    optDiscrResidual (𝕜 := ℂ) (basisSumAnsatz b) f ζ h t_k θ_k θ =
      ∑ l : Fin L,
        (mulOp (optDiscrSumFactor₁ v φ ζ h t_k (θ_k l) (θ l)) (b (θ_k l)) +
         mulOp (optDiscrSumFactor₂ v φ ζ h t_k (θ_k l) (θ l)) (b (θ l))) := by
  have h1 (l : Fin L) :
      mulOp (optDiscrSumFactor₁ v φ ζ h t_k (θ_k l) (θ l)) (b (θ_k l)) =
        (ζ : ℂ) • (fderiv ℂ b (θ_k l) (θ l - θ_k l) -
          (h : ℂ) • mulOp (φ (θ_k l) t_k) (b (θ_k l))) := by
    rw [optDiscrSumFactor₁_def]
    exact mulOp_optDiscrWeight_eq (δ := θ l - θ_k l) (w := (ζ : ℂ))
      S hS_add hS_smul hderiv (hv₁ l) (hφ₁ l)
  have h2 (l : Fin L) :
      mulOp (optDiscrSumFactor₂ v φ ζ h t_k (θ_k l) (θ l)) (b (θ l)) =
        ((1 - ζ : ℝ) : ℂ) • (fderiv ℂ b (θ l) (θ l - θ_k l) -
          (h : ℂ) • mulOp (φ (θ l) (t_k + h)) (b (θ l))) := by
    rw [optDiscrSumFactor₂_def]
    exact mulOp_optDiscrWeight_eq (δ := θ l - θ_k l) (w := ((1 - ζ : ℝ) : ℂ))
      S hS_add hS_smul hderiv (hv₂ l) (hφ₂ l)
  have hcomm (c : ℂ) (x : H) : (h : ℂ) • c • x = c • (h : ℂ) • x := smul_comm _ _ _
  rw [optDiscrResidual_def]
  simp only [add_apply, smul_apply, fderiv_basisSumAnsatz_apply hb_k,
    fderiv_basisSumAnsatz_apply hb, Pi.sub_apply, hf_k, hf_next, Complex.coe_algebraMap]
  simp_rw [h1, h2]
  simp only [smul_sub, smul_add, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [hcomm]
  abel

end BasisSumDecomposition

section BasisSumCost

variable {L : ℕ} {P Φ H : Type*}

/-- Branch term of an additive basis-sum residual: index `0` gives
`mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l))` and index `1` gives `mulOp (Q₂ (θ_k l) (θ l)) (b (θ l))`. -/
def basisSumTerm (Q₁ Q₂ : P → P → Φ) (mulOp : Φ → H → H)
    (b : P → H) (θ_k θ : Fin L → P) (l : Fin L) (α : Fin 2) : H :=
  if α = 0 then mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) else mulOp (Q₂ (θ_k l) (θ l)) (b (θ l))

lemma basisSumTerm_def (Q₁ Q₂ : P → P → Φ) (mulOp : Φ → H → H)
    (b : P → H) (θ_k θ : Fin L → P) (l : Fin L) (α : Fin 2) :
    basisSumTerm Q₁ Q₂ mulOp b θ_k θ l α =
      if α = 0 then mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l))
      else mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)) := by rfl

@[simp, grind =] lemma basisSumTerm_zero (Q₁ Q₂ : P → P → Φ) (mulOp : Φ → H → H)
    (b : P → H) (θ_k θ : Fin L → P) (l : Fin L) :
    basisSumTerm Q₁ Q₂ mulOp b θ_k θ l 0 = mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) := by rfl

@[simp, grind =] lemma basisSumTerm_one (Q₁ Q₂ : P → P → Φ) (mulOp : Φ → H → H)
    (b : P → H) (θ_k θ : Fin L → P) (l : Fin L) :
    basisSumTerm Q₁ Q₂ mulOp b θ_k θ l 1 = mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)) := by rfl

section CostExpansion

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unified quadratic cost expansion for any basis-sum residual
`r θ = ∑ l, (mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) + mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)))`. -/
theorem basisSumCost_eq {r : (Fin L → P) → H} {Q₁ Q₂ : P → P → Φ}
    {mulOp : Φ → H → H} {b : P → H} {θ_k θ : Fin L → P}
    (hr : r θ = ∑ l : Fin L,
      (mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) + mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)))) :
    (residualCost r θ : ℂ) =
      ∑ l' : Fin L, ∑ l : Fin L, ∑ α : Fin 2, ∑ β : Fin 2,
        ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k θ l' α,
          basisSumTerm Q₁ Q₂ mulOp b θ_k θ l β⟫_ℂ := by
  have hsum : r θ = ∑ l : Fin L, ∑ α : Fin 2, basisSumTerm Q₁ Q₂ mulOp b θ_k θ l α := by
    rw [hr]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Fin.sum_univ_two]
  have hnorm : (‖r θ‖ : ℂ) ^ 2 = ⟪r θ, r θ⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (r θ)).symm
  rw [residualCost_apply, Complex.ofReal_pow, hnorm, hsum]
  simp_rw [sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

lemma basisSumCost_eq_real {r : (Fin L → P) → H} {Q₁ Q₂ : P → P → Φ}
    {mulOp : Φ → H → H} {b : P → H} {θ_k θ : Fin L → P}
    (hr : r θ = ∑ l : Fin L,
      (mulOp (Q₁ (θ_k l) (θ l)) (b (θ_k l)) + mulOp (Q₂ (θ_k l) (θ l)) (b (θ l)))) :
    residualCost r θ =
      ∑ l' : Fin L, ∑ l : Fin L, ∑ α : Fin 2, ∑ β : Fin 2,
        (⟪basisSumTerm Q₁ Q₂ mulOp b θ_k θ l' α,
          basisSumTerm Q₁ Q₂ mulOp b θ_k θ l β⟫_ℂ).re := by
  have h := congrArg Complex.re (basisSumCost_eq hr)
  simpa only [Complex.ofReal_re, Complex.re_sum] using h

end CostExpansion

section ComponentGradient

variable [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma basisSumTerm_update_differentiableAt
    {Q₁ Q₂ : P → P → Φ} {mulOp : Φ → H → H} {b : P → H} {θ_k θ : Fin L → P} {rIdx : Fin L}
    (h₁ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) (θ rIdx))
    (h₂ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)) (θ rIdx))
    (l : Fin L) (α : Fin 2) :
    DifferentiableAt ℂ
      (fun ϑ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l α) (θ rIdx) := by
  by_cases hl : l = rIdx
  · subst hl; fin_cases α
    · simpa [basisSumTerm_zero] using h₁
    · simpa [basisSumTerm_one] using h₂
  · have hconst : (fun ϑ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l α) =
        fun _ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k θ l α := by
      ext ϑ; simp [basisSumTerm_def, Function.update_of_ne hl]
    rw [hconst]; exact differentiableAt_const _

/-- Component Wirtinger derivative of the squared basis-sum residual cost with respect to
`θ rIdx`, expressed as the sum over `l' : Fin L` and `α, β : Fin 2` of the pairwise
inner-product Wirtinger derivatives. -/
theorem wirtingerDeriv_basisSumCost_component
    {r : (Fin L → P) → H} {Q₁ Q₂ : P → P → Φ} {mulOp : Φ → H → H} {b : P → H}
    {θ_k θ : Fin L → P} (rIdx : Fin L)
    (hr : ∀ ϑ, r (Function.update θ rIdx ϑ) =
      ∑ l : Fin L,
        (mulOp (Q₁ (θ_k l) (Function.update θ rIdx ϑ l)) (b (θ_k l)) +
         mulOp (Q₂ (θ_k l) (Function.update θ rIdx ϑ l)) (b (Function.update θ rIdx ϑ l))))
    (h₁ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) (θ rIdx))
    (h₂ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)) (θ rIdx)) (v : P) :
    TauCeti.wirtingerDeriv
      (fun ϑ ↦ (residualCost r (Function.update θ rIdx ϑ) : ℂ)) (θ rIdx) v =
      ∑ l' : Fin L, ∑ α : Fin 2, ∑ β : Fin 2,
        TauCeti.wirtingerDeriv
          (fun ϑ ↦
            ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l' α,
              basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx β⟫_ℂ)
          (θ rIdx) v := by
  let s : P → H := fun ϑ ↦ r (Function.update θ rIdx ϑ)
  have hs_eq : ∀ ϑ, s ϑ = ∑ l : Fin L, ∑ α : Fin 2,
      basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l α := fun ϑ ↦ by
    simp only [s, hr ϑ]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Fin.sum_univ_two]
  have hs_diff : DifferentiableAt ℂ s (θ rIdx) := by
    rw [show s = fun ϑ ↦ ∑ l : Fin L, ∑ α : Fin 2,
        basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l α from funext hs_eq]
    exact DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_sum fun α _ ↦
      basisSumTerm_update_differentiableAt h₁ h₂ l α
  have hs_deriv :
      fderiv ℂ s (θ rIdx) v = ∑ β : Fin 2,
        fderiv ℂ (fun ϑ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx β)
          (θ rIdx) v := by
    have hfun : s = fun ϑ ↦
        (∑ β : Fin 2, basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx β) +
          ∑ l ∈ Finset.univ.erase rIdx, ∑ α : Fin 2,
            basisSumTerm Q₁ Q₂ mulOp b θ_k θ l α := by
      ext ϑ
      rw [hs_eq ϑ, ← Finset.add_sum_erase _ _ (Finset.mem_univ rIdx)]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      simp [basisSumTerm_def, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    have hfsum := fderiv_fun_sum (𝕜 := ℂ) (x := θ rIdx)
      fun β (_ : β ∈ Finset.univ) ↦ basisSumTerm_update_differentiableAt h₁ h₂ rIdx β
    rw [hfun, fderiv_add_const, hfsum]; simp
  have hrhs (l' : Fin L) (α β : Fin 2) :
      TauCeti.wirtingerDeriv
        (fun ϑ ↦
          ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l' α,
            basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx β⟫_ℂ)
        (θ rIdx) v =
        ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k θ l' α,
          fderiv ℂ (fun ϑ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx β)
            (θ rIdx) v⟫_ℂ := by
    simpa [Function.update_eq_self] using wirtingerDeriv_inner_of_differentiableAt
      (basisSumTerm_update_differentiableAt h₁ h₂ l' α)
      (basisSumTerm_update_differentiableAt h₁ h₂ rIdx β) v
  simp_rw [hrhs, residualCost_apply, Complex.ofReal_pow]
  have heq_s : (fun ϑ ↦ (‖r (Function.update θ rIdx ϑ)‖ : ℂ) ^ 2) =
      fun ϑ ↦ (‖s ϑ‖ : ℂ) ^ 2 := rfl
  rw [heq_s, wirtingerDeriv_norm_sq_of_differentiableAt hs_diff v, hs_eq (θ rIdx), hs_deriv]
  simp only [Function.update_eq_self, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Inner-product evaluation form of `wirtingerDeriv_basisSumCost_component`. -/
theorem wirtingerDeriv_basisSumCost_component_eq_inner
    {r : (Fin L → P) → H} {Q₁ Q₂ : P → P → Φ} {mulOp : Φ → H → H} {b : P → H}
    {θ_k θ : Fin L → P} (rIdx : Fin L)
    (hr : ∀ ϑ, r (Function.update θ rIdx ϑ) =
      ∑ l : Fin L,
        (mulOp (Q₁ (θ_k l) (Function.update θ rIdx ϑ l)) (b (θ_k l)) +
         mulOp (Q₂ (θ_k l) (Function.update θ rIdx ϑ l)) (b (Function.update θ rIdx ϑ l))))
    (h₁ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) (θ rIdx))
    (h₂ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)) (θ rIdx)) (v : P) :
    TauCeti.wirtingerDeriv
      (fun ϑ ↦ (residualCost r (Function.update θ rIdx ϑ) : ℂ)) (θ rIdx) v =
      ∑ l' : Fin L, ∑ α : Fin 2,
        (⟪basisSumTerm Q₁ Q₂ mulOp b θ_k θ l' α,
            fderiv ℂ (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) (θ rIdx) v⟫_ℂ +
         ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k θ l' α,
            fderiv ℂ (fun ϑ ↦ mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)) (θ rIdx) v⟫_ℂ) := by
  rw [wirtingerDeriv_basisSumCost_component rIdx hr h₁ h₂ v]
  refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fin.sum_univ_two,
    wirtingerDeriv_inner_of_differentiableAt (basisSumTerm_update_differentiableAt h₁ h₂ l' α)
      (basisSumTerm_update_differentiableAt h₁ h₂ rIdx 0) v,
    wirtingerDeriv_inner_of_differentiableAt (basisSumTerm_update_differentiableAt h₁ h₂ l' α)
      (basisSumTerm_update_differentiableAt h₁ h₂ rIdx 1) v]
  simp [Function.update_eq_self]

/-- When `Q₁ (θ_k rIdx)` is independent of `θ rIdx`, the `β = 0` derivatives vanish and the
component Wirtinger gradient reduces to the two right-slot `Q₂` terms. -/
theorem wirtingerDeriv_basisSumCost_component_of_const_Q₁
    {r : (Fin L → P) → H} {Q₁ Q₂ : P → P → Φ} {mulOp : Φ → H → H} {b : P → H}
    {θ_k θ : Fin L → P} (rIdx : Fin L)
    (hr : ∀ ϑ, r (Function.update θ rIdx ϑ) =
      ∑ l : Fin L,
        (mulOp (Q₁ (θ_k l) (Function.update θ rIdx ϑ l)) (b (θ_k l)) +
         mulOp (Q₂ (θ_k l) (Function.update θ rIdx ϑ l)) (b (Function.update θ rIdx ϑ l))))
    (hQ₁ : ∀ ϑ, Q₁ (θ_k rIdx) ϑ = Q₁ (θ_k rIdx) (θ rIdx))
    (h₂ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)) (θ rIdx)) (v : P) :
    TauCeti.wirtingerDeriv
      (fun ϑ ↦ (residualCost r (Function.update θ rIdx ϑ) : ℂ)) (θ rIdx) v =
      ∑ l' : Fin L,
        (TauCeti.wirtingerDeriv
          (fun ϑ ↦
            ⟪mulOp (Q₁ (θ_k l') (Function.update θ rIdx ϑ l')) (b (θ_k l')),
              mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)⟫_ℂ)
          (θ rIdx) v +
         TauCeti.wirtingerDeriv
          (fun ϑ ↦
            ⟪mulOp (Q₂ (θ_k l') (Function.update θ rIdx ϑ l')) (b (Function.update θ rIdx ϑ l')),
              mulOp (Q₂ (θ_k rIdx) ϑ) (b ϑ)⟫_ℂ)
          (θ rIdx) v) := by
  have hc : (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) =
      fun _ ↦ mulOp (Q₁ (θ_k rIdx) (θ rIdx)) (b (θ_k rIdx)) := funext fun ϑ ↦ by rw [hQ₁ ϑ]
  have h₁ : DifferentiableAt ℂ (fun ϑ ↦ mulOp (Q₁ (θ_k rIdx) ϑ) (b (θ_k rIdx))) (θ rIdx) := by
    rw [hc]; exact differentiableAt_const _
  rw [wirtingerDeriv_basisSumCost_component rIdx hr h₁ h₂ v]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  have hβ0 (α : Fin 2) :
      TauCeti.wirtingerDeriv
        (fun ϑ ↦
          ⟪basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) l' α,
            basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx 0⟫_ℂ)
        (θ rIdx) v = 0 := by
    rw [wirtingerDeriv_inner_of_differentiableAt
      (basisSumTerm_update_differentiableAt h₁ h₂ l' α)
      (basisSumTerm_update_differentiableAt h₁ h₂ rIdx 0) v]
    have h0eq : (fun ϑ ↦ basisSumTerm Q₁ Q₂ mulOp b θ_k (Function.update θ rIdx ϑ) rIdx 0) =
        fun _ ↦ mulOp (Q₁ (θ_k rIdx) (θ rIdx)) (b (θ_k rIdx)) := by
      ext ϑ; simp [basisSumTerm_zero, hQ₁ ϑ]
    rw [h0eq]; simp
  rw [Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two, hβ0 0, hβ0 1, zero_add, basisSumTerm_zero, basisSumTerm_one,
    Function.update_self]

end ComponentGradient

end BasisSumCost

end Papers.arxiv_2607_15086
