module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.Defs
public import PaperLib.Optimization.Combinatorial.SubmodularObjectives
public import PaperLib.Statistics.GaussianProcess.Kernel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.Combinatorial.LovaszFractional
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Image Segmentation and Semi-Supervised Clustering Applications

Formalization of the offline and online adversarial semi-supervised image segmentation and
clustering minimax problems from Farzin–Pun–Braun–Summers–Shames (`arXiv:2601.21243v5`),
verifying `IsSubmodularConcave`, `IsLipschitzInSecond`, and compactness/convexity/nonemptiness of
the budget constraint under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `advBudgetBall`: budget ball $\mathcal{Y}_\rho = \{ y \in [0, 1]^q : \sum_j y_j \le \rho \}$.
* `segWeight`, `advSegObjective`: Gaussian similarity weights and adversarial segmentation
  objective, with `isSubmodularConcave_advSegObjective`, `isLipschitzInSecond_advSegObjective`,
  online sequence theorems, and a concrete parameter witness ($\lambda=5,\sigma_I=20,\sigma_x=1$).
* `isSubmodular_logDetSetFn`: submodularity of `Optimization.logDetSetFn K` for positive definite
  real `K` via Koteljanskii's inequality `Matrix.PosSemidef.det_mul_det_fromBlocks_le`.
* `gpMutualInfo`, `rbfKernelMatrix`, `rbfKernelMatrix_posDef`, `clusterNomProb`,
  `clusterFlipProb`, `advClusterObjective`, `advClusterProbObjective`: Gaussian-process mutual
  information, RBF kernel matrix (`ProbabilityTheory.gaussianRBFKernel`) with general-$p$ strict
  positive definiteness, and adversarial clustering objective with submodularity-concavity,
  $y$-Lipschitzness, online variants, and a non-diagonal RBF witness ($p=3, q=2, \sigma^2=0.05$).

## Source correspondence

* `mm_subm_conc.tex`:
  * `\label{sec:offex2}`, `\label{app:offex2}`: `advBudgetBall`, `segWeight`, `advSegObjective`,
    `isSubmodularConcave_advSegObjective`, `isLipschitzInSecond_advSegObjective`,
    `exists_advSegObjective_witness`.
  * `\label{sec:onex2}`, `\label{app:onex2}`: `isSubmodularConcave_advSegObjective_online`,
    `isLipschitzInSecond_advSegObjective_online`.
  * `\label{sec:offex1}`, `\label{eq:fAy}`: `isSubmodular_logDetSetFn`,
    `gpMutualInfo`, `isSubmodular_gpMutualInfo`, `rbfKernelMatrix`, `rbfKernelMatrix_posDef`,
    `clusterNomProb`, `clusterFlipProb`, `advClusterObjective`, `advClusterProbObjective`,
    `isSubmodularConcave_advClusterObjective`, `isLipschitzInSecond_advClusterObjective`,
    `exists_advClusterObjective_witness`.
  * `\label{sec:onex1}`: `isSubmodularConcave_advClusterObjective_online`,
    `isLipschitzInSecond_advClusterObjective_online`.
-/

public section

open Set
open scoped BigOperators NNReal Matrix

namespace Papers.arxiv_2601_21243

/-! ### Private modularity, affinity, and Cauchy–Schwarz helpers -/

section Helpers

private lemma ite_mem_union_add_inter {E : Type*} [DecidableEq E]
    (s : E) (a b : ℝ) (A B : Finset E) :
    (if s ∈ A ∪ B then a else b) + (if s ∈ A ∩ B then a else b) =
      (if s ∈ A then a else b) + (if s ∈ B then a else b) := by
  by_cases hsA : s ∈ A <;> by_cases hsB : s ∈ B <;> simp [hsA, hsB, add_comm]

private lemma isSubmodular_ite_mem {E : Type*} [DecidableEq E] (s : E) (a b : ℝ) :
    TauCeti.IsSubmodular (fun A : Finset E ↦ if s ∈ A then a else b) := by
  rw [TauCeti.isSubmodular_def]; intro A B; exact (ite_mem_union_add_inter s a b A B).le

private lemma isSubmodular_finset_sum_fun {E ι : Type*} [DecidableEq E] (s : Finset ι)
    {f : ι → Finset E → ℝ} (hf : ∀ j ∈ s, TauCeti.IsSubmodular (f j)) :
    TauCeti.IsSubmodular (fun A ↦ ∑ j ∈ s, f j A) := by
  rw [TauCeti.isSubmodular_def]; intro A B; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ (hf j hj).apply A B

private lemma isSubmodular_neg_sum_union {E : Type*} [DecidableEq E] (U : Finset E) (g : E → ℝ) :
    TauCeti.IsSubmodular (fun A : Finset E ↦ -∑ k ∈ A ∪ U, g k) := by
  rw [TauCeti.isSubmodular_def]; intro A B; let W := A ∪ B ∪ U
  have hsum : ∀ T : Finset E, T ⊆ W → -∑ k ∈ T, g k = ∑ k ∈ W, if k ∈ T then -g k else 0 :=
    fun T hT ↦ by
      symm; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_neg_distrib]
  rw [hsum _ Finset.Subset.rfl,
    hsum _ (Finset.union_subset_union_left (Finset.inter_subset_left.trans
      Finset.subset_union_left)),
    hsum _ (Finset.union_subset_union_left Finset.subset_union_left),
    hsum _ (Finset.union_subset_union_left Finset.subset_union_right)]
  simp only [← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hkU : k ∈ U <;> by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;>
    simp [W, hkU, hkA, hkB, add_comm]

private lemma isSubmodular_neg_sum_compl_union {E : Type*} [Fintype E] [DecidableEq E]
    (U : Finset E) (g : E → ℝ) :
    TauCeti.IsSubmodular (fun A : Finset E ↦ -∑ k ∈ Aᶜ ∪ U, g k) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have h := (isSubmodular_neg_sum_union U g).apply Aᶜ Bᶜ
  rw [← Finset.compl_inter, ← Finset.compl_union, add_comm (-∑ k ∈ (A ∩ B)ᶜ ∪ U, g k)] at h
  simpa [add_comm] using h

private lemma concaveOn_univ_affine {m : ℕ} (c : ℝ) (w : Fin m → ℝ) :
    ConcaveOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin m) ↦ c + ∑ j : Fin m, w j * y j) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin m, w j * (a * y₁ j + b * y₂ j) =
      a * (∑ j : Fin m, w j * y₁ j) + b * (∑ j : Fin m, w j * y₂ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  calc a * (c + ∑ j : Fin m, w j * y₁ j) + b * (c + ∑ j : Fin m, w j * y₂ j)
      = (a + b) * c + (a * ∑ j : Fin m, w j * y₁ j + b * ∑ j : Fin m, w j * y₂ j) := by ring
    _ ≤ c + (a * ∑ j : Fin m, w j * y₁ j + b * ∑ j : Fin m, w j * y₂ j) := by
        rw [hab, one_mul]

private lemma abs_sum_mul_sub_le {m : ℕ} (w : Fin m → ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    |∑ j : Fin m, w j * (y₁ j - y₂ j)| ≤ Real.sqrt (∑ j : Fin m, w j ^ 2) * dist y₁ y₂ := by
  calc |∑ j : Fin m, w j * (y₁ j - y₂ j)|
      ≤ ∑ j : Fin m, |w j| * |y₁ j - y₂ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ Real.sqrt (∑ j : Fin m, |w j| ^ 2) * Real.sqrt (∑ j : Fin m, |y₁ j - y₂ j| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ |w j|) (fun j ↦ |y₁ j - y₂ j|)
    _ = Real.sqrt (∑ j : Fin m, w j ^ 2) * dist y₁ y₂ := by
        simp only [sq_abs]; congr 1
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (y₁ - y₂)), EuclideanSpace.real_norm_sq_eq]
        rfl

end Helpers

/-! ### Adversarial trust/budget constraint set -/

section BudgetBall

/-- Adversarial trust-weight / attack-budget ball
$\mathcal{Y}_\rho = \{ y \in [0, 1]^q : \sum_{j=1}^q y_j \le \rho \}$. -/
def advBudgetBall (q : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  {y | (∀ j : Fin q, y j ∈ Icc (0 : ℝ) 1) ∧ ∑ j : Fin q, y j ≤ ρ}

theorem advBudgetBall_def (q : ℕ) (ρ : ℝ) :
    advBudgetBall q ρ = {y : EuclideanSpace ℝ (Fin q) |
      (∀ j : Fin q, y j ∈ Icc (0 : ℝ) 1) ∧ ∑ j : Fin q, y j ≤ ρ} := (rfl)

theorem mem_advBudgetBall_iff {q : ℕ} {ρ : ℝ} {y : EuclideanSpace ℝ (Fin q)} :
    y ∈ advBudgetBall q ρ ↔ (∀ j : Fin q, y j ∈ Icc (0 : ℝ) 1) ∧ ∑ j : Fin q, y j ≤ ρ :=
  Iff.rfl

theorem advBudgetBall_subset_unitHypercube (q : ℕ) (ρ : ℝ) :
    advBudgetBall q ρ ⊆ unitHypercube q := fun _ hy ↦ mem_unitHypercube_iff.mpr hy.1

theorem zero_mem_advBudgetBall {q : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ advBudgetBall q ρ :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hρ⟩

theorem nonempty_advBudgetBall {q : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (advBudgetBall q ρ).Nonempty := ⟨0, zero_mem_advBudgetBall hρ⟩

theorem isClosed_advBudgetBall (q : ℕ) (ρ : ℝ) : IsClosed (advBudgetBall q ρ) := by
  have heq : advBudgetBall q ρ =
      unitHypercube q ∩ (fun y : EuclideanSpace ℝ (Fin q) ↦ ∑ j : Fin q, y j) ⁻¹' Iic ρ := by
    ext y; simp [mem_advBudgetBall_iff, mem_unitHypercube_iff]
  rw [heq]; refine (isClosed_unitHypercube q).inter (isClosed_Iic.preimage ?_)
  suffices h : ∀ s : Finset (Fin q), Continuous (fun y : EuclideanSpace ℝ (Fin q) ↦ ∑ j ∈ s, y j)
    from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) a).add ih

theorem isComplete_advBudgetBall (q : ℕ) (ρ : ℝ) : IsComplete (advBudgetBall q ρ) :=
  (isClosed_advBudgetBall q ρ).isComplete

theorem isCompact_advBudgetBall (q : ℕ) (ρ : ℝ) : IsCompact (advBudgetBall q ρ) :=
  (isCompact_unitHypercube q).of_isClosed_subset
    (isClosed_advBudgetBall q ρ) (advBudgetBall_subset_unitHypercube q ρ)

theorem convex_advBudgetBall (q : ℕ) (ρ : ℝ) : Convex ℝ (advBudgetBall q ρ) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab; refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_Icc (0 : ℝ) 1 (hy₁.1 j) (hy₂.1 j) ha hb hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ j : Fin q, y₁ j + b * ∑ j : Fin q, y₂ j ≤ a * ρ + b * ρ :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁.2 ha) (mul_le_mul_of_nonneg_left hy₂.2 hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]

end BudgetBall

/-! ### Application 1: Adversarial semi-supervised image segmentation -/

section ImageSegmentation

/-- Gaussian intensity-spatial similarity weight
$d(i, j) = \exp\bigl(-(I_i - I_j)^2 / (2\sigma_I^2) - \|x_i - x_j\|^2 / (2\sigma_x^2)\bigr)$. -/
noncomputable def segWeight {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i j : V) : ℝ :=
  Real.exp (-(intensity i - intensity j) ^ 2 / (2 * (σI : ℝ) ^ 2) -
    ‖pos i - pos j‖ ^ 2 / (2 * (σx : ℝ) ^ 2))

theorem segWeight_def {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) :
    segWeight intensity pos σI σx = fun i j ↦ Real.exp
      (-(intensity i - intensity j) ^ 2 / (2 * (σI : ℝ) ^ 2) -
        ‖pos i - pos j‖ ^ 2 / (2 * (σx : ℝ) ^ 2)) :=
  (rfl)

theorem segWeight_apply {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i j : V) :
    segWeight intensity pos σI σx i j = Real.exp
      (-(intensity i - intensity j) ^ 2 / (2 * (σI : ℝ) ^ 2) -
        ‖pos i - pos j‖ ^ 2 / (2 * (σx : ℝ) ^ 2)) :=
  (rfl)

theorem segWeight_pos {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i j : V) :
    0 < segWeight intensity pos σI σx i j := by rw [segWeight_apply]; exact Real.exp_pos _

theorem segWeight_nonneg {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i j : V) :
    0 ≤ segWeight intensity pos σI σx i j := (segWeight_pos intensity pos σI σx i j).le

theorem segWeight_symm {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i j : V) :
    segWeight intensity pos σI σx i j = segWeight intensity pos σI σx j i := by
  simp only [segWeight_apply, norm_sub_rev]; congr 1; ring

@[simp]
theorem segWeight_self {V : Type*} (intensity : V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) (σI σx : {σ : ℝ // 0 < σ}) (i : V) :
    segWeight intensity pos σI σx i i = 1 := by simp [segWeight_apply]

/-- Adversarial semi-supervised image segmentation objective:
$f(A, y) = d(A, V \setminus A) + \lambda \sum_{j=1}^q y_j |\mathbf{1}_A(s_j) - \ell_j|$. -/
noncomputable def advSegObjective {n q : ℕ} (d : Fin n → Fin n → ℝ)
    (seeds : Fin q → Fin n) (label : Fin q → Bool) (lam : ℝ)
    (A : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ Aᶜ, d i j) + lam * ∑ j : Fin q,
    y j * |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)|

theorem advSegObjective_def {n q : ℕ} (d : Fin n → Fin n → ℝ)
    (seeds : Fin q → Fin n) (label : Fin q → Bool) (lam : ℝ)
    (A : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin q)) :
    advSegObjective d seeds label lam A y = (∑ i ∈ A, ∑ j ∈ Aᶜ, d i j) + lam * ∑ j : Fin q,
      y j * |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)| := (rfl)

/-- For nonnegative pixel-graph edge weights `d`, `advSegObjective` is submodular-concave
on `2^{[n]} × ℝ^q`. -/
theorem isSubmodularConcave_advSegObjective {n q : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : ∀ i j, 0 ≤ d i j) (seeds : Fin q → Fin n) (label : Fin q → Bool) (lam : ℝ) :
    IsSubmodularConcave (advSegObjective d seeds label lam) := by
  rw [isSubmodularConcave_iff]; refine ⟨fun y ↦ ?_, fun A ↦ ?_⟩
  · have hcut := Optimization.isSubmodular_directedCut (E := Fin n) hd
    have hpen : TauCeti.IsSubmodular (fun A : Finset (Fin n) ↦ ∑ j : Fin q, (lam * y j) *
        |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)|) := by
      refine isSubmodular_finset_sum_fun (Finset.univ : Finset (Fin q)) fun j _ ↦ ?_
      have heq : (fun A : Finset (Fin n) ↦ (lam * y j) *
            |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)|) =
          fun A ↦ if seeds j ∈ A then (lam * y j) * |(1 : ℝ) - (if label j then 1 else 0)|
            else (lam * y j) * |(0 : ℝ) - (if label j then 1 else 0)| := by
        ext A; by_cases hmem : seeds j ∈ A <;> simp [hmem]
      rw [heq]; exact isSubmodular_ite_mem (seeds j) _ _
    rw [show (fun A : Finset (Fin n) ↦ advSegObjective d seeds label lam A y) =
        fun A ↦ (∑ i ∈ A, ∑ j ∈ Aᶜ, d i j) + ∑ j : Fin q, (lam * y j) *
          |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)| from by
      ext A; simp [advSegObjective_def, Finset.mul_sum, mul_assoc]]
    exact hcut.add hpen
  · rw [show (fun y : EuclideanSpace ℝ (Fin q) ↦ advSegObjective d seeds label lam A y) =
        fun y ↦ (∑ i ∈ A, ∑ j ∈ Aᶜ, d i j) + ∑ j : Fin q,
          (lam * |(if seeds j ∈ A then (1 : ℝ) else 0) -
            (if label j then (1 : ℝ) else 0)|) * y j from by
      ext y; simp only [advSegObjective_def, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact concaveOn_univ_affine _ _

/-- For `0 ≤ lam`, `advSegObjective` is uniformly `(lam * √q)`-Lipschitz in `y`. -/
theorem isLipschitzInSecond_advSegObjective {n q : ℕ} (d : Fin n → Fin n → ℝ)
    (seeds : Fin q → Fin n) (label : Fin q → Bool) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLipschitzInSecond (advSegObjective d seeds label lam)
      ⟨lam * Real.sqrt q, by positivity⟩ := by
  refine isLipschitzInSecond_iff.mpr fun A ↦ lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
  let δ : Fin q → ℝ := fun j ↦
    |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)|
  let w : Fin q → ℝ := fun j ↦ lam * δ j
  have hdiff : advSegObjective d seeds label lam A y₁ - advSegObjective d seeds label lam A y₂ =
      ∑ j : Fin q, w j * (y₁ j - y₂ j) := by
    simp only [advSegObjective_def]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [w, δ]; ring
  have hw_sq : ∀ j : Fin q, w j ^ 2 ≤ lam ^ 2 := fun j ↦ by
    have h0 : 0 ≤ δ j := abs_nonneg _
    have h1 : δ j ≤ 1 := by
      dsimp only [δ]; by_cases hs : seeds j ∈ A <;> cases label j <;> norm_num [hs]
    have h2 : δ j ^ 2 ≤ 1 := by nlinarith
    calc w j ^ 2 = lam ^ 2 * δ j ^ 2 := by simp only [w]; ring
      _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg lam)
      _ = lam ^ 2 := mul_one _
  have hsqrt_le : Real.sqrt (∑ j : Fin q, w j ^ 2) ≤ lam * Real.sqrt q := by
    calc Real.sqrt (∑ j : Fin q, w j ^ 2)
        ≤ Real.sqrt (∑ _j : Fin q, lam ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ hw_sq j)
      _ = Real.sqrt (lam ^ 2 * (q : ℝ)) := by simp [mul_comm]
      _ = Real.sqrt (lam ^ 2) * Real.sqrt q := Real.sqrt_mul (sq_nonneg lam) q
      _ = lam * Real.sqrt q := by rw [Real.sqrt_sq hlam]
  rw [Real.dist_eq, hdiff]
  exact (abs_sum_mul_sub_le w y₁ y₂).trans (mul_le_mul_of_nonneg_right hsqrt_le dist_nonneg)

/-- Online adversarial image segmentation:
every stage `k ↦ (d k, seeds k, label k)` with nonnegative weights is submodular-concave. -/
theorem isSubmodularConcave_advSegObjective_online {n q : ℕ}
    (d : ℕ → Fin n → Fin n → ℝ) (hd : ∀ k i j, 0 ≤ d k i j)
    (seeds : ℕ → Fin q → Fin n) (label : ℕ → Fin q → Bool) (lam : ℝ) (k : ℕ) :
    IsSubmodularConcave (advSegObjective (d k) (seeds k) (label k) lam) :=
  isSubmodularConcave_advSegObjective (hd k) (seeds k) (label k) lam

/-- Online adversarial image segmentation:
when `0 ≤ lam`, every stage `k` satisfies uniform `lam * √q`-Lipschitz continuity in `y`. -/
theorem isLipschitzInSecond_advSegObjective_online {n q : ℕ}
    (d : ℕ → Fin n → Fin n → ℝ) (seeds : ℕ → Fin q → Fin n)
    (label : ℕ → Fin q → Bool) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    IsLipschitzInSecond (advSegObjective (d k) (seeds k) (label k) lam)
      ⟨lam * Real.sqrt q, by positivity⟩ :=
  isLipschitzInSecond_advSegObjective (d k) (seeds k) (label k) hlam

/-- Concrete non-vacuity witness for offline adversarial image segmentation on a `2 × 2` grid
(`n = 4`, `q = 2`) with `lam = 5`, `σI = 20`, `σx = 1`, `ρ = 7`. -/
theorem exists_advSegObjective_witness :
    ∃ (intensity : Fin 4 → ℝ) (pos : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (seeds : Fin 2 → Fin 4) (label : Fin 2 → Bool)
      (A : Finset (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)),
      let σI : {σ : ℝ // 0 < σ} := ⟨20, by norm_num⟩
      let σx : {σ : ℝ // 0 < σ} := ⟨1, by norm_num⟩
      let d := segWeight intensity pos σI σx
      let f := advSegObjective d seeds label 5
      (advBudgetBall 2 7).Nonempty ∧ IsCompact (advBudgetBall 2 7) ∧
      Convex ℝ (advBudgetBall 2 7) ∧ y ∈ advBudgetBall 2 7 ∧
      IsSubmodularConcave f ∧ IsLipschitzInSecond f ⟨5 * Real.sqrt 2, by positivity⟩ ∧
      0 < f A y := by
  let intensity : Fin 4 → ℝ := ![0, 0, 20, 20]
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
  let seeds : Fin 2 → Fin 4 := ![0, 3]; let label : Fin 2 → Bool := ![true, false]
  let A : Finset (Fin 4) := {0, 3}; let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let σI : {σ : ℝ // 0 < σ} := ⟨20, by norm_num⟩
  let σx : {σ : ℝ // 0 < σ} := ⟨1, by norm_num⟩
  refine ⟨intensity, pos, seeds, label, A, y, ?_⟩
  have hy : y ∈ advBudgetBall 2 7 :=
    ⟨fun j ↦ by fin_cases j <;> simp [y], by simp only [Fin.sum_univ_two]; norm_num [y]⟩
  have hpos : 0 < advSegObjective (segWeight intensity pos σI σx) seeds label 5 A y := by
    have hcut : 0 ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, segWeight intensity pos σI σx i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        segWeight_nonneg intensity pos σI σx i j
    have hpen : 0 < (5 : ℝ) * ∑ j : Fin 2, y j *
        |(if seeds j ∈ A then (1 : ℝ) else 0) - (if label j then (1 : ℝ) else 0)| := by
      simp [Fin.sum_univ_two, seeds, label, A, y]
    rw [advSegObjective_def]; linarith
  exact ⟨nonempty_advBudgetBall (by norm_num), isCompact_advBudgetBall 2 7,
    convex_advBudgetBall 2 7, hy,
    isSubmodularConcave_advSegObjective (segWeight_nonneg intensity pos σI σx) seeds label 5,
    isLipschitzInSecond_advSegObjective (segWeight intensity pos σI σx) seeds label (by norm_num),
    hpos⟩

end ImageSegmentation

/-! ### Application 2: Adversarial attack on semi-supervised clustering -/

section Clustering

private def equivUnionLeft {V : Type*} [DecidableEq V] (A B : Finset V) :
    ↥A ≃ ↥(A ∩ B) ⊕ ↥(A \ B) where
  toFun x := if hx : x.1 ∈ B then Sum.inl ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hx⟩⟩
    else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  invFun := Sum.elim (fun x ↦ ⟨x.1, (Finset.mem_inter.mp x.2).1⟩)
    (fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
  left_inv x := by by_cases hx : x.1 ∈ B <;> simp [hx]
  right_inv x := by rcases x with x | x <;> [simp [(Finset.mem_inter.mp x.2).2];
    simp [(Finset.mem_sdiff.mp x.2).2]]

private def equivUnionRight {V : Type*} [DecidableEq V] (A B : Finset V) :
    ↥B ≃ ↥(A ∩ B) ⊕ ↥(B \ A) where
  toFun x := if hx : x.1 ∈ A then Sum.inl ⟨x.1, Finset.mem_inter.mpr ⟨hx, x.2⟩⟩
    else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  invFun := Sum.elim (fun x ↦ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
    (fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
  left_inv x := by by_cases hx : x.1 ∈ A <;> simp [hx]
  right_inv x := by rcases x with x | x <;> [simp [(Finset.mem_inter.mp x.2).1];
    simp [(Finset.mem_sdiff.mp x.2).2]]

private def equivUnionThree {V : Type*} [DecidableEq V] (A B : Finset V) :
    ↥(A ∪ B) ≃ ↥(A ∩ B) ⊕ (↥(A \ B) ⊕ ↥(B \ A)) where
  toFun x :=
    if hA : x.1 ∈ A then
      if hB : x.1 ∈ B then Sum.inl ⟨x.1, Finset.mem_inter.mpr ⟨hA, hB⟩⟩
      else Sum.inr (Sum.inl ⟨x.1, Finset.mem_sdiff.mpr ⟨hA, hB⟩⟩)
    else Sum.inr (Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.2).resolve_left hA,
      hA⟩⟩)
  invFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left B (Finset.mem_inter.mp x.2).1⟩)
    (Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left B (Finset.mem_sdiff.mp x.2).1⟩)
      (fun x ↦ ⟨x.1, Finset.mem_union_right A (Finset.mem_sdiff.mp x.2).1⟩))
  left_inv x := by
    by_cases hA : x.1 ∈ A
    · by_cases hB : x.1 ∈ B <;> simp [hA, hB]
    · simp [hA]
  right_inv x := by
    rcases x with x | x | x
    · obtain ⟨hA, hB⟩ := Finset.mem_inter.mp x.2; simp [hA, hB]
    · obtain ⟨hA, hB⟩ := Finset.mem_sdiff.mp x.2; simp [hA, hB]
    · obtain ⟨_, hA⟩ := Finset.mem_sdiff.mp x.2; simp [hA]

/-- **Submodularity of `Optimization.logDetSetFn`:** for any real positive
definite matrix `K : Matrix V V ℝ`, `A ↦ log det (K_{A,A})` is submodular on `Finset V`,
proved via Koteljanskii's overlapping-block determinant inequality. -/
theorem isSubmodular_logDetSetFn {V : Type*} [DecidableEq V] {K : Matrix V V ℝ}
    (hK : K.PosDef) : TauCeti.IsSubmodular (Optimization.logDetSetFn K) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  let I := A ∩ B; let D₁ := A \ B; let D₂ := B \ A
  let Ksub (S T : Finset V) : Matrix ↥S ↥T ℝ := K.submatrix Subtype.val Subtype.val
  let eA := equivUnionLeft A B; let eB := equivUnionRight A B; let eU := equivUnionThree A B
  have hKsymm : ∀ a b : V, K b a = K a b := fun a b ↦ by simpa using hK.isHermitian.apply a b
  have hA_eq : (Ksub A A).reindex eA eA =
      Matrix.fromBlocks (Ksub I I) (Ksub I D₁) (Ksub I D₁)ᴴ (Ksub D₁ D₁) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Ksub, eA, equivUnionLeft, hKsymm]
  have hB_eq : (Ksub B B).reindex eB eB =
      Matrix.fromBlocks (Ksub I I) (Ksub I D₂) (Ksub I D₂)ᴴ (Ksub D₂ D₂) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Ksub, eB, equivUnionRight, hKsymm]
  let MU : Matrix (↥I ⊕ (↥D₁ ⊕ ↥D₂)) (↥I ⊕ (↥D₁ ⊕ ↥D₂)) ℝ := Matrix.fromBlocks (Ksub I I)
    (Matrix.fromCols (Ksub I D₁) (Ksub I D₂)) (Matrix.fromCols (Ksub I D₁) (Ksub I D₂))ᴴ
    (Matrix.fromBlocks (Ksub D₁ D₁) (Ksub D₁ D₂) (Ksub D₁ D₂)ᴴ (Ksub D₂ D₂))
  have hU_eq : (Ksub (A ∪ B) (A ∪ B)).reindex eU eU = MU := by
    ext i j; rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [MU, Ksub, eU, equivUnionThree, hKsymm]
  have hKsub_pd : ∀ S : Finset V, (Ksub S S).PosDef := fun S ↦ hK.submatrix Subtype.val_injective
  have hMU_pd : MU.PosDef := by
    rw [← hU_eq]; exact (hKsub_pd (A ∪ B)).submatrix eU.symm.injective
  have hdet_le := Matrix.PosSemidef.det_mul_det_fromBlocks_le hMU_pd.posSemidef
  change (Ksub I I).det * MU.det ≤
    (Matrix.fromBlocks (Ksub I I) (Ksub I D₁) (Ksub I D₁)ᴴ (Ksub D₁ D₁)).det *
      (Matrix.fromBlocks (Ksub I I) (Ksub I D₂) (Ksub I D₂)ᴴ (Ksub D₂ D₂)).det at hdet_le
  rw [← hU_eq, ← hA_eq, ← hB_eq, Matrix.det_reindex_self, Matrix.det_reindex_self,
    Matrix.det_reindex_self] at hdet_le
  have hI_pos := (hKsub_pd I).det_pos; have hU_pos := (hKsub_pd (A ∪ B)).det_pos
  have hA_pos := (hKsub_pd A).det_pos; have hB_pos := (hKsub_pd B).det_pos
  have hlog := Real.log_le_log (mul_pos hI_pos hU_pos) hdet_le
  rw [Real.log_mul hI_pos.ne' hU_pos.ne', Real.log_mul hA_pos.ne' hB_pos.ne'] at hlog
  change Optimization.logDetSetFn K (A ∪ B) + Optimization.logDetSetFn K (A ∩ B) ≤
    Optimization.logDetSetFn K A + Optimization.logDetSetFn K B
  simp only [Optimization.logDetSetFn_def]; linarith

/-- Mutual information between complementary Gaussian processes $f_A$ and $f_{V \setminus A}$
with joint covariance matrix `K`. -/
noncomputable def gpMutualInfo {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (A : Finset (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (Optimization.logDetSetFn K A + Optimization.logDetSetFn K Aᶜ -
    Optimization.logDetSetFn K Finset.univ)

theorem gpMutualInfo_def {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) (A : Finset (Fin p)) :
    gpMutualInfo K A = (1 / 2 : ℝ) * (Optimization.logDetSetFn K A +
      Optimization.logDetSetFn K Aᶜ - Optimization.logDetSetFn K Finset.univ) := (rfl)

@[simp] theorem gpMutualInfo_empty {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) :
    gpMutualInfo K ∅ = 0 := by simp [gpMutualInfo_def]

@[simp] theorem gpMutualInfo_univ {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) :
    gpMutualInfo K Finset.univ = 0 := by simp [gpMutualInfo_def]

theorem gpMutualInfo_compl {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) (A : Finset (Fin p)) :
    gpMutualInfo K Aᶜ = gpMutualInfo K A := by
  simp only [gpMutualInfo_def, compl_compl, add_comm]

theorem isSubmodular_gpMutualInfo {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.PosDef) :
    TauCeti.IsSubmodular (gpMutualInfo K) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  have hlog := isSubmodular_logDetSetFn hK
  have h1 := hlog.apply A B; have h2 := hlog.apply Aᶜ Bᶜ
  rw [← Finset.compl_union, ← Finset.compl_inter] at h2
  simp only [gpMutualInfo_def]; linarith

/-- Gaussian radial basis function (RBF) kernel matrix
$K_{ij} = \exp\bigl(-\|x_i - x_j\|^2 / (2 \sigma^2)\bigr)$, instantiated via
`ProbabilityTheory.gaussianRBFKernel`. -/
noncomputable def rbfKernelMatrix {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    ProbabilityTheory.gaussianRBFKernel (fun _ : Fin 2 ↦ (2 * (σSq : ℝ))⁻¹)
      (WithLp.ofLp (pts i)) (WithLp.ofLp (pts j))

theorem rbfKernelMatrix_def {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) :
    rbfKernelMatrix pts σSq =
      Matrix.of fun i j ↦
        ProbabilityTheory.gaussianRBFKernel (fun _ : Fin 2 ↦ (2 * (σSq : ℝ))⁻¹)
          (WithLp.ofLp (pts i)) (WithLp.ofLp (pts j)) :=
  (rfl)

theorem rbfKernelMatrix_apply_eq_gaussianRBFKernel {p : ℕ}
    (pts : Fin p → EuclideanSpace ℝ (Fin 2)) (σSq : {σ : ℝ // 0 < σ}) (i j : Fin p) :
    rbfKernelMatrix pts σSq i j =
      ProbabilityTheory.gaussianRBFKernel (fun _ : Fin 2 ↦ (2 * (σSq : ℝ))⁻¹)
        (WithLp.ofLp (pts i)) (WithLp.ofLp (pts j)) :=
  (rfl)

theorem rbfKernelMatrix_apply {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) (i j : Fin p) :
    rbfKernelMatrix pts σSq i j = Real.exp (-‖pts i - pts j‖ ^ 2 / (2 * (σSq : ℝ))) := by
  rw [rbfKernelMatrix_apply_eq_gaussianRBFKernel, ProbabilityTheory.gaussianRBFKernel_def]
  congr 1
  have hsq : ‖pts i - pts j‖ ^ 2 = ∑ k : Fin 2, (pts i k - pts j k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hsq, ← Finset.mul_sum]; ring

theorem rbfKernelMatrix_isHermitian {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) : (rbfKernelMatrix pts σSq).IsHermitian := by
  ext i j
  exact (ProbabilityTheory.gaussianRBFKernel_symm
    (fun _ : Fin 2 ↦ (2 * (σSq : ℝ))⁻¹) (WithLp.ofLp (pts j)) (WithLp.ofLp (pts i))).trans rfl

theorem rbfKernelMatrix_pos {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) (i j : Fin p) : 0 < rbfKernelMatrix pts σSq i j :=
  ProbabilityTheory.gaussianRBFKernel_pos _ _ _

theorem rbfKernelMatrix_nonneg {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) (i j : Fin p) : 0 ≤ rbfKernelMatrix pts σSq i j :=
  (rbfKernelMatrix_pos pts σSq i j).le

theorem rbfKernelMatrix_lt_one_of_ne {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) {i j : Fin p} (hij : pts i ≠ pts j) :
    rbfKernelMatrix pts σSq i j < 1 :=
  ProbabilityTheory.gaussianRBFKernel_lt_one_of_ne
    (fun _ ↦ by have := σSq.2; positivity) ((WithLp.ofLp_injective 2).ne hij)

@[simp] theorem rbfKernelMatrix_diag {p : ℕ} (pts : Fin p → EuclideanSpace ℝ (Fin 2))
    (σSq : {σ : ℝ // 0 < σ}) (i : Fin p) : rbfKernelMatrix pts σSq i i = 1 :=
  ProbabilityTheory.gaussianRBFKernel_self _ _

/-- For arbitrary `p : ℕ`, pairwise distinct points `pts : Fin p → EuclideanSpace ℝ (Fin 2)`
(`Function.Injective pts`), and `σSq : {σ : ℝ // 0 < σ}`, the `p × p` Gaussian RBF kernel matrix
is strictly positive definite. -/
theorem rbfKernelMatrix_posDef {p : ℕ} {pts : Fin p → EuclideanSpace ℝ (Fin 2)}
    (hpts : Function.Injective pts) (σSq : {σ : ℝ // 0 < σ}) :
    (rbfKernelMatrix pts σSq).PosDef :=
  ProbabilityTheory.posDef_gaussianRBFKernel_submatrix
    (fun _ ↦ by have := σSq.2; positivity) ((WithLp.ofLp_injective 2).comp hpts)

/-- Nominal class probability from `\label{eq:fAy}` for $\eta_k \in (0, 1)$:
$p_k^n = \eta_k^{\mathbb{I}[k \in A]} (1 - \eta_k)^{\mathbb{I}[k \notin A]}$.
-/
def clusterNomProb {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (A : Finset (Fin p))
    (k : Fin p) : ℝ :=
  (η k : ℝ) ^ (if k ∈ A then 1 else 0) * (1 - (η k : ℝ)) ^ (if k ∉ A then 1 else 0)

theorem clusterNomProb_def {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) :
    clusterNomProb η A k =
      (η k : ℝ) ^ (if k ∈ A then 1 else 0) * (1 - (η k : ℝ)) ^ (if k ∉ A then 1 else 0) := (rfl)

/-- Flipped class probability from `\label{eq:fAy}` for $\eta_k \in (0, 1)$:
$p_k^f = (1 - \eta_k)^{\mathbb{I}[k \in A]} \eta_k^{\mathbb{I}[k \notin A]}$.
-/
def clusterFlipProb {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (A : Finset (Fin p))
    (k : Fin p) : ℝ :=
  (1 - (η k : ℝ)) ^ (if k ∈ A then 1 else 0) * (η k : ℝ) ^ (if k ∉ A then 1 else 0)

theorem clusterFlipProb_def {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) :
    clusterFlipProb η A k =
      (1 - (η k : ℝ)) ^ (if k ∈ A then 1 else 0) * (η k : ℝ) ^ (if k ∉ A then 1 else 0) := (rfl)

theorem clusterNomProb_pos {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) : 0 < clusterNomProb η A k := by
  rw [clusterNomProb_def]
  have h1 := (η k).2.1; have h2 := sub_pos.mpr (η k).2.2; positivity

theorem clusterFlipProb_pos {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) : 0 < clusterFlipProb η A k := by
  rw [clusterFlipProb_def]
  have h1 := (η k).2.1; have h2 := sub_pos.mpr (η k).2.2; positivity

theorem log_clusterNomProb_eq {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) :
    Real.log (clusterNomProb η A k) =
      if k ∈ A then Real.log (η k : ℝ) else Real.log (1 - (η k : ℝ)) := by
  rw [clusterNomProb_def]; by_cases hk : k ∈ A <;> simp [hk]

theorem log_clusterFlipProb_eq {p : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (A : Finset (Fin p)) (k : Fin p) :
    Real.log (clusterFlipProb η A k) =
      if k ∈ A then Real.log (1 - (η k : ℝ)) else Real.log (η k : ℝ) := by
  rw [clusterFlipProb_def]; by_cases hk : k ∈ A <;> simp [hk]

/-- Adversarial semi-supervised clustering objective (`\label{eq:fAy}` in `\label{sec:offex1}`),
for prior probabilities $\eta_k \in (0, 1)$, expressed with explicit `if`-branches for
$\log p_j^n$ and $\log p_j^f$. -/
noncomputable def advClusterObjective {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (labeledIdx : Fin q → Fin p)
    (A : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  let U : Finset (Fin p) := Finset.univ \ Finset.image labeledIdx Finset.univ
  gpMutualInfo K A - ∑ k ∈ Aᶜ ∪ U, Real.log (1 - (η k : ℝ)) -
    ∑ k ∈ A ∪ U, Real.log (η k : ℝ) -
    ∑ j : Fin q,
      ((1 - y j) * (if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
        else Real.log (1 - (η (labeledIdx j) : ℝ))) +
      y j * (if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
        else Real.log (η (labeledIdx j) : ℝ)))

theorem advClusterObjective_def {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (labeledIdx : Fin q → Fin p)
    (A : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    advClusterObjective K η labeledIdx A y =
      let U : Finset (Fin p) := Finset.univ \ Finset.image labeledIdx Finset.univ
      gpMutualInfo K A - ∑ k ∈ Aᶜ ∪ U, Real.log (1 - (η k : ℝ)) -
        ∑ k ∈ A ∪ U, Real.log (η k : ℝ) -
        ∑ j : Fin q,
          ((1 - y j) * (if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
            else Real.log (1 - (η (labeledIdx j) : ℝ))) +
          y j * (if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
            else Real.log (η (labeledIdx j) : ℝ))) := (rfl)

/-- Literal `\label{eq:fAy}` clustering objective written directly in terms of
`clusterNomProb` ($p_k^n$) and `clusterFlipProb` ($p_k^f$) for $\eta_k \in (0, 1)$. -/
noncomputable def advClusterProbObjective {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (labeledIdx : Fin q → Fin p)
    (A : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  let U : Finset (Fin p) := Finset.univ \ Finset.image labeledIdx Finset.univ
  gpMutualInfo K A - ∑ k ∈ Aᶜ ∪ U, Real.log (1 - (η k : ℝ)) -
    ∑ k ∈ A ∪ U, Real.log (η k : ℝ) -
    ∑ j : Fin q,
      ((1 - y j) * Real.log (clusterNomProb η A (labeledIdx j)) +
        y j * Real.log (clusterFlipProb η A (labeledIdx j)))

theorem advClusterProbObjective_eq_advClusterObjective {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ) (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (labeledIdx : Fin q → Fin p) (A : Finset (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    advClusterProbObjective K η labeledIdx A y = advClusterObjective K η labeledIdx A y := by
  dsimp only [advClusterProbObjective]
  simp only [advClusterObjective_def, log_clusterNomProb_eq, log_clusterFlipProb_eq]

private lemma cluster_ite_submodular {p q : ℕ} (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (labeledIdx : Fin q → Fin p) (y : EuclideanSpace ℝ (Fin q)) :
    TauCeti.IsSubmodular (fun A : Finset (Fin p) ↦ -∑ j : Fin q,
      ((1 - y j) * (if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
          else Real.log (1 - (η (labeledIdx j) : ℝ))) +
        y j * (if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
          else Real.log (η (labeledIdx j) : ℝ)))) := by
  have heq : (fun A : Finset (Fin p) ↦ -∑ j : Fin q,
      ((1 - y j) * (if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
          else Real.log (1 - (η (labeledIdx j) : ℝ))) +
        y j * (if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
          else Real.log (η (labeledIdx j) : ℝ)))) =
      fun A ↦ ∑ j : Fin q, if labeledIdx j ∈ A then
        -((1 - y j) * Real.log (η (labeledIdx j) : ℝ) +
          y j * Real.log (1 - (η (labeledIdx j) : ℝ)))
        else -((1 - y j) * Real.log (1 - (η (labeledIdx j) : ℝ)) +
          y j * Real.log (η (labeledIdx j) : ℝ)) := by
    ext A; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : labeledIdx j ∈ A <;> simp [hj]
  rw [heq]; exact isSubmodular_finset_sum_fun Finset.univ fun j _ ↦ isSubmodular_ite_mem _ _ _

/-- For any positive definite covariance matrix `K` and `η k ∈ (0, 1)`,
`advClusterObjective K η labeledIdx` is submodular-concave on `2^{[p]} × ℝ^q`. -/
theorem isSubmodularConcave_advClusterObjective {p q : ℕ} {K : Matrix (Fin p) (Fin p) ℝ}
    (hK : K.PosDef) (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (labeledIdx : Fin q → Fin p) :
    IsSubmodularConcave (advClusterObjective K η labeledIdx) := by
  rw [isSubmodularConcave_iff]
  let U : Finset (Fin p) := Finset.univ \ Finset.image labeledIdx Finset.univ
  refine ⟨fun y ↦ ?_, fun A ↦ ?_⟩
  · have hcomb : (fun A : Finset (Fin p) ↦ advClusterObjective K η labeledIdx A y) = fun A ↦
        ((gpMutualInfo K A + (-∑ k ∈ Aᶜ ∪ U, Real.log (1 - (η k : ℝ)))) +
          (-∑ k ∈ A ∪ U, Real.log (η k : ℝ))) + (-∑ j : Fin q,
          ((1 - y j) * (if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
              else Real.log (1 - (η (labeledIdx j) : ℝ))) +
            y j * (if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
              else Real.log (η (labeledIdx j) : ℝ)))) := by
      ext A; simp only [advClusterObjective_def, U]; ring
    rw [hcomb]
    exact (((isSubmodular_gpMutualInfo hK).add
      (isSubmodular_neg_sum_compl_union U fun k ↦ Real.log (1 - (η k : ℝ)))).add
      (isSubmodular_neg_sum_union U fun k ↦ Real.log (η k : ℝ))).add
      (cluster_ite_submodular η labeledIdx y)
  · let a : Fin q → ℝ := fun j ↦
      if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
      else Real.log (1 - (η (labeledIdx j) : ℝ))
    let b : Fin q → ℝ := fun j ↦
      if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
      else Real.log (η (labeledIdx j) : ℝ)
    let c₀ : ℝ := gpMutualInfo K A - ∑ k ∈ Aᶜ ∪ U, Real.log (1 - (η k : ℝ)) -
      ∑ k ∈ A ∪ U, Real.log (η k : ℝ) - ∑ j : Fin q, a j
    have hcomb : (fun y : EuclideanSpace ℝ (Fin q) ↦ advClusterObjective K η labeledIdx A y) =
        fun y ↦ c₀ + ∑ j : Fin q, (a j - b j) * y j := by
      ext y; simp only [advClusterObjective_def, U, c₀, a, b]
      have hlin : ∑ j : Fin q, ((1 - y j) * a j + y j * b j) =
          ∑ j : Fin q, a j - ∑ j : Fin q, (a j - b j) * y j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlin]; ring
    rw [hcomb]; exact concaveOn_univ_affine c₀ (fun j ↦ a j - b j)

/-- Explicit uniform $y$-Lipschitz constant for `advClusterObjective`. -/
theorem isLipschitzInSecond_advClusterObjective {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (labeledIdx : Fin q → Fin p) :
    IsLipschitzInSecond (advClusterObjective K η labeledIdx)
      ⟨Real.sqrt (∑ j : Fin q,
        (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2),
        Real.sqrt_nonneg _⟩ := by
  refine isLipschitzInSecond_iff.mpr fun A ↦ lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
  let a : Fin q → ℝ := fun j ↦
    if labeledIdx j ∈ A then Real.log (η (labeledIdx j) : ℝ)
    else Real.log (1 - (η (labeledIdx j) : ℝ))
  let b : Fin q → ℝ := fun j ↦
    if labeledIdx j ∈ A then Real.log (1 - (η (labeledIdx j) : ℝ))
    else Real.log (η (labeledIdx j) : ℝ)
  let w : Fin q → ℝ := fun j ↦ a j - b j
  have hdiff : advClusterObjective K η labeledIdx A y₁ -
      advClusterObjective K η labeledIdx A y₂ = ∑ j : Fin q, w j * (y₁ j - y₂ j) := by
    simp only [advClusterObjective_def]
    change (gpMutualInfo K A - _ - _ - ∑ j : Fin q, ((1 - y₁ j) * a j + y₁ j * b j)) -
      (gpMutualInfo K A - _ - _ - ∑ j : Fin q, ((1 - y₂ j) * a j + y₂ j * b j)) = _
    have hs : ∑ j : Fin q, ((1 - y₂ j) * a j + y₂ j * b j) -
        ∑ j : Fin q, ((1 - y₁ j) * a j + y₁ j * b j) = ∑ j : Fin q, w j * (y₁ j - y₂ j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    linarith
  have hw_sq : ∑ j : Fin q, w j ^ 2 =
      ∑ j : Fin q,
        (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : labeledIdx j ∈ A
      · simp only [w, a, b, hj, ↓reduceIte]; ring
      · simp only [w, a, b, hj, ↓reduceIte]
  rw [Real.dist_eq, hdiff]
  change |∑ j : Fin q, w j * (y₁ j - y₂ j)| ≤ Real.sqrt (∑ j : Fin q,
    (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2) * dist y₁ y₂
  rw [← hw_sq]; exact abs_sum_mul_sub_le w y₁ y₂

/-- Log-odds form of `isLipschitzInSecond_advClusterObjective` for `η k ∈ (0, 1)`. -/
theorem isLipschitzInSecond_advClusterObjective_logRatio {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ) (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (labeledIdx : Fin q → Fin p) :
    IsLipschitzInSecond (advClusterObjective K η labeledIdx)
      ⟨Real.sqrt (∑ j : Fin q,
        (Real.log ((1 - (η (labeledIdx j) : ℝ)) / (η (labeledIdx j) : ℝ))) ^ 2),
        Real.sqrt_nonneg _⟩ := by
  have heq : ∑ j : Fin q,
        (Real.log ((1 - (η (labeledIdx j) : ℝ)) / (η (labeledIdx j) : ℝ))) ^ 2 =
      ∑ j : Fin q,
        (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hηj := (η (labeledIdx j)).2
      rw [Real.log_div (sub_pos.mpr hηj.2).ne' hηj.1.ne']
  simpa [heq] using isLipschitzInSecond_advClusterObjective K η labeledIdx

/-- Online adversarial clustering: every stage `k` of a moving sequence of
positive definite kernel matrices `K : ℕ → Matrix (Fin p) (Fin p) ℝ` is submodular-concave. -/
theorem isSubmodularConcave_advClusterObjective_online {p q : ℕ}
    (K : ℕ → Matrix (Fin p) (Fin p) ℝ) (hK : ∀ k, (K k).PosDef)
    (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1}) (labeledIdx : Fin q → Fin p) (k : ℕ) :
    IsSubmodularConcave (advClusterObjective (K k) η labeledIdx) :=
  isSubmodularConcave_advClusterObjective (hK k) η labeledIdx

/-- Online adversarial clustering: every stage `k` shares the same uniform
$y$-Lipschitz constant when `η` and `labeledIdx` are fixed across rounds. -/
theorem isLipschitzInSecond_advClusterObjective_online {p q : ℕ}
    (K : ℕ → Matrix (Fin p) (Fin p) ℝ) (η : Fin p → {r : ℝ // r ∈ Ioo (0 : ℝ) 1})
    (labeledIdx : Fin q → Fin p) (k : ℕ) :
    IsLipschitzInSecond (advClusterObjective (K k) η labeledIdx)
      ⟨Real.sqrt (∑ j : Fin q,
        (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2),
        Real.sqrt_nonneg _⟩ :=
  isLipschitzInSecond_advClusterObjective (K k) η labeledIdx

/-- Concrete non-vacuity witness for offline adversarial semi-supervised clustering (`p = 3`,
`q = 2`, `σ^2 = 0.05`, distinct points `![0, 0]`, `![1, 0]`, `![0, 1]`, labeled `![0, 1]`,
unlabeled `{2}`, `η = ![0.1, 0.9, 0.5]`, `ρ = 1`, `y = ![0.4, 0.5]`), verifying non-diagonal RBF
kernel positive definiteness, `K ≠ 1`, `0 < gpMutualInfo K {0}`, submodular-concavity, uniform
Lipschitzness, and strict positivity of the objective. -/
theorem exists_advClusterObjective_witness :
    let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let σSq : {σ : ℝ // 0 < σ} := ⟨0.05, by norm_num⟩
    let K : Matrix (Fin 3) (Fin 3) ℝ := rbfKernelMatrix pts σSq
    let η : Fin 3 → {r : ℝ // r ∈ Ioo (0 : ℝ) 1} :=
      ![⟨0.1, by norm_num⟩, ⟨0.9, by norm_num⟩, ⟨0.5, by norm_num⟩]
    let labeledIdx : Fin 2 → Fin 3 := ![0, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.4, 0.5]
    K.PosDef ∧ K ≠ 1 ∧ 0 < gpMutualInfo K {0} ∧
      (advBudgetBall 2 1).Nonempty ∧ IsCompact (advBudgetBall 2 1) ∧
      Convex ℝ (advBudgetBall 2 1) ∧ y ∈ advBudgetBall 2 1 ∧
      IsSubmodularConcave (advClusterObjective K η labeledIdx) ∧
      IsLipschitzInSecond (advClusterObjective K η labeledIdx)
        ⟨Real.sqrt (∑ j : Fin 2,
          (Real.log (1 - (η (labeledIdx j) : ℝ)) - Real.log (η (labeledIdx j) : ℝ)) ^ 2),
          Real.sqrt_nonneg _⟩ ∧
      advClusterObjective K η labeledIdx {0} y =
        (1 / 2) * (Real.log (1 + (K 0 1) ^ 2) - Real.log (1 - (K 0 1) ^ 2)) -
          2 * Real.log 0.5 - (31 / 10) * Real.log 0.1 - (9 / 10) * Real.log 0.9 ∧
      0 < advClusterObjective K η labeledIdx {0} y := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let σSq : {σ : ℝ // 0 < σ} := ⟨0.05, by norm_num⟩
  let K : Matrix (Fin 3) (Fin 3) ℝ := rbfKernelMatrix pts σSq
  let η : Fin 3 → {r : ℝ // r ∈ Ioo (0 : ℝ) 1} :=
    ![⟨0.1, by norm_num⟩, ⟨0.9, by norm_num⟩, ⟨0.5, by norm_num⟩]
  let labeledIdx : Fin 2 → Fin 3 := ![0, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.4, 0.5]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have h0 := congrFun (congrArg WithLp.ofLp hij) 0
    have h1 := congrFun (congrArg WithLp.ofLp hij) 1
    fin_cases i <;> fin_cases j <;> simp_all [pts]
  have hK : K.PosDef := rbfKernelMatrix_posDef hpts_inj σSq
  have hK_ne_one : K ≠ 1 := by
    intro h1
    have h01 := congrFun (congrFun h1 0) 1
    simp only [Matrix.one_apply, zero_ne_one, ↓reduceIte, K] at h01
    exact (rbfKernelMatrix_pos pts σSq 0 1).ne' h01
  have hy : y ∈ advBudgetBall 2 1 :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [y], by simp only [Fin.sum_univ_two]; norm_num [y]⟩
  have hnorm01 : ‖pts 0 - pts 1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [pts, Fin.sum_univ_two]
  have hnorm02 : ‖pts 0 - pts 2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [pts, Fin.sum_univ_two]
  have hnorm12 : ‖pts 1 - pts 2‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [pts, Fin.sum_univ_two]; norm_num
  have hK02 : K 0 2 = K 0 1 := by
    simp only [K, rbfKernelMatrix_apply, hnorm02, hnorm01]
  have hK12 : K 1 2 = (K 0 1) ^ 2 := by
    simp only [K, rbfKernelMatrix_apply, hnorm12, hnorm01]
    rw [show -(2 : ℝ) / (2 * (σSq : ℝ)) = ((2 : ℕ) : ℝ) * (-1 / (2 * (σSq : ℝ))) by
      push_cast; ring]
    exact Real.exp_nat_mul (-1 / (2 * (σSq : ℝ))) 2
  have hKsym : ∀ i j : Fin 3, K j i = K i j := fun i j ↦ by
    simpa using (rbfKernelMatrix_isHermitian pts σSq).apply i j
  have h00 : K 0 0 = 1 := rbfKernelMatrix_diag pts σSq 0
  have h11 : K 1 1 = 1 := rbfKernelMatrix_diag pts σSq 1
  have h22 : K 2 2 = 1 := rbfKernelMatrix_diag pts σSq 2
  have hdet0 :
      (K.submatrix (fun i : ↥({0} : Finset (Fin 3)) ↦ i.1)
        (fun j : ↥({0} : Finset (Fin 3)) ↦ j.1)).det = 1 := by
    let _ : Unique ↥({0} : Finset (Fin 3)) :=
      ⟨⟨⟨0, by decide⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    rw [Matrix.det_unique]; exact h00
  have hdet0c :
      (K.submatrix (fun i : ↥(({0} : Finset (Fin 3))ᶜ) ↦ i.1)
        (fun j : ↥(({0} : Finset (Fin 3))ᶜ) ↦ j.1)).det = 1 - (K 0 1) ^ 4 := by
    let eAc : Fin 2 ≃ ↥(({0} : Finset (Fin 3))ᶜ) :=
      ⟨fun i ↦ ⟨i.succ, Finset.mem_compl.mpr (by fin_cases i <;> decide)⟩,
        fun x ↦ if x.1 = 1 then 0 else 1,
        fun i ↦ by fin_cases i <;> rfl,
        fun ⟨k, hk⟩ ↦ Subtype.ext (by
          fin_cases k
          · exact absurd (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))
              (Finset.mem_compl.mp hk)
          · rfl
          · rfl)⟩
    rw [← Matrix.det_submatrix_equiv_self eAc, Matrix.det_fin_two]
    change K 1 1 * K 2 2 - K 1 2 * K 2 1 = 1 - (K 0 1) ^ 4
    rw [h11, h22, hKsym 1 2, hK12]; ring
  have hdetU :
      (K.submatrix (fun i : ↥(Finset.univ : Finset (Fin 3)) ↦ i.1)
        (fun j : ↥(Finset.univ : Finset (Fin 3)) ↦ j.1)).det = (1 - (K 0 1) ^ 2) ^ 2 := by
    let eU : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) :=
      ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Matrix.det_submatrix_equiv_self eU]
    have hmat :
        (K.submatrix (fun i : ↥(Finset.univ : Finset (Fin 3)) ↦ i.1)
          (fun j : ↥(Finset.univ : Finset (Fin 3)) ↦ j.1)).submatrix eU eU = K := by
      ext i j; rfl
    rw [hmat, Matrix.det_fin_three]
    rw [h00, h11, h22, hKsym 0 1, hKsym 0 2, hKsym 1 2, hK02, hK12]; ring
  have hc_pos : 0 < K 0 1 := rbfKernelMatrix_pos pts σSq 0 1
  have hc_lt : K 0 1 < 1 := rbfKernelMatrix_lt_one_of_ne pts σSq (hpts_inj.ne (by decide))
  have h1c_pos : 0 < 1 - (K 0 1) ^ 2 := by nlinarith
  have h1c_lt : 1 - (K 0 1) ^ 2 < 1 := by nlinarith
  have h1cp_pos : 0 < 1 + (K 0 1) ^ 2 := by positivity
  have h1cp_gt : 1 < 1 + (K 0 1) ^ 2 := by nlinarith
  have hmi_eq : gpMutualInfo K ({0} : Finset (Fin 3)) =
      (1 / 2) * (Real.log (1 + (K 0 1) ^ 2) - Real.log (1 - (K 0 1) ^ 2)) := by
    rw [gpMutualInfo_def, Optimization.logDetSetFn_def, Optimization.logDetSetFn_def,
      Optimization.logDetSetFn_def, hdet0, hdet0c, hdetU, Real.log_one]
    have hfac4 : 1 - (K 0 1) ^ 4 = (1 - (K 0 1) ^ 2) * (1 + (K 0 1) ^ 2) := by ring
    have hfac2 : (1 - (K 0 1) ^ 2) ^ 2 = (1 - (K 0 1) ^ 2) * (1 - (K 0 1) ^ 2) := by ring
    rw [hfac4, hfac2, Real.log_mul h1c_pos.ne' h1cp_pos.ne',
      Real.log_mul h1c_pos.ne' h1c_pos.ne']
    ring
  have hmi_pos : 0 < gpMutualInfo K ({0} : Finset (Fin 3)) := by
    rw [hmi_eq]
    have hl_neg : Real.log (1 - (K 0 1) ^ 2) < 0 := Real.log_neg h1c_pos h1c_lt
    have hl_pos : 0 < Real.log (1 + (K 0 1) ^ 2) := Real.log_pos h1cp_gt
    linarith
  have hval : advClusterObjective K η labeledIdx {0} y =
      (1 / 2) * (Real.log (1 + (K 0 1) ^ 2) - Real.log (1 - (K 0 1) ^ 2)) -
        2 * Real.log 0.5 - (31 / 10) * Real.log 0.1 - (9 / 10) * Real.log 0.9 := by
    have hU : Finset.univ \ Finset.image labeledIdx Finset.univ = ({2} : Finset (Fin 3)) := by
      decide
    have hAc : ({0}ᶜ ∪ {2} : Finset (Fin 3)) = {1, 2} := by decide
    have hA : ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} := by decide
    rw [advClusterObjective_def]; dsimp only; rw [hU, hAc, hA, hmi_eq]
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, y, labeledIdx, η]
    norm_num; ring
  have hval_pos : 0 < advClusterObjective K η labeledIdx {0} y := by
    rw [hval]
    have hl_neg : Real.log (1 - (K 0 1) ^ 2) < 0 := Real.log_neg h1c_pos h1c_lt
    have hl_pos : 0 < Real.log (1 + (K 0 1) ^ 2) := Real.log_pos h1cp_gt
    have hl2 : Real.log (0.5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl3 : Real.log (0.1 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl4 : Real.log (0.9 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact ⟨hK, hK_ne_one, hmi_pos, nonempty_advBudgetBall (by norm_num),
    isCompact_advBudgetBall 2 1, convex_advBudgetBall 2 1, hy,
    isSubmodularConcave_advClusterObjective hK η labeledIdx,
    isLipschitzInSecond_advClusterObjective K η labeledIdx, hval, hval_pos⟩

end Clustering

end Papers.arxiv_2601_21243
