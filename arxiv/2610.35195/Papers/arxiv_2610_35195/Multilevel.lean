module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_35195.RegularizedStep
public import Papers.arxiv_2610_35195.Setup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multilevel Gradient-Regularized Newton Method: Algorithm, Stability, and Non-Contraction Rate

Formalization under standard Lean axioms of the multilevel gradient-regularized Newton algorithm
(MLRN) with $\ell$ coarse levels, its levelwise descent and stability properties, the large
non-contraction-set $\mathcal{O}(k^{-2})$ bound, and uniform full-gradient stability across coarse
levels:

1. **Multilevel setup and Algorithm 3.1**: maximum restriction norm `maxOpNorm` ($\zeta$),
   coarse-level eligibility `isLevelEligible` ($\mathcal{E}_i$), lowest-level selection
   `isLowestEligible` ($\mathcal{C}_i$), one-step update `multilevelStep`, iterate sequence
   `multilevelSeq`, iteration index sets (`multilevelEligible`, `multilevelCoarseSet`,
   `multilevelAllCoarse`, `multilevelFineSet`), and finite prefix / non-contraction finsets
   (`multilevelCoarseFinset`, `multilevelAllCoarseFinset`, `multilevelFineFinset`,
   `nonContractCoarseFinset`, `nonContractFineFinset`, `nonContractAllFinset`).
2. **Coarse-level descent and stability**: reduced-gradient descent `multilevel_coarse_sub_ge`,
   reduced-gradient stability `multilevel_coarse_grad_le`, fine-step analogues, objective
   monotonicity `multilevelSeq_monotone` / `antitone_multilevelSeq`, and sublevel invariance.
3. **Large non-contraction set rate bound**: strict positivity of $C_\ell$ and the sublinear
   $\mathcal{O}(k^{-2})$ upper bound `multilevel_case_II` whenever
   $|\mathcal{I}_\ell^k(\rho)| > \theta k$.
4. **Uniform full-gradient stability across coarse levels**: `multilevelGradBound`
   ($M_{\mathcal{C}^{(\ell)}}$) and `norm_grad_succ_le_multilevelGradBound`.

## Main declarations

- `Papers.arxiv_2610_35195.maxOpNorm`, `Papers.arxiv_2610_35195.isLevelEligible`,
  `Papers.arxiv_2610_35195.isLowestEligible`, `Papers.arxiv_2610_35195.multilevelStep`,
  `Papers.arxiv_2610_35195.multilevelSeq`.
- `Papers.arxiv_2610_35195.multilevel_coarse_sub_ge`,
  `Papers.arxiv_2610_35195.multilevel_coarse_grad_le`,
  `Papers.arxiv_2610_35195.multilevelSeq_monotone`.
- `Papers.arxiv_2610_35195.multilevel_case_II`: positive rate constant and sublinear bound when
  $|\mathcal{I}_\ell^k(\rho)| > \theta k$.
- `Papers.arxiv_2610_35195.multilevelGradBound`,
  `Papers.arxiv_2610_35195.norm_grad_succ_le_multilevelGradBound`.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 3.0: `maxOpNorm`, `isLevelEligible`,
  `isLowestEligible`, `multilevelStep`, `multilevelSeq`, `multilevel_coarse_sub_ge`,
  `multilevel_coarse_grad_le`, `multilevelSeq_monotone`.
- Section 3.1 & Appendix A.2:
  `nonContractCoarseFinset`, `nonContractFineFinset`, `nonContractAllFinset`,
  `multilevel_case_II`, `multilevelGradBound`, `norm_grad_succ_le_multilevelGradBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Multilevel restriction setup, eligibility, and Algorithm 3.1 -/

section MultilevelSetup

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- Maximum spectral norm $\zeta = \max_{i \in \mathcal{J}} \|R_i\|$ across all coarse
restriction operators. -/
noncomputable def maxOpNorm (hℓ : 0 < ℓ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin ℓ)).sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ (fun i ↦ ‖R i‖)

theorem maxOpNorm_def (hℓ : 0 < ℓ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    maxOpNorm hℓ R =
      (Finset.univ : Finset (Fin ℓ)).sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ (fun i ↦ ‖R i‖) := rfl

/-- Every restriction operator norm `‖R i‖` is bounded above by `maxOpNorm hℓ R`. -/
theorem le_maxOpNorm (hℓ : 0 < ℓ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (i : Fin ℓ) :
    ‖R i‖ ≤ maxOpNorm hℓ R :=
  Finset.le_sup' (fun j ↦ ‖R j‖) (Finset.mem_univ i)

/-- The maximum restriction norm `maxOpNorm hℓ R` is attained at some coarse level `i`. -/
theorem exists_eq_maxOpNorm (hℓ : 0 < ℓ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    ∃ i : Fin ℓ, maxOpNorm hℓ R = ‖R i‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ (fun j ↦ ‖R j‖)
  exact ⟨i, hi⟩

/-- Nonnegativity of `maxOpNorm hℓ R`. -/
theorem maxOpNorm_nonneg (hℓ : 0 < ℓ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    0 ≤ maxOpNorm hℓ R := (norm_nonneg (R ⟨0, hℓ⟩)).trans (le_maxOpNorm hℓ R ⟨0, hℓ⟩)

/-- Strict positivity of `maxOpNorm hℓ R` when every level satisfies `σ < ‖R i‖` with `0 < σ`. -/
theorem maxOpNorm_pos (hℓ : 0 < ℓ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) :
    0 < maxOpNorm hℓ R := hσ.trans ((hσω ⟨0, hℓ⟩).trans_le (le_maxOpNorm hℓ R ⟨0, hℓ⟩))

/-- Eligibility predicate for coarse level `i` at point `x`:
$\sigma \|\nabla f(x)\| \le \|R_i \nabla f(x)\|$ and $\varepsilon \le \|R_i \nabla f(x)\|$. -/
def isLevelEligible (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  σ * ‖∇ f x‖ ≤ ‖(R i).toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖(R i).toEuclideanLin (∇ f x)‖

theorem isLevelEligible_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    isLevelEligible f R σ ε i x =
      (σ * ‖∇ f x‖ ≤ ‖(R i).toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖(R i).toEuclideanLin (∇ f x)‖) := rfl

@[simp, grind =]
theorem isLevelEligible_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    isLevelEligible f R σ ε i x ↔
      σ * ‖∇ f x‖ ≤ ‖(R i).toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖(R i).toEuclideanLin (∇ f x)‖ := Iff.rfl

/-- Lowest-index coarse-level selection predicate at point `x`: level `i` is eligible and no
strictly lower level `j < i` is eligible. -/
def isLowestEligible (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  isLevelEligible f R σ ε i x ∧ ∀ j : Fin ℓ, j < i → ¬ isLevelEligible f R σ ε j x

theorem isLowestEligible_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    isLowestEligible f R σ ε i x =
      (isLevelEligible f R σ ε i x ∧ ∀ j : Fin ℓ, j < i → ¬ isLevelEligible f R σ ε j x) := rfl

theorem isLowestEligible_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    isLowestEligible f R σ ε i x ↔
      isLevelEligible f R σ ε i x ∧ ∀ j : Fin ℓ, j < i → ¬ isLevelEligible f R σ ε j x := Iff.rfl

/-- Pairwise uniqueness of the lowest eligible level at any point `x`. -/
theorem isLowestEligible.eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ} {i j : Fin ℓ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hi : isLowestEligible f R σ ε i x) (hj : isLowestEligible f R σ ε j x) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji <;>
    [exact absurd hi.1 (hj.2 i hij); rfl; exact absurd hj.1 (hi.2 j hji)]

/-- A lowest eligible level exists at `x` if and only if at least one level is eligible. -/
theorem exists_isLowestEligible_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∃ i : Fin ℓ, isLowestEligible f R σ ε i x) ↔ (∃ i : Fin ℓ, isLevelEligible f R σ ε i x) := by
  classical
  constructor
  · rintro ⟨i, hi, _⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hex : ∃ m : ℕ, ∃ hm : m < ℓ, isLevelEligible f R σ ε ⟨m, hm⟩ x := ⟨i.val, i.isLt, hi⟩
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_elig⟩ := Nat.find_spec hex
    exact ⟨⟨m, hm_lt⟩, hm_elig, fun j hj hjel ↦
      Nat.find_min hex (show j.val < m from hj) ⟨j.isLt, hjel⟩⟩

/-- One step of the multilevel gradient-regularized Newton method: if a lowest eligible coarse
level `i` exists at `x`, perform a coarse step with `R i`; otherwise perform a fine step. -/
noncomputable def multilevelStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ i : Fin ℓ, isLowestEligible f R σ ε i x) (Classical.propDecidable _)
    (fun h ↦ coarseStep f L (R (Classical.choose h)) x) (fun _ ↦ fineStep f L x)

theorem multilevelStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    multilevelStep f L R σ ε x =
      @dite _ (∃ i : Fin ℓ, isLowestEligible f R σ ε i x) (Classical.propDecidable _)
        (fun h ↦ coarseStep f L (R (Classical.choose h)) x) (fun _ ↦ fineStep f L x) := rfl

/-- When `i` is the lowest eligible level at `x`, `multilevelStep` reduces to `coarseStep` with
`R i`. -/
theorem multilevelStep_eq_coarseStep {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ} {i : Fin ℓ}
    {x : EuclideanSpace ℝ (Fin n)} (hi : isLowestEligible f R σ ε i x) :
    multilevelStep f L R σ ε x = coarseStep f L (R i) x := by
  rw [multilevelStep_def]
  have h : ∃ j : Fin ℓ, isLowestEligible f R σ ε j x := ⟨i, hi⟩
  rw [dite_eq_left h, (Classical.choose_spec h).eq hi]

/-- When no level is eligible at `x`, `multilevelStep` reduces to `fineStep`. -/
theorem multilevelStep_eq_fineStep {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hno : ∀ i : Fin ℓ, ¬ isLevelEligible f R σ ε i x) :
    multilevelStep f L R σ ε x = fineStep f L x := by
  rw [multilevelStep_def]
  have h : ¬ ∃ i : Fin ℓ, isLowestEligible f R σ ε i x := fun ⟨i, hi, _⟩ ↦ hno i hi
  exact dite_eq_right h

/-- At a stationary point $\nabla f(x) = 0$, `multilevelStep` leaves `x` fixed. -/
theorem multilevelStep_of_grad_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∇ f x = 0) :
    multilevelStep f L R σ ε x = x := by
  by_cases h : ∃ i : Fin ℓ, isLowestEligible f R σ ε i x
  · obtain ⟨i, hi⟩ := h
    rw [multilevelStep_eq_coarseStep hi]
    exact coarseStep_of_toEuclideanLin_grad_eq_zero f L (R i) (by simp [hg])
  · have hno : ∀ i : Fin ℓ, ¬ isLevelEligible f R σ ε i x := fun i hi ↦
      h ((exists_isLowestEligible_iff f R σ ε x).mpr ⟨i, hi⟩)
    rw [multilevelStep_eq_fineStep hno]
    exact fineStep_of_grad_eq_zero f L hg

/-- Iterate sequence generated by the multilevel gradient-regularized Newton method starting at
`x₀`. -/
noncomputable def multilevelSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ (fun _ x ↦ multilevelStep f L R σ ε x) k

theorem multilevelSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    multilevelSeq f L R σ ε x₀ k = Nat.rec x₀ (fun _ x ↦ multilevelStep f L R σ ε x) k := rfl

@[simp, grind =]
theorem multilevelSeq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : multilevelSeq f L R σ ε x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem multilevelSeq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    multilevelSeq f L R σ ε x₀ (k + 1) =
      multilevelStep f L R σ ε (multilevelSeq f L R σ ε x₀ k) := rfl

/-! #### Iteration index sets and finite prefix index sets -/

/-- Set $\mathcal{E}_i$ of iteration indices where coarse level `i` is eligible. -/
def multilevelEligible (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ) : Set ℕ :=
  {k | isLevelEligible f R σ ε i (x k)}

theorem multilevelEligible_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) :
    multilevelEligible f x R σ ε i = {k | isLevelEligible f R σ ε i (x k)} := rfl

@[simp, grind =]
theorem mem_multilevelEligible_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (k : ℕ) :
    k ∈ multilevelEligible f x R σ ε i ↔ isLevelEligible f R σ ε i (x k) := Iff.rfl

/-- Set $\mathcal{C}_i$ of iteration indices where coarse level `i` is the lowest eligible
level. -/
def multilevelCoarseSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) (i : Fin ℓ) : Set ℕ :=
  {k | isLowestEligible f R σ ε i (x k)}

theorem multilevelCoarseSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) :
    multilevelCoarseSet f x R σ ε i = {k | isLowestEligible f R σ ε i (x k)} := rfl

@[simp, grind =]
theorem mem_multilevelCoarseSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (k : ℕ) :
    k ∈ multilevelCoarseSet f x R σ ε i ↔ isLowestEligible f R σ ε i (x k) := Iff.rfl

/-- Set $\mathcal{C}^{(\ell)} = \bigcup_{i \in \mathcal{J}} \mathcal{C}_i$ of all coarse
iteration indices. -/
def multilevelAllCoarse (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) : Set ℕ :=
  ⋃ i : Fin ℓ, multilevelCoarseSet f x R σ ε i

theorem multilevelAllCoarse_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) :
    multilevelAllCoarse f x R σ ε = ⋃ i : Fin ℓ, multilevelCoarseSet f x R σ ε i := rfl

@[simp, grind =]
theorem mem_multilevelAllCoarse_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    k ∈ multilevelAllCoarse f x R σ ε ↔ ∃ i : Fin ℓ, k ∈ multilevelCoarseSet f x R σ ε i :=
  Set.mem_iUnion

/-- An index `k` belongs to `multilevelAllCoarse` if and only if some coarse level is eligible
at `x k`. -/
theorem mem_multilevelAllCoarse_iff_exists_eligible (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    k ∈ multilevelAllCoarse f x R σ ε ↔ ∃ i : Fin ℓ, isLevelEligible f R σ ε i (x k) :=
  (mem_multilevelAllCoarse_iff f x R σ ε k).trans (exists_isLowestEligible_iff f R σ ε (x k))

/-- Set $\mathcal{F}^{(\ell)} = \mathbb{N} \setminus \mathcal{C}^{(\ell)}$ of fine iteration
indices. -/
def multilevelFineSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ) : Set ℕ :=
  (multilevelAllCoarse f x R σ ε)ᶜ

theorem multilevelFineSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) :
    multilevelFineSet f x R σ ε = (multilevelAllCoarse f x R σ ε)ᶜ := rfl

@[simp, grind =]
theorem mem_multilevelFineSet_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    k ∈ multilevelFineSet f x R σ ε ↔ k ∉ multilevelAllCoarse f x R σ ε := Iff.rfl

/-- An index `k` belongs to `multilevelFineSet` if and only if no coarse level is eligible at
`x k`. -/
theorem mem_multilevelFineSet_iff_not_eligible (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    k ∈ multilevelFineSet f x R σ ε ↔ ∀ i : Fin ℓ, ¬ isLevelEligible f R σ ε i (x k) := by
  rw [mem_multilevelFineSet_iff, mem_multilevelAllCoarse_iff_exists_eligible, not_exists]

/-- Finite prefix $\mathcal{C}_i^k = \mathcal{C}_i \cap \{0, \ldots, k - 1\}$. -/
noncomputable def multilevelCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun m ↦ m ∈ multilevelCoarseSet f x R σ ε i)
    (Classical.decPred _) (Finset.range k)

theorem multilevelCoarseFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (k : ℕ) :
    multilevelCoarseFinset f x R σ ε i k = @Finset.filter _
      (fun m ↦ m ∈ multilevelCoarseSet f x R σ ε i) (Classical.decPred _) (Finset.range k) := rfl

@[simp, grind =]
theorem mem_multilevelCoarseFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (k m : ℕ) :
    m ∈ multilevelCoarseFinset f x R σ ε i k ↔ m < k ∧ m ∈ multilevelCoarseSet f x R σ ε i := by
  classical
  rw [multilevelCoarseFinset_def, Finset.mem_filter, Finset.mem_range]

/-- Finite prefix $\mathcal{C}^{(\ell), k} = \mathcal{C}^{(\ell)} \cap \{0, \ldots, k - 1\}$. -/
noncomputable def multilevelAllCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun m ↦ m ∈ multilevelAllCoarse f x R σ ε)
    (Classical.decPred _) (Finset.range k)

theorem multilevelAllCoarseFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    multilevelAllCoarseFinset f x R σ ε k = @Finset.filter _
      (fun m ↦ m ∈ multilevelAllCoarse f x R σ ε) (Classical.decPred _) (Finset.range k) := rfl

@[simp, grind =]
theorem mem_multilevelAllCoarseFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k m : ℕ) :
    m ∈ multilevelAllCoarseFinset f x R σ ε k ↔ m < k ∧ m ∈ multilevelAllCoarse f x R σ ε := by
  classical
  rw [multilevelAllCoarseFinset_def, Finset.mem_filter, Finset.mem_range]

/-- Finite prefix $\mathcal{F}^{(\ell), k} = \mathcal{F}^{(\ell)} \cap \{0, \ldots, k - 1\}$. -/
noncomputable def multilevelFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun m ↦ m ∈ multilevelFineSet f x R σ ε)
    (Classical.decPred _) (Finset.range k)

theorem multilevelFineFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    multilevelFineFinset f x R σ ε k = @Finset.filter _
      (fun m ↦ m ∈ multilevelFineSet f x R σ ε) (Classical.decPred _) (Finset.range k) := rfl

@[simp, grind =]
theorem mem_multilevelFineFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k m : ℕ) :
    m ∈ multilevelFineFinset f x R σ ε k ↔ m < k ∧ m ∈ multilevelFineSet f x R σ ε := by
  classical
  rw [multilevelFineFinset_def, Finset.mem_filter, Finset.mem_range]

/-- Partition identity $|\mathcal{C}^{(\ell), k}| + |\mathcal{F}^{(\ell), k}| = k$. -/
theorem card_allCoarseFinset_add_fineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (k : ℕ) :
    (multilevelAllCoarseFinset f x R σ ε k).card +
      (multilevelFineFinset f x R σ ε k).card = k := by
  have hdisj : Disjoint (multilevelAllCoarseFinset f x R σ ε k)
      (multilevelFineFinset f x R σ ε k) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [mem_multilevelAllCoarseFinset_iff, mem_multilevelFineFinset_iff,
      mem_multilevelFineSet_iff] at hm1 hm2
    exact hm2.2 hm1.2
  have hunion : multilevelAllCoarseFinset f x R σ ε k ∪
      multilevelFineFinset f x R σ ε k = Finset.range k := by
    ext m
    simp only [Finset.mem_union, mem_multilevelAllCoarseFinset_iff, mem_multilevelFineFinset_iff,
      mem_multilevelFineSet_iff, Finset.mem_range]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- Non-contraction coarse index set
$\mathcal{I}_{\mathcal{C}_i}^k(\rho) =
\{m \in \mathcal{C}_i^k : \|R_i \nabla f(x_{m+1})\| > \rho \|R_i \nabla f(x_m)\|\}$. -/
noncomputable def nonContractCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (ρ : ℝ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _
    (fun m ↦
      ρ * ‖(R i).toEuclideanLin (∇ f (x m))‖ < ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖)
    (Classical.decPred _) (multilevelCoarseFinset f x R σ ε i k)

theorem nonContractCoarseFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (ρ : ℝ) (k : ℕ) :
    nonContractCoarseFinset f x R σ ε i ρ k = @Finset.filter _
      (fun m ↦
        ρ * ‖(R i).toEuclideanLin (∇ f (x m))‖ < ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖)
      (Classical.decPred _) (multilevelCoarseFinset f x R σ ε i k) := rfl

@[simp, grind =]
theorem mem_nonContractCoarseFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (i : Fin ℓ) (ρ : ℝ) (k m : ℕ) :
    m ∈ nonContractCoarseFinset f x R σ ε i ρ k ↔
      m ∈ multilevelCoarseFinset f x R σ ε i k ∧
        ρ * ‖(R i).toEuclideanLin (∇ f (x m))‖ <
          ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖ := by
  rw [nonContractCoarseFinset_def, Finset.mem_filter]

/-- Non-contraction fine index set
$\mathcal{I}_{\mathcal{F}^{(\ell)}}^k(\rho) =
\{m \in \mathcal{F}^{(\ell), k} : \|\nabla f(x_{m+1})\| > \rho \|\nabla f(x_m)\|\}$. -/
noncomputable def nonContractFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) : Finset ℕ :=
  @Finset.filter _ (fun m ↦ ρ * ‖∇ f (x m)‖ < ‖∇ f (x (m + 1))‖)
    (Classical.decPred _) (multilevelFineFinset f x R σ ε k)

theorem nonContractFineFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) :
    nonContractFineFinset f x R σ ε ρ k = @Finset.filter _
      (fun m ↦ ρ * ‖∇ f (x m)‖ < ‖∇ f (x (m + 1))‖)
      (Classical.decPred _) (multilevelFineFinset f x R σ ε k) := rfl

@[simp, grind =]
theorem mem_nonContractFineFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k m : ℕ) :
    m ∈ nonContractFineFinset f x R σ ε ρ k ↔
      m ∈ multilevelFineFinset f x R σ ε k ∧ ρ * ‖∇ f (x m)‖ < ‖∇ f (x (m + 1))‖ := by
  rw [nonContractFineFinset_def, Finset.mem_filter]

/-- Combined non-contraction index set
$\mathcal{I}_\ell^k(\rho) =
\left(\bigcup_{i \in \mathcal{J}} \mathcal{I}_{\mathcal{C}_i}^k(\rho)\right) \cup
\mathcal{I}_{\mathcal{F}^{(\ell)}}^k(\rho)$. -/
noncomputable def nonContractAllFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun i ↦ nonContractCoarseFinset f x R σ ε i ρ k) ∪
    nonContractFineFinset f x R σ ε ρ k

theorem nonContractAllFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) :
    nonContractAllFinset f x R σ ε ρ k =
      Finset.univ.biUnion (fun i ↦ nonContractCoarseFinset f x R σ ε i ρ k) ∪
        nonContractFineFinset f x R σ ε ρ k := rfl

@[simp, grind =]
theorem mem_nonContractAllFinset_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k m : ℕ) :
    m ∈ nonContractAllFinset f x R σ ε ρ k ↔
      (∃ i : Fin ℓ, m ∈ nonContractCoarseFinset f x R σ ε i ρ k) ∨
        m ∈ nonContractFineFinset f x R σ ε ρ k := by
  rw [nonContractAllFinset_def, Finset.mem_union, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]

/-- Every element of `nonContractAllFinset f x R σ ε ρ k` is strictly less than `k`. -/
theorem nonContractAllFinset_subset_range (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) :
    nonContractAllFinset f x R σ ε ρ k ⊆ Finset.range k := by
  intro m hm; rw [Finset.mem_range]
  rcases (mem_nonContractAllFinset_iff f x R σ ε ρ k m).mp hm with ⟨i, hi⟩ | hf
  · exact ((mem_multilevelCoarseFinset_iff f x R σ ε i k m).mp
      ((mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mp hi).1).1
  · exact ((mem_multilevelFineFinset_iff f x R σ ε k m).mp
      ((mem_nonContractFineFinset_iff f x R σ ε ρ k m).mp hf).1).1

/-- Cardinality decomposition
$|\mathcal{I}_\ell^k(\rho)| = \sum_{i \in \mathcal{J}} |\mathcal{I}_{\mathcal{C}_i}^k(\rho)| +
|\mathcal{I}_{\mathcal{F}^{(\ell)}}^k(\rho)|$. -/
theorem card_nonContractAllFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) (ρ : ℝ) (k : ℕ) :
    (nonContractAllFinset f x R σ ε ρ k).card =
      (∑ i : Fin ℓ, (nonContractCoarseFinset f x R σ ε i ρ k).card) +
        (nonContractFineFinset f x R σ ε ρ k).card := by
  rw [nonContractAllFinset_def]
  have hdisj_coarse : Set.PairwiseDisjoint (Finset.univ : Finset (Fin ℓ))
      (fun i ↦ nonContractCoarseFinset f x R σ ε i ρ k) := by
    intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro m hmi hmj
    have hci := ((mem_multilevelCoarseFinset_iff f x R σ ε i k m).mp
      ((mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mp hmi).1).2
    have hcj := ((mem_multilevelCoarseFinset_iff f x R σ ε j k m).mp
      ((mem_nonContractCoarseFinset_iff f x R σ ε j ρ k m).mp hmj).1).2
    exact hij (hci.eq hcj)
  have hdisj_cf : Disjoint
      (Finset.univ.biUnion (fun i ↦ nonContractCoarseFinset f x R σ ε i ρ k))
      (nonContractFineFinset f x R σ ε ρ k) := by
    rw [Finset.disjoint_left]; intro m hmc hmf; rw [Finset.mem_biUnion] at hmc
    obtain ⟨i, _, hmi⟩ := hmc
    have hci := ((mem_multilevelCoarseFinset_iff f x R σ ε i k m).mp
      ((mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mp hmi).1).2
    have hfi := ((mem_multilevelFineFinset_iff f x R σ ε k m).mp
      ((mem_nonContractFineFinset_iff f x R σ ε ρ k m).mp hmf).1).2
    rw [mem_multilevelFineSet_iff, mem_multilevelAllCoarse_iff] at hfi
    exact hfi ⟨i, hci⟩
  rw [Finset.card_union_of_disjoint hdisj_cf, Finset.card_biUnion hdisj_coarse]

end MultilevelSetup

/-! ### Coarse-level descent, reduced-gradient stability, and monotonicity -/

section MultilevelDescent

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- Coarse-step objective reduction at any iteration $k \in \mathcal{C}_i$ when $\varepsilon > 0$:
$f(x_k) - f(x_{k+1}) \ge
\frac{\|R_i \nabla f(x_{k+1})\|^2}{8 \sqrt{\|R_i\|^3 L \|R_i \nabla f(x_k)\| / 2}}$. -/
theorem multilevel_coarse_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ} (hε : 0 < ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} {i : Fin ℓ} {k : ℕ}
    (hk : k ∈ multilevelCoarseSet f (multilevelSeq f L R σ ε x₀) R σ ε i) :
    ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ (k + 1)))‖ ^ 2 /
        (8 * Real.sqrt (‖R i‖ ^ 3 * L *
          ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ k))‖ / 2)) ≤
      f (multilevelSeq f L R σ ε x₀ k) - f (multilevelSeq f L R σ ε x₀ (k + 1)) := by
  have hgR_pos : 0 < ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ k))‖ :=
    hε.trans_le ((isLevelEligible_iff _ _ _ _ _ _).mp hk.1).2
  rw [multilevelSeq_succ, multilevelStep_eq_coarseStep hk]
  exact coarseStep_sub_ge hf hconv hL hlip (R i) (norm_pos_iff.mp hgR_pos)

/-- Coarse-step reduced-gradient stability at any iteration $k \in \mathcal{C}_i$:
$\|R_i \nabla f(x_{k+1})\| \le 2 \|R_i \nabla f(x_k)\|$. -/
theorem multilevel_coarse_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {i : Fin ℓ} {k : ℕ}
    (hk : k ∈ multilevelCoarseSet f (multilevelSeq f L R σ ε x₀) R σ ε i) :
    ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ (k + 1)))‖ ≤
      2 * ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ k))‖ := by
  rw [multilevelSeq_succ, multilevelStep_eq_coarseStep hk]
  exact coarseStep_norm_toEuclideanLin_grad_le hf hconv hL hlip (R i)
    (multilevelSeq f L R σ ε x₀ k)

/-- Fine-step objective reduction at any non-stationary iteration $k \in \mathcal{F}^{(\ell)}$:
$f(x_k) - f(x_{k+1}) \ge \frac{\|\nabla f(x_{k+1})\|^2}{6 \sqrt{L \|\nabla f(x_k)\| / 2}}$. -/
theorem multilevel_fine_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hk : k ∈ multilevelFineSet f (multilevelSeq f L R σ ε x₀) R σ ε)
    (hg : ∇ f (multilevelSeq f L R σ ε x₀ k) ≠ 0) :
    ‖∇ f (multilevelSeq f L R σ ε x₀ (k + 1))‖ ^ 2 /
        (6 * Real.sqrt (L * ‖∇ f (multilevelSeq f L R σ ε x₀ k)‖ / 2)) ≤
      f (multilevelSeq f L R σ ε x₀ k) - f (multilevelSeq f L R σ ε x₀ (k + 1)) := by
  rw [multilevelSeq_succ,
    multilevelStep_eq_fineStep ((mem_multilevelFineSet_iff_not_eligible _ _ _ _ _ _).mp hk)]
  exact fineStep_sub_ge hf hconv hL hlip hg

/-- Fine-step full-gradient stability at any iteration $k \in \mathcal{F}^{(\ell)}$:
$\|\nabla f(x_{k+1})\| \le 2 \|\nabla f(x_k)\|$. -/
theorem multilevel_fine_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hk : k ∈ multilevelFineSet f (multilevelSeq f L R σ ε x₀) R σ ε) :
    ‖∇ f (multilevelSeq f L R σ ε x₀ (k + 1))‖ ≤
      2 * ‖∇ f (multilevelSeq f L R σ ε x₀ k)‖ := by
  rw [multilevelSeq_succ,
    multilevelStep_eq_fineStep ((mem_multilevelFineSet_iff_not_eligible _ _ _ _ _ _).mp hk)]
  exact fineStep_norm_grad_le hf hconv hL hlip (multilevelSeq f L R σ ε x₀ k)

/-- One-step monotonicity $f(x_{k+1}) \le f(x_k)$ along the multilevel sequence. -/
theorem multilevelSeq_monotone {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (multilevelSeq f L R σ ε x₀ (k + 1)) ≤ f (multilevelSeq f L R σ ε x₀ k) := by
  rw [multilevelSeq_succ]
  by_cases h : ∃ i : Fin ℓ, isLowestEligible f R σ ε i (multilevelSeq f L R σ ε x₀ k)
  · obtain ⟨i, hi⟩ := h; rw [multilevelStep_eq_coarseStep hi]
    exact coarseStep_monotone hf hconv hL hlip (R i) (multilevelSeq f L R σ ε x₀ k)
  · have hno : ∀ i : Fin ℓ,
        ¬ isLevelEligible f R σ ε i (multilevelSeq f L R σ ε x₀ k) := fun i hi ↦
      h ((exists_isLowestEligible_iff f R σ ε _).mpr ⟨i, hi⟩)
    rw [multilevelStep_eq_fineStep hno]
    exact fineStep_monotone hf hconv hL hlip (multilevelSeq f L R σ ε x₀ k)

/-- Global antitonicity of function values $k \mapsto f(x_k)$ along the multilevel sequence. -/
theorem antitone_multilevelSeq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ f (multilevelSeq f L R σ ε x₀ k)) :=
  antitone_nat_of_succ_le (multilevelSeq_monotone hf hconv hL hlip R σ ε x₀)

/-- All iterates of the multilevel sequence remain in the initial sublevel set
$\mathcal{L}(x_0)$. -/
theorem multilevelSeq_mem_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    multilevelSeq f L R σ ε x₀ k ∈ sublevelSet f x₀ := by
  rw [mem_sublevelSet_iff]
  exact antitone_multilevelSeq hf hconv hL hlip R σ ε x₀ (Nat.zero_le k)

end MultilevelDescent

/-! ### Large non-contraction set rate bound -/

section LargeNonContract

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

private lemma rpow_three_halves_mul_sqrt {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) * Real.sqrt u = u ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num,
    Real.rpow_two]

private lemma mul_rpow_three_halves_eq {ρ c L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    (ρ ^ 2 / (c * Real.sqrt L)) * u ^ ((3 : ℝ) / 2) =
      (ρ * u) ^ 2 / (c * Real.sqrt (L * u)) := by
  have h1 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h2 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  rw [Real.sqrt_mul hL.le u, mul_pow]
  calc (ρ ^ 2 / (c * Real.sqrt L)) * u ^ ((3 : ℝ) / 2)
      = (ρ ^ 2 * (u ^ ((3 : ℝ) / 2) * Real.sqrt u)) /
          (c * (Real.sqrt L * Real.sqrt u)) := by field_simp
    _ = ρ ^ 2 * u ^ 2 / (c * (Real.sqrt L * Real.sqrt u)) := by
        rw [rpow_three_halves_mul_sqrt hu]

private lemma grad_ne_zero_of_mem_nonContract {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε ρ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {k m : ℕ}
    (hm : m ∈ nonContractAllFinset f (multilevelSeq f L R σ ε x₀) R σ ε ρ k) :
    ∇ f (multilevelSeq f L R σ ε x₀ m) ≠ 0 := by
  intro hg0
  set x := multilevelSeq f L R σ ε x₀
  have hx_eq : x (m + 1) = x m :=
    (multilevelSeq_succ f L R σ ε x₀ m).trans (multilevelStep_of_grad_eq_zero f L R σ ε hg0)
  rcases (mem_nonContractAllFinset_iff f x R σ ε ρ k m).mp hm with ⟨i, hmi⟩ | hmf
  · have hnc := ((mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mp hmi).2
    rw [hx_eq, hg0, map_zero, norm_zero, mul_zero] at hnc
    exact lt_irrefl 0 hnc
  · have hnc := ((mem_nonContractFineFinset_iff f x R σ ε ρ k m).mp hmf).2
    rw [hx_eq, hg0, norm_zero, mul_zero] at hnc
    exact lt_irrefl 0 hnc

private lemma grad_decrease_on_nonContract {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (hℓ : 0 < ℓ) {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε ρ : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hρ0 : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k m : ℕ}
    (hm : m ∈ nonContractAllFinset f (multilevelSeq f L R σ ε x₀) R σ ε ρ k) :
    let x := multilevelSeq f L R σ ε x₀
    let ζ := maxOpNorm hℓ R
    Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2) ≤
      f (x m) - f (x (m + 1)) := by
  intro x ζ
  have hζ_pos : 0 < ζ := maxOpNorm_pos hℓ R hσ0 hσω
  have hg_ne : ∇ f (x m) ≠ 0 := grad_ne_zero_of_mem_nonContract hm
  have hg_pos : 0 < ‖∇ f (x m)‖ := norm_pos_iff.mpr hg_ne
  rcases (mem_nonContractAllFinset_iff f x R σ ε ρ k m).mp hm with ⟨i, hmi⟩ | hmf
  · obtain ⟨hmc, hnc⟩ := (mem_nonContractCoarseFinset_iff f x R σ ε i ρ k m).mp hmi
    have hm_coarse := ((mem_multilevelCoarseFinset_iff f x R σ ε i k m).mp hmc).2
    obtain ⟨hσg, _⟩ := (isLevelEligible_iff f R σ ε i (x m)).mp hm_coarse.1
    set u := ‖(R i).toEuclideanLin (∇ f (x m))‖
    set u_next := ‖(R i).toEuclideanLin (∇ f (x (m + 1)))‖
    set ω := ‖R i‖
    have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hσ0 hg_pos) hσg
    have hdesc : u_next ^ 2 / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) ≤ f (x m) - f (x (m + 1)) := by
      dsimp only [u_next, u, ω, x]
      rw [multilevelSeq_succ, multilevelStep_eq_coarseStep hm_coarse]
      exact coarseStep_sub_ge hf hconv hL hlip (R i) (norm_pos_iff.mp hu_pos)
    have hω_pos : 0 < ω := hσ0.trans (hσω i)
    have hω_le : ω ≤ ζ := le_maxOpNorm hℓ R i
    have hconst_eq : Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) =
        (ρ ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L / 2))) * σ ^ ((3 : ℝ) / 2) := by
      have hsq : (Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3))) ^ 2 =
          ((ρ ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L / 2))) * σ ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hσ3 : (σ ^ ((3 : ℝ) / 2)) ^ 2 = σ ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]; norm_num
        rw [hσ3]; field_simp; ring
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
    have hpow_le : σ ^ ((3 : ℝ) / 2) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2) ≤ u ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow hσ0.le hg_pos.le]
      exact Real.rpow_le_rpow (by positivity) hσg (by positivity)
    have hmid_eq := mul_rpow_three_halves_eq (ρ := ρ) (c := 8) (L := ζ ^ 3 * L / 2)
      (by positivity) hu_pos
    rw [show ζ ^ 3 * L / 2 * u = ζ ^ 3 * L * u / 2 by ring] at hmid_eq
    have hdiv_le : (ρ * u) ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L * u / 2)) ≤
        u_next ^ 2 / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) := by
      have hden_le : 8 * Real.sqrt (ω ^ 3 * L * u / 2) ≤ 8 * Real.sqrt (ζ ^ 3 * L * u / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        nlinarith [pow_le_pow_left₀ hω_pos.le hω_le 3, mul_pos hL hu_pos]
      exact div_le_div₀ (sq_nonneg u_next) (pow_le_pow_left₀ (by positivity) hnc.le 2)
        (by positivity) hden_le
    calc Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2)
        = (ρ ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L / 2))) *
            (σ ^ ((3 : ℝ) / 2) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2)) := by rw [hconst_eq, mul_assoc]
      _ ≤ (ρ ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L / 2))) * u ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (ρ * u) ^ 2 / (8 * Real.sqrt (ζ ^ 3 * L * u / 2)) := hmid_eq
      _ ≤ u_next ^ 2 / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) := hdiv_le
      _ ≤ f (x m) - f (x (m + 1)) := hdesc
  · obtain ⟨hmf_set, hnc⟩ := (mem_nonContractFineFinset_iff f x R σ ε ρ k m).mp hmf
    have hm_fine := ((mem_multilevelFineFinset_iff f x R σ ε k m).mp hmf_set).2
    have hdesc := multilevel_fine_sub_ge hf hconv hL hlip hm_fine hg_ne
    set v := ‖∇ f (x m)‖
    set v_next := ‖∇ f (x (m + 1))‖
    change v_next ^ 2 / (6 * Real.sqrt (L * v / 2)) ≤ f (x m) - f (x (m + 1)) at hdesc
    have hconst_le :
        Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) ≤ ρ ^ 2 / (6 * Real.sqrt (L / 2)) := by
      have hσ_le : σ ≤ ζ := (hσω ⟨0, hℓ⟩).le.trans (le_maxOpNorm hℓ R ⟨0, hℓ⟩)
      have hsq_le : ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3) ≤ (ρ ^ 2 / (6 * Real.sqrt (L / 2))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3) ≤ ρ ^ 4 * ζ ^ 3 / (32 * L * ζ ^ 3) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0.le hσ_le 3) (by positivity))
            (by positivity)
        have h2 : ρ ^ 4 * ζ ^ 3 / (32 * L * ζ ^ 3) = ρ ^ 4 / (32 * L) := by field_simp
        have h3 : ρ ^ 4 / (32 * L) ≤ (ρ ^ 2) ^ 2 / (6 ^ 2 * (L / 2)) := by
          rw [show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        exact h1.trans (h2.trans_le h3)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
    have hmid_eq := mul_rpow_three_halves_eq (ρ := ρ) (c := 6) (L := L / 2)
      (by positivity) hg_pos
    rw [show L / 2 * v = L * v / 2 by ring] at hmid_eq
    have hdiv_le : (ρ * v) ^ 2 / (6 * Real.sqrt (L * v / 2)) ≤
        v_next ^ 2 / (6 * Real.sqrt (L * v / 2)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnc.le 2) (by positivity)
    calc Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) * v ^ ((3 : ℝ) / 2)
        ≤ (ρ ^ 2 / (6 * Real.sqrt (L / 2))) * v ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hg_pos.le _)
      _ = (ρ * v) ^ 2 / (6 * Real.sqrt (L * v / 2)) := hmid_eq
      _ ≤ v_next ^ 2 / (6 * Real.sqrt (L * v / 2)) := hdiv_le
      _ ≤ f (x m) - f (x (m + 1)) := hdesc

/-- Strict positivity of $C_\ell$ and sublinear $\mathcal{O}(k^{-2})$ convergence bound when the
non-contraction set $\mathcal{I}_\ell^k(\rho)$ has cardinality strictly greater than $\theta k$. -/
theorem multilevel_case_II {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖)
    {ρ θ : ℝ} (hρ0 : 0 < ρ) (hθ0 : 0 < θ)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star)
    {k : ℕ} (hk : θ * (k : ℝ) <
      (nonContractAllFinset f (multilevelSeq f L R σ ε x₀) R σ ε ρ k).card) :
    let ζ := maxOpNorm hℓ R
    let D := sublevelRadius f x₀ x_star
    let C_l := Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3 * D ^ 3))
    0 < C_l ∧
      f (multilevelSeq f L R σ ε x₀ k) - f x_star ≤
        1 / (C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) := by
  intro ζ D C_l
  set x := multilevelSeq f L R σ ε x₀
  set S := nonContractAllFinset f x R σ ε ρ k
  set τ := S.card
  have hτ : 1 ≤ τ := Nat.cast_pos.mp
    (lt_of_le_of_lt (mul_nonneg hθ0.le (Nat.cast_nonneg k)) hk)
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hτ
  have hD_pos : 0 < D := by
    have hg_ne := grad_ne_zero_of_mem_nonContract hm₀
    have hg_star := gradient_eq_zero_of_isMinOn (hf.differentiable (by simp) x_star) hx_min
    have hxm_ne : x m₀ ≠ x_star := fun heq ↦
      hg_ne (by dsimp only [x] at heq; rw [heq]; exact hg_star)
    have hnorm_pos : 0 < ‖x m₀ - x_star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxm_ne)
    exact hnorm_pos.trans_le (norm_sub_le_sublevelRadius hf.continuous hbd x_star
      (multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m₀))
  have hζ_pos : 0 < ζ := maxOpNorm_pos hℓ R hσ0 hσω
  have hC_pos : 0 < C_l := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hC_pos, ?_⟩
  have hanti : Antitone fun j ↦ f (x j) - f x_star :=
    fun a b hab ↦ sub_le_sub_right (antitone_multilevelSeq hf hconv hL hlip R σ ε x₀ hab) _
  have hgap_nn : ∀ j, 0 ≤ f (x j) - f x_star := fun j ↦
    sub_nonneg.mpr (hx_min (Set.mem_univ (x j)))
  have hS_sub : S ⊆ Finset.range k := nonContractAllFinset_subset_range f x R σ ε ρ k
  have hstep : ∀ m ∈ S,
      C_l * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
        (f (x m) - f x_star) - (f (x (m + 1)) - f x_star) := by
    intro m hm
    have hdesc_grad := grad_decrease_on_nonContract hf hconv hL hlip hℓ hσ0 hσω hρ0 x₀ hm
    rcases eq_or_lt_of_le (hgap_nn m) with hΔ0 | hΔ_pos
    · rw [← hΔ0, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), mul_zero]
      linarith [multilevelSeq_monotone hf hconv hL hlip R σ ε x₀ m]
    · have hm_mem := multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m
      have hconv_gap := sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star hm_mem
      have hg_ge : (f (x m) - f x_star) / D ≤ ‖∇ f (x m)‖ :=
        (div_le_iff₀ hD_pos).mpr (by linarith)
      have hpow_ge : ((f (x m) - f x_star) / D) ^ ((3 : ℝ) / 2) ≤
          ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hg_ge (by positivity)
      have hC_split :
          C_l * D ^ ((3 : ℝ) / 2) = Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) := by
        have hsq : (C_l * D ^ ((3 : ℝ) / 2)) ^ 2 =
            (Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3))) ^ 2 := by
          rw [mul_pow]
          change (Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3 * D ^ 3))) ^ 2 *
            (D ^ ((3 : ℝ) / 2)) ^ 2 = (Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3))) ^ 2
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hD3 : (D ^ ((3 : ℝ) / 2)) ^ 2 = D ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
          rw [hD3]; field_simp
        exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
      have hD_rpow_pos : 0 < D ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hD_pos _
      have hΔ_pow : C_l * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
          Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2) := by
        calc C_l * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)
            = (C_l * D ^ ((3 : ℝ) / 2)) *
                ((f (x m) - f x_star) ^ ((3 : ℝ) / 2) / D ^ ((3 : ℝ) / 2)) := by
              rw [mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hD_rpow_pos.ne']
          _ = Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) *
                ((f (x m) - f x_star) / D) ^ ((3 : ℝ) / 2) := by
              rw [hC_split, Real.div_rpow hΔ_pos.le hD_pos.le]
          _ ≤ Real.sqrt (ρ ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3)) * ‖∇ f (x m)‖ ^ ((3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hpow_ge (Real.sqrt_nonneg _)
      linarith
  have hrate := recurrence_of_finset hanti hgap_nn hS_sub hτ hC_pos hstep
  have hden_le : C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 ≤ C_l ^ 2 * (1 + (τ : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg C_l)
  exact hrate.trans (one_div_le_one_div_of_le (by positivity) hden_le)

end LargeNonContract

/-! ### Uniform full-gradient stability across coarse levels -/

section FullGradStability

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- Uniform full-gradient amplification factor across all $\ell$ coarse levels:
$M_{\mathcal{C}^{(\ell)}} = \max\left\{1, \max_{i \in \mathcal{J}} M_{\mathcal{C}_i}\right\}$. -/
noncomputable def multilevelGradBound (hℓ : 0 < ℓ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) : ℝ :=
  max 1 ((Finset.univ : Finset (Fin ℓ)).sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    (fun i ↦ coarseGradBound f x₀ L ε (R i)))

theorem multilevelGradBound_def (hℓ : 0 < ℓ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    multilevelGradBound hℓ f x₀ L ε R =
      max 1 ((Finset.univ : Finset (Fin ℓ)).sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
        (fun i ↦ coarseGradBound f x₀ L ε (R i))) := rfl

/-- `multilevelGradBound` is at least `1`. -/
theorem one_le_multilevelGradBound (hℓ : 0 < ℓ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    1 ≤ multilevelGradBound hℓ f x₀ L ε R := le_max_left 1 _

/-- Each per-level bound `coarseGradBound f x₀ L ε (R i)` is at most
`multilevelGradBound hℓ f x₀ L ε R`. -/
theorem le_multilevelGradBound (hℓ : 0 < ℓ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (i : Fin ℓ) :
    coarseGradBound f x₀ L ε (R i) ≤ multilevelGradBound hℓ f x₀ L ε R :=
  (Finset.le_sup' (fun j ↦ coarseGradBound f x₀ L ε (R j)) (Finset.mem_univ i)).trans
    (le_max_right _ _)

/-- Uniform full-gradient stability bound
$\|\nabla f(x_{m+1})\| \le M_{\mathcal{C}^{(\ell)}} \|\nabla f(x_m)\|$ at any coarse iteration
$m \in \mathcal{C}^{(\ell)}$. -/
theorem norm_grad_succ_le_multilevelGradBound (hℓ : 0 < ℓ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : m ∈ multilevelAllCoarse f (multilevelSeq f L R σ ε x₀) R σ ε) :
    ‖∇ f (multilevelSeq f L R σ ε x₀ (m + 1))‖ ≤
      multilevelGradBound hℓ f x₀ L ε R * ‖∇ f (multilevelSeq f L R σ ε x₀ m)‖ := by
  obtain ⟨i, hi⟩ := (mem_multilevelAllCoarse_iff _ _ _ _ _ _).mp hm
  have hlow := (mem_multilevelCoarseSet_iff _ _ _ _ _ _ _).mp hi
  have hRε := ((isLevelEligible_iff f R σ ε i _).mp hlow.1).2
  have hm_mem := multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m
  rw [multilevelSeq_succ, multilevelStep_eq_coarseStep hlow]
  exact (norm_grad_coarseStep_le hf hconv hbd hL hlip (R i) hε hm_mem hRε).trans
    (mul_le_mul_of_nonneg_right (le_multilevelGradBound hℓ f x₀ L ε R i) (norm_nonneg _))

end FullGradStability

end Papers.arxiv_2610_35195
