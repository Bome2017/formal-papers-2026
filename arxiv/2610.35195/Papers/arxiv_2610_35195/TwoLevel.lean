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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2610_35195.RegularizedStep
public import Papers.arxiv_2610_35195.Setup

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Level Gradient-Regularized Newton Method and Coarse-Only Convergence

Formalization under standard Lean axioms of the two-level gradient-regularized Newton method
(TLRN) for unconstrained convex optimization with Lipschitz-continuous Hessians and its global
convergence when restricted to coarse updates:

1. **Algorithm 2.1 and iteration index sets**: coarse-level eligibility predicate
   `isTwoLevelCoarse`, two-level update `twoLevelStep`, iterate sequences `twoLevelSeq` and
   `coarseOnlySeq`, and finite prefix / non-contraction finsets (`twoLevelCoarseFinset`,
   `twoLevelFineFinset`, `twoLevelNonContractCoarseFinset`, `twoLevelNonContractFineFinset`,
   `twoLevelNonContractFinset`).
2. **Descent, monotonicity, and levelwise stability**: one-step objective decrease bounds on coarse
   and fine iterations (Lemma 2.1), non-increasing objective values along `twoLevelSeq` and
   `coarseOnlySeq` (Corollary 2.2), sublevel-set invariance, and reduced/full gradient stability.
3. **Coarse-only global convergence**: explicit $\sigma^{-3}$-proportional polynomial bound
   `twoLevel_coarse_poly_bound` and asymptotic $\mathcal{O}(k^{-2})$ convergence rate
   `twoLevel_coarse_rate` (Proposition 2.3).

## Main declarations

- `Papers.arxiv_2610_35195.isTwoLevelCoarse`, `Papers.arxiv_2610_35195.twoLevelStep`,
  `Papers.arxiv_2610_35195.twoLevelSeq`, `Papers.arxiv_2610_35195.coarseOnlySeq`.
- `Papers.arxiv_2610_35195.twoLevelSeq_coarse_sub_ge`,
  `Papers.arxiv_2610_35195.twoLevelSeq_fine_sub_ge`,
  `Papers.arxiv_2610_35195.twoLevelSeq_monotone`,
  `Papers.arxiv_2610_35195.antitone_twoLevelSeq`.
- `Papers.arxiv_2610_35195.twoLevel_coarse_poly_bound`,
  `Papers.arxiv_2610_35195.twoLevel_coarse_rate`.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 2.0: `isTwoLevelCoarse`, `twoLevelStep`,
  `twoLevelSeq`, `coarseOnlySeq`, `twoLevelCoarseFinset`, `twoLevelFineFinset`,
  `twoLevelNonContractCoarseFinset`, `twoLevelNonContractFineFinset`, `twoLevelNonContractFinset`.
- Section 2.0, Lemma 2.1 & Corollary 2.2:
  `twoLevelSeq_coarse_sub_ge`, `twoLevelSeq_fine_sub_ge`, `twoLevelSeq_monotone`,
  `antitone_twoLevelSeq`, `twoLevelSeq_mem_sublevelSet`, `twoLevelSeq_coarse_grad_le`,
  `twoLevelSeq_fine_grad_le`, `coarseOnlySeq_monotone`, `antitone_coarseOnlySeq`,
  `coarseOnlySeq_mem_sublevelSet`.
- Section 2.1, Proposition 2.3: `twoLevel_coarse_poly_bound`,
  `twoLevel_coarse_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Two-level algorithm, iterate sequences, and index partitions -/

section TwoLevelDefinitions

variable {d n : ℕ}

/-- Coarse-level eligibility predicate for a two-level regularized Newton step:
$\sigma \|\nabla f(x)\| \le \|R \nabla f(x)\|$ and $\varepsilon \le \|R \nabla f(x)\|$. -/
def isTwoLevelCoarse (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin d) (Fin n) ℝ)
    (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  σ * ‖∇ f x‖ ≤ ‖R.toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖R.toEuclideanLin (∇ f x)‖

theorem isTwoLevelCoarse_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin d) (Fin n) ℝ)
    (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    isTwoLevelCoarse f R σ ε x =
      (σ * ‖∇ f x‖ ≤ ‖R.toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖R.toEuclideanLin (∇ f x)‖) := rfl

theorem isTwoLevelCoarse_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : Matrix (Fin d) (Fin n) ℝ)
    (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    isTwoLevelCoarse f R σ ε x ↔
      σ * ‖∇ f x‖ ≤ ‖R.toEuclideanLin (∇ f x)‖ ∧ ε ≤ ‖R.toEuclideanLin (∇ f x)‖ := Iff.rfl

/-- One iteration of the two-level gradient-regularized Newton method: performs `coarseStep`
when `isTwoLevelCoarse` holds and `fineStep` otherwise. -/
noncomputable def twoLevelStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  @ite _ (isTwoLevelCoarse f R σ ε x) (Classical.propDecidable _)
    (coarseStep f L R x) (fineStep f L x)

theorem twoLevelStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    twoLevelStep f L R σ ε x =
      @ite _ (isTwoLevelCoarse f R σ ε x) (Classical.propDecidable _)
        (coarseStep f L R x) (fineStep f L x) := rfl

/-- When `isTwoLevelCoarse` holds at `x`, `twoLevelStep` reduces to `coarseStep`. -/
theorem twoLevelStep_of_coarse {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : Matrix (Fin d) (Fin n) ℝ} {σ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : isTwoLevelCoarse f R σ ε x) :
    twoLevelStep f L R σ ε x = coarseStep f L R x := by
  rw [twoLevelStep_def]
  exact ite_eq_left_of_eq_true (coarseStep f L R x) (fineStep f L x) (eq_true h)

/-- When `isTwoLevelCoarse` fails at `x`, `twoLevelStep` reduces to `fineStep`. -/
theorem twoLevelStep_of_fine {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {R : Matrix (Fin d) (Fin n) ℝ} {σ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ¬ isTwoLevelCoarse f R σ ε x) :
    twoLevelStep f L R σ ε x = fineStep f L x := by
  rw [twoLevelStep_def]
  exact ite_eq_right_of_eq_false (coarseStep f L R x) (fineStep f L x) (eq_false h)

/-- At a stationary point $\nabla f(x) = 0$, `twoLevelStep` leaves `x` fixed. -/
theorem twoLevelStep_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∇ f x = 0) :
    twoLevelStep f L R σ ε x = x := by
  by_cases h : isTwoLevelCoarse f R σ ε x
  · rw [twoLevelStep_of_coarse h]
    exact coarseStep_of_toEuclideanLin_grad_eq_zero f L R (by simp [hg])
  · rw [twoLevelStep_of_fine h]
    exact fineStep_of_grad_eq_zero f L hg

/-- Sequence of iterates generated by the two-level gradient-regularized Newton method. -/
noncomputable def twoLevelSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ (fun _ x ↦ twoLevelStep f L R σ ε x)

theorem twoLevelSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    twoLevelSeq f L R σ ε x₀ = Nat.rec x₀ (fun _ x ↦ twoLevelStep f L R σ ε x) := rfl

@[simp, grind =]
theorem twoLevelSeq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    twoLevelSeq f L R σ ε x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem twoLevelSeq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelSeq f L R σ ε x₀ (k + 1) =
      twoLevelStep f L R σ ε (twoLevelSeq f L R σ ε x₀ k) := rfl

/-- Stationary points are absorbing for `twoLevelSeq`: once $\nabla f(x_k) = 0$, all subsequent
iterates equal $x_k$. -/
theorem twoLevelSeq_eq_of_grad_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hg : ∇ f (twoLevelSeq f L R σ ε x₀ k) = 0) {m : ℕ} (hkm : k ≤ m) :
    twoLevelSeq f L R σ ε x₀ m = twoLevelSeq f L R σ ε x₀ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih =>
    rw [twoLevelSeq_succ, ih]
    exact twoLevelStep_of_grad_eq_zero L R σ ε hg

/-- Sequence of iterates generated by applying the coarse regularized Newton step at every
iteration. -/
noncomputable def coarseOnlySeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.rec x₀ (fun _ x ↦ coarseStep f L R x)

theorem coarseOnlySeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    coarseOnlySeq f L R x₀ = Nat.rec x₀ (fun _ x ↦ coarseStep f L R x) := rfl

@[simp, grind =]
theorem coarseOnlySeq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    coarseOnlySeq f L R x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem coarseOnlySeq_succ (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    coarseOnlySeq f L R x₀ (k + 1) = coarseStep f L R (coarseOnlySeq f L R x₀ k) := rfl

/-- Indices in `{0, ..., k - 1}` where `twoLevelSeq` takes a coarse step
($\mathcal{C}^k = \mathcal{C} \cap \{0, \ldots, k - 1\}$). -/
noncomputable def twoLevelCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ (fun m ↦ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
    (Classical.decPred _) (Finset.range k)

theorem twoLevelCoarseFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelCoarseFinset f L R σ ε x₀ k =
      @Finset.filter ℕ (fun m ↦ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
        (Classical.decPred _) (Finset.range k) := rfl

@[simp, grind =]
theorem mem_twoLevelCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k m : ℕ) :
    m ∈ twoLevelCoarseFinset f L R σ ε x₀ k ↔
      m < k ∧ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m) := by
  rw [twoLevelCoarseFinset_def, @Finset.mem_filter _ _ (Classical.decPred _) _ _,
    Finset.mem_range]

/-- Indices in `{0, ..., k - 1}` where `twoLevelSeq` takes a fine step
($\mathcal{F}^k = \mathcal{F} \cap \{0, \ldots, k - 1\}$). -/
noncomputable def twoLevelFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ (fun m ↦ ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
    (Classical.decPred _) (Finset.range k)

theorem twoLevelFineFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelFineFinset f L R σ ε x₀ k =
      @Finset.filter ℕ (fun m ↦ ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
        (Classical.decPred _) (Finset.range k) := rfl

@[simp, grind =]
theorem mem_twoLevelFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k m : ℕ) :
    m ∈ twoLevelFineFinset f L R σ ε x₀ k ↔
      m < k ∧ ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m) := by
  rw [twoLevelFineFinset_def, @Finset.mem_filter _ _ (Classical.decPred _) _ _,
    Finset.mem_range]

/-- Coarse step indices in `{0, ..., k - 1}` where the reduced gradient fails to contract by
factor `ρ`: $\|R \nabla f(x_{m+1})\| > \rho \|R \nabla f(x_m)\|$. -/
noncomputable def twoLevelNonContractCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ
    (fun m ↦
      ρ * ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ <
        ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ (m + 1)))‖)
    (Classical.decPred _) (twoLevelCoarseFinset f L R σ ε x₀ k)

theorem twoLevelNonContractCoarseFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k =
      @Finset.filter ℕ
        (fun m ↦
          ρ * ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ <
            ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ (m + 1)))‖)
        (Classical.decPred _) (twoLevelCoarseFinset f L R σ ε x₀ k) := rfl

@[simp, grind =]
theorem mem_twoLevelNonContractCoarseFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k m : ℕ) :
    m ∈ twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k ↔
      m ∈ twoLevelCoarseFinset f L R σ ε x₀ k ∧
        ρ * ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ <
          ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ (m + 1)))‖ := by
  rw [twoLevelNonContractCoarseFinset_def, @Finset.mem_filter _ _ (Classical.decPred _) _ _]

/-- Fine step indices in `{0, ..., k - 1}` where the full gradient fails to contract by factor
`ρ`: $\|\nabla f(x_{m+1})\| > \rho \|\nabla f(x_m)\|$. -/
noncomputable def twoLevelNonContractFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    Finset ℕ :=
  @Finset.filter ℕ
    (fun m ↦
      ρ * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ <
        ‖∇ f (twoLevelSeq f L R σ ε x₀ (m + 1))‖)
    (Classical.decPred _) (twoLevelFineFinset f L R σ ε x₀ k)

theorem twoLevelNonContractFineFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    twoLevelNonContractFineFinset f L R σ ε x₀ ρ k =
      @Finset.filter ℕ
        (fun m ↦
          ρ * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ <
            ‖∇ f (twoLevelSeq f L R σ ε x₀ (m + 1))‖)
        (Classical.decPred _) (twoLevelFineFinset f L R σ ε x₀ k) := rfl

@[simp, grind =]
theorem mem_twoLevelNonContractFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k m : ℕ) :
    m ∈ twoLevelNonContractFineFinset f L R σ ε x₀ ρ k ↔
      m ∈ twoLevelFineFinset f L R σ ε x₀ k ∧
        ρ * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ <
          ‖∇ f (twoLevelSeq f L R σ ε x₀ (m + 1))‖ := by
  rw [twoLevelNonContractFineFinset_def, @Finset.mem_filter _ _ (Classical.decPred _) _ _]

/-- Union
$\mathcal{I}^k(\rho) = \mathcal{I}_{\mathcal{C}}^k(\rho) \cup \mathcal{I}_{\mathcal{F}}^k(\rho)$
of non-contractive coarse and fine step indices in `{0, ..., k - 1}`. -/
noncomputable def twoLevelNonContractFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    Finset ℕ :=
  twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k ∪
    twoLevelNonContractFineFinset f L R σ ε x₀ ρ k

theorem twoLevelNonContractFinset_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    twoLevelNonContractFinset f L R σ ε x₀ ρ k =
      twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k ∪
        twoLevelNonContractFineFinset f L R σ ε x₀ ρ k := rfl

@[simp, grind =]
theorem mem_twoLevelNonContractFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k m : ℕ) :
    m ∈ twoLevelNonContractFinset f L R σ ε x₀ ρ k ↔
      m ∈ twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k ∨
        m ∈ twoLevelNonContractFineFinset f L R σ ε x₀ ρ k := by
  rw [twoLevelNonContractFinset_def, Finset.mem_union]

theorem twoLevelCoarseFinset_subset_range (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelCoarseFinset f L R σ ε x₀ k ⊆ Finset.range k := by
  intro m hm
  exact Finset.mem_range.mpr (mem_twoLevelCoarseFinset f L R σ ε x₀ k m |>.mp hm).1

theorem twoLevelFineFinset_subset_range (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelFineFinset f L R σ ε x₀ k ⊆ Finset.range k := by
  intro m hm
  exact Finset.mem_range.mpr (mem_twoLevelFineFinset f L R σ ε x₀ k m |>.mp hm).1

theorem disjoint_twoLevelCoarseFinset_twoLevelFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    Disjoint (twoLevelCoarseFinset f L R σ ε x₀ k) (twoLevelFineFinset f L R σ ε x₀ k) := by
  rw [Finset.disjoint_left]
  intro m hmC hmF
  exact (mem_twoLevelFineFinset f L R σ ε x₀ k m |>.mp hmF).2
    (mem_twoLevelCoarseFinset f L R σ ε x₀ k m |>.mp hmC).2

theorem twoLevelCoarseFinset_union_twoLevelFineFinset (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    twoLevelCoarseFinset f L R σ ε x₀ k ∪ twoLevelFineFinset f L R σ ε x₀ k =
      Finset.range k := by
  ext m
  simp only [Finset.mem_union, mem_twoLevelCoarseFinset, mem_twoLevelFineFinset, Finset.mem_range]
  tauto

theorem card_twoLevelCoarseFinset_add_card_twoLevelFineFinset
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (twoLevelCoarseFinset f L R σ ε x₀ k).card +
        (twoLevelFineFinset f L R σ ε x₀ k).card = k := by
  rw [← Finset.card_union_of_disjoint
    (disjoint_twoLevelCoarseFinset_twoLevelFineFinset f L R σ ε x₀ k),
    twoLevelCoarseFinset_union_twoLevelFineFinset, Finset.card_range]

theorem twoLevelNonContractCoarseFinset_subset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k ⊆
      twoLevelCoarseFinset f L R σ ε x₀ k := by
  intro m hm
  exact (mem_twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k m |>.mp hm).1

theorem twoLevelNonContractFineFinset_subset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    twoLevelNonContractFineFinset f L R σ ε x₀ ρ k ⊆
      twoLevelFineFinset f L R σ ε x₀ k := by
  intro m hm
  exact (mem_twoLevelNonContractFineFinset f L R σ ε x₀ ρ k m |>.mp hm).1

theorem twoLevelNonContractFinset_subset_range (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    twoLevelNonContractFinset f L R σ ε x₀ ρ k ⊆ Finset.range k := by
  rw [twoLevelNonContractFinset_def]
  exact Finset.union_subset
    ((twoLevelNonContractCoarseFinset_subset f L R σ ε x₀ ρ k).trans
      (twoLevelCoarseFinset_subset_range f L R σ ε x₀ k))
    ((twoLevelNonContractFineFinset_subset f L R σ ε x₀ ρ k).trans
      (twoLevelFineFinset_subset_range f L R σ ε x₀ k))

theorem disjoint_twoLevelNonContractCoarseFinset_twoLevelNonContractFineFinset
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (k : ℕ) :
    Disjoint (twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k)
      (twoLevelNonContractFineFinset f L R σ ε x₀ ρ k) :=
  (disjoint_twoLevelCoarseFinset_twoLevelFineFinset f L R σ ε x₀ k).mono
    (twoLevelNonContractCoarseFinset_subset f L R σ ε x₀ ρ k)
    (twoLevelNonContractFineFinset_subset f L R σ ε x₀ ρ k)

theorem card_twoLevelNonContractFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    (twoLevelNonContractFinset f L R σ ε x₀ ρ k).card =
      (twoLevelNonContractCoarseFinset f L R σ ε x₀ ρ k).card +
        (twoLevelNonContractFineFinset f L R σ ε x₀ ρ k).card := by
  rw [twoLevelNonContractFinset_def, Finset.card_union_of_disjoint
    (disjoint_twoLevelNonContractCoarseFinset_twoLevelNonContractFineFinset f L R σ ε x₀ ρ k)]

theorem card_twoLevelNonContractFinset_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    (twoLevelNonContractFinset f L R σ ε x₀ ρ k).card ≤ k := by
  calc (twoLevelNonContractFinset f L R σ ε x₀ ρ k).card
      ≤ (Finset.range k).card :=
        Finset.card_le_card (twoLevelNonContractFinset_subset_range f L R σ ε x₀ ρ k)
    _ = k := Finset.card_range k

theorem card_sdiff_twoLevelNonContractFinset (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (k : ℕ) :
    (Finset.range k \ twoLevelNonContractFinset f L R σ ε x₀ ρ k).card +
        (twoLevelNonContractFinset f L R σ ε x₀ ρ k).card = k := by
  have h := Finset.card_sdiff_add_card_eq_card
    (twoLevelNonContractFinset_subset_range f L R σ ε x₀ ρ k)
  rwa [Finset.card_range] at h

end TwoLevelDefinitions

/-! ### Descent, monotonicity, and levelwise stability along sequences -/

section TwoLevelDescent

variable {d n : ℕ}

/-- One-step function-value decrease on a coarse iteration of `twoLevelSeq`. -/
theorem twoLevelSeq_coarse_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin n)) {m : ℕ}
    (hm : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m)) :
    ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ (m + 1)))‖ ^ 2 /
        (8 * Real.sqrt (‖R‖ ^ 3 * L *
          ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ m))‖ / 2)) ≤
      f (twoLevelSeq f L R σ ε x₀ m) - f (twoLevelSeq f L R σ ε x₀ (m + 1)) := by
  rw [twoLevelSeq_succ, twoLevelStep_of_coarse hm]
  exact coarseStep_sub_ge hf hconv hL hlip R (norm_pos_iff.mp (hε.trans_le hm.2))

/-- One-step function-value decrease on a non-stationary fine iteration of `twoLevelSeq`. -/
theorem twoLevelSeq_fine_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {m : ℕ}
    (hm : ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ m))
    (hg : ∇ f (twoLevelSeq f L R σ ε x₀ m) ≠ 0) :
    ‖∇ f (twoLevelSeq f L R σ ε x₀ (m + 1))‖ ^ 2 /
        (6 * Real.sqrt (L * ‖∇ f (twoLevelSeq f L R σ ε x₀ m)‖ / 2)) ≤
      f (twoLevelSeq f L R σ ε x₀ m) - f (twoLevelSeq f L R σ ε x₀ (m + 1)) := by
  rw [twoLevelSeq_succ, twoLevelStep_of_fine hm]
  exact fineStep_sub_ge hf hconv hL hlip hg

/-- One-step monotonicity of objective values along `twoLevelSeq`. -/
theorem twoLevelSeq_monotone {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (twoLevelSeq f L R σ ε x₀ (k + 1)) ≤ f (twoLevelSeq f L R σ ε x₀ k) := by
  rw [twoLevelSeq_succ]
  by_cases hk : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ k)
  · rw [twoLevelStep_of_coarse hk]
    exact coarseStep_monotone hf hconv hL hlip R _
  · rw [twoLevelStep_of_fine hk]
    exact fineStep_monotone hf hconv hL hlip _

/-- Non-increasing property of objective values along `twoLevelSeq`. -/
theorem antitone_twoLevelSeq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone fun k ↦ f (twoLevelSeq f L R σ ε x₀ k) :=
  antitone_nat_of_succ_le (twoLevelSeq_monotone hf hconv hL hlip R σ ε x₀)

/-- Every iterate of `twoLevelSeq` remains in the initial sublevel set $\mathcal{L}(x_0)$. -/
theorem twoLevelSeq_mem_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    twoLevelSeq f L R σ ε x₀ k ∈ sublevelSet f x₀ := by
  rw [mem_sublevelSet_iff, ← twoLevelSeq_zero f L R σ ε x₀]
  exact antitone_twoLevelSeq hf hconv hL hlip R σ ε x₀ (Nat.zero_le k)

/-- Reduced-gradient stability on coarse steps of `twoLevelSeq`. -/
theorem twoLevelSeq_coarse_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ k)) :
    ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ (k + 1)))‖ ≤
      2 * ‖R.toEuclideanLin (∇ f (twoLevelSeq f L R σ ε x₀ k))‖ := by
  rw [twoLevelSeq_succ, twoLevelStep_of_coarse hk]
  exact coarseStep_norm_toEuclideanLin_grad_le hf hconv hL hlip R _

/-- Full-gradient stability on fine steps of `twoLevelSeq`. -/
theorem twoLevelSeq_fine_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (σ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : ¬ isTwoLevelCoarse f R σ ε (twoLevelSeq f L R σ ε x₀ k)) :
    ‖∇ f (twoLevelSeq f L R σ ε x₀ (k + 1))‖ ≤
      2 * ‖∇ f (twoLevelSeq f L R σ ε x₀ k)‖ := by
  rw [twoLevelSeq_succ, twoLevelStep_of_fine hk]
  exact fineStep_norm_grad_le hf hconv hL hlip _

/-- One-step monotonicity of objective values along `coarseOnlySeq`. -/
theorem coarseOnlySeq_monotone {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (coarseOnlySeq f L R x₀ (k + 1)) ≤ f (coarseOnlySeq f L R x₀ k) := by
  rw [coarseOnlySeq_succ]
  exact coarseStep_monotone hf hconv hL hlip R _

/-- Non-increasing property of objective values along `coarseOnlySeq`. -/
theorem antitone_coarseOnlySeq {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone fun k ↦ f (coarseOnlySeq f L R x₀ k) :=
  antitone_nat_of_succ_le (coarseOnlySeq_monotone hf hconv hL hlip R x₀)

/-- Every iterate of `coarseOnlySeq` remains in the initial sublevel set $\mathcal{L}(x_0)$. -/
theorem coarseOnlySeq_mem_sublevelSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    coarseOnlySeq f L R x₀ k ∈ sublevelSet f x₀ := by
  rw [mem_sublevelSet_iff, ← coarseOnlySeq_zero f L R x₀]
  exact antitone_coarseOnlySeq hf hconv hL hlip R x₀ (Nat.zero_le k)

end TwoLevelDescent

/-! ### Coarse-only global convergence (Proposition 2.3) -/

section CoarseOnlyConvergence

variable {d n : ℕ}

private lemma coarseOnly_case2_step {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσω : σ < ‖R‖)
    (hcoarse : ∀ k, σ * ‖∇ f (coarseOnlySeq f L R x₀ k)‖ ≤
      ‖R.toEuclideanLin (∇ f (coarseOnlySeq f L R x₀ k))‖)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star)
    (hD_pos : 0 < sublevelRadius f x₀ x_star) {m : ℕ}
    (hm_lt : (1 / 4 : ℝ) * ‖R.toEuclideanLin (∇ f (coarseOnlySeq f L R x₀ m))‖ <
      ‖R.toEuclideanLin (∇ f (coarseOnlySeq f L R x₀ (m + 1)))‖) :
    ((σ / sublevelRadius f x₀ x_star) ^ ((3 : ℝ) / 2) /
        (128 * Real.sqrt (‖R‖ ^ 3 * L / 2))) *
        (f (coarseOnlySeq f L R x₀ m) - f x_star) ^ ((3 : ℝ) / 2) ≤
      (f (coarseOnlySeq f L R x₀ m) - f x_star) -
        (f (coarseOnlySeq f L R x₀ (m + 1)) - f x_star) := by
  set x : ℕ → EuclideanSpace ℝ (Fin n) := coarseOnlySeq f L R x₀
  set D : ℝ := sublevelRadius f x₀ x_star
  set ω : ℝ := ‖R‖
  have hω_pos : 0 < ω := hσ0.trans hσω
  set u : ℝ := ‖R.toEuclideanLin (∇ f (x m))‖
  have hu_stab : ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ≤ 2 * u := by
    dsimp only [x, u]
    rw [coarseOnlySeq_succ]
    exact coarseStep_norm_toEuclideanLin_grad_le hf hconv hL hlip R _
  have hu_pos : 0 < u := by linarith
  have hgR : R.toEuclideanLin (∇ f (x m)) ≠ 0 := norm_pos_iff.mp hu_pos
  have hdesc : ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ^ 2 /
      (8 * Real.sqrt (ω ^ 3 * L * u / 2)) ≤ f (x m) - f (x (m + 1)) := by
    dsimp only [x, u, ω]
    rw [coarseOnlySeq_succ]
    exact coarseStep_sub_ge hf hconv hL hlip R hgR
  have hsq_ge : (1 / 16 : ℝ) * u ^ 2 ≤ ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ^ 2 := by
    nlinarith
  have hsqrt_split : Real.sqrt (ω ^ 3 * L * u / 2) =
      Real.sqrt (ω ^ 3 * L / 2) * Real.sqrt u := by
    rw [show ω ^ 3 * L * u / 2 = (ω ^ 3 * L / 2) * u by ring, Real.sqrt_mul (by positivity)]
  have hu_rpow : u ^ ((3 : ℝ) / 2) * Real.sqrt u = u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu_pos,
      show (3 : ℝ) / 2 + 1 / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
  have hratio_eq : ((1 / 16 : ℝ) * u ^ 2) / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) =
      u ^ ((3 : ℝ) / 2) / (128 * Real.sqrt (ω ^ 3 * L / 2)) := by
    rw [hsqrt_split, ← hu_rpow]
    have hsqrt_u_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsqrt_u_ne]
    ring
  have hgap_nn : 0 ≤ f (x m) - f x_star := sub_nonneg.mpr (hx_min (Set.mem_univ (x m)))
  have hgap_le : f (x m) - f x_star ≤ D * ‖∇ f (x m)‖ :=
    sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star
      (coarseOnlySeq_mem_sublevelSet hf hconv hL hlip R x₀ m)
  have hu_lower : (σ / D) * (f (x m) - f x_star) ≤ u := by
    have h2 : σ * ‖∇ f (x m)‖ ≤ u := hcoarse m
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    nlinarith
  have hrpow_lower : (σ / D) ^ ((3 : ℝ) / 2) * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
      u ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hgap_nn]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg hσ0.le hD_pos.le) hgap_nn)
      hu_lower (by norm_num)
  have hfinal_m : ((σ / D) ^ ((3 : ℝ) / 2) / (128 * Real.sqrt (ω ^ 3 * L / 2))) *
      (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤ f (x m) - f (x (m + 1)) := by
    calc ((σ / D) ^ ((3 : ℝ) / 2) / (128 * Real.sqrt (ω ^ 3 * L / 2))) *
            (f (x m) - f x_star) ^ ((3 : ℝ) / 2)
        = ((σ / D) ^ ((3 : ℝ) / 2) * (f (x m) - f x_star) ^ ((3 : ℝ) / 2)) /
            (128 * Real.sqrt (ω ^ 3 * L / 2)) := by ring
      _ ≤ u ^ ((3 : ℝ) / 2) / (128 * Real.sqrt (ω ^ 3 * L / 2)) :=
          div_le_div_of_nonneg_right hrpow_lower (by positivity)
      _ = ((1 / 16 : ℝ) * u ^ 2) / (8 * Real.sqrt (ω ^ 3 * L * u / 2)) :=
          hratio_eq.symm
      _ ≤ ‖R.toEuclideanLin (∇ f (x (m + 1)))‖ ^ 2 /
            (8 * Real.sqrt (ω ^ 3 * L * u / 2)) :=
          div_le_div_of_nonneg_right hsq_ge (by positivity)
      _ ≤ f (x m) - f (x (m + 1)) := hdesc
  linarith

/-- Explicit $\sigma^{-3}$-proportional $\mathcal{O}(k^{-2})$ optimality-gap bound for the
coarse-only regularized Newton sequence. -/
theorem twoLevel_coarse_poly_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) :
    ∃ K₀ ≥ 0, ∀ σ : ℝ, 0 < σ → σ < min 1 ‖R‖ →
      (∀ k, σ * ‖∇ f (coarseOnlySeq f L R x₀ k)‖ ≤
        ‖R.toEuclideanLin (∇ f (coarseOnlySeq f L R x₀ k))‖) →
      ∀ k : ℕ, 1 ≤ k →
        f (coarseOnlySeq f L R x₀ k) - f x_star ≤ K₀ / (σ ^ 3 * (k : ℝ) ^ 2) := by
  classical
  set D : ℝ := sublevelRadius f x₀ x_star
  set ω : ℝ := ‖R‖
  have hD_nn : 0 ≤ D := sublevelRadius_nonneg f x₀ x_star
  have hω_nn : 0 ≤ ω := norm_nonneg R
  let K₀ : ℝ := max (5 * ω * D * ‖∇ f x₀‖) (131072 * D ^ 3 * ω ^ 3 * L)
  have hK₀_nn : 0 ≤ K₀ := le_max_of_le_left (by positivity)
  refine ⟨K₀, hK₀_nn, fun σ hσ0 hσ1 hcoarse k hk ↦ ?_⟩
  set x : ℕ → EuclideanSpace ℝ (Fin n) := coarseOnlySeq f L R x₀
  have hσ_lt_one : σ < 1 := lt_of_lt_of_le hσ1 (min_le_left _ _)
  have hσ_lt_ω : σ < ω := lt_of_lt_of_le hσ1 (min_le_right _ _)
  have hω_pos : 0 < ω := hσ0.trans hσ_lt_ω
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgap_nn : ∀ j, 0 ≤ f (x j) - f x_star := fun j ↦
    sub_nonneg.mpr (hx_min (Set.mem_univ (x j)))
  have hgap_le : ∀ j, f (x j) - f x_star ≤ D * ‖∇ f (x j)‖ := fun j ↦
    sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star
      (coarseOnlySeq_mem_sublevelSet hf hconv hL hlip R x₀ j)
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hzero : f (x k) - f x_star ≤ 0 := by
      have h := hgap_le k
      rw [← hD0, zero_mul] at h
      exact h
    exact hzero.trans (by positivity)
  · let Ik : Finset ℕ := (Finset.range k).filter fun m ↦
      (1 / 4 : ℝ) * ‖R.toEuclideanLin (∇ f (x m))‖ <
        ‖R.toEuclideanLin (∇ f (x (m + 1)))‖
    have hIk_sub : Ik ⊆ Finset.range k := Finset.filter_subset _ _
    set τ : ℕ := Ik.card
    by_cases hτ : 2 * τ ≤ k
    · have hV_bound : ‖R.toEuclideanLin (∇ f (x k))‖ ≤
          (1 / 4 : ℝ) ^ (k - τ) * (2 : ℝ) ^ τ * ‖R.toEuclideanLin (∇ f (x 0))‖ := by
        refine seq_bound_of_finset (V := fun m ↦ ‖R.toEuclideanLin (∇ f (x m))‖)
          hIk_sub (q := (1 / 4 : ℝ)) (B := (2 : ℝ))
          (by positivity) (by positivity) (fun m hm hm_notin ↦ ?_) (fun m _ _ ↦ ?_)
        · refine le_of_not_gt fun hlt ↦ hm_notin ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hlt⟩
        · dsimp only [x]
          rw [coarseOnlySeq_succ]
          exact coarseStep_norm_toEuclideanLin_grad_le hf hconv hL hlip R _
      have hpow_rpow : (1 / 4 : ℝ) ^ (k - τ) * (2 : ℝ) ^ τ =
          (2 : ℝ) ^ (3 * (τ : ℝ) - 2 * (k : ℝ)) := by
        have hkτ : τ ≤ k := by omega
        rw [← Real.rpow_natCast (1 / 4 : ℝ) (k - τ), ← Real.rpow_natCast (2 : ℝ) τ,
          show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hkτ]
        congr 1
        ring
      have hexp_le : 3 * (τ : ℝ) - 2 * (k : ℝ) ≤ -(k : ℝ) / 2 := by
        have hτ_real : (2 : ℝ) * (τ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hτ
        linarith
      have hrpow_le : (2 : ℝ) ^ (3 * (τ : ℝ) - 2 * (k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have h2half_le : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ 5 / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hk_pos), mul_comm]
        exact nat_sq_mul_two_rpow_neg_half_le k
      have hx0 : x 0 = x₀ := coarseOnlySeq_zero f L R x₀
      have hRxk : ‖R.toEuclideanLin (∇ f (x k))‖ ≤ (5 / (k : ℝ) ^ 2) * (ω * ‖∇ f x₀‖) := by
        calc ‖R.toEuclideanLin (∇ f (x k))‖
            ≤ (1 / 4 : ℝ) ^ (k - τ) * (2 : ℝ) ^ τ * ‖R.toEuclideanLin (∇ f (x 0))‖ := hV_bound
          _ = (2 : ℝ) ^ (3 * (τ : ℝ) - 2 * (k : ℝ)) * ‖R.toEuclideanLin (∇ f x₀)‖ := by
              rw [hpow_rpow, hx0]
          _ ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) * ‖R.toEuclideanLin (∇ f x₀)‖ :=
              mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg _)
          _ ≤ (5 / (k : ℝ) ^ 2) * ‖R.toEuclideanLin (∇ f x₀)‖ :=
              mul_le_mul_of_nonneg_right h2half_le (norm_nonneg _)
          _ ≤ (5 / (k : ℝ) ^ 2) * (ω * ‖∇ f x₀‖) :=
              mul_le_mul_of_nonneg_left (R.l2_opNorm_mulVec (∇ f x₀)) (by positivity)
      have hgrad_k : ‖∇ f (x k)‖ ≤ ‖R.toEuclideanLin (∇ f (x k))‖ / σ :=
        (le_div_iff₀ hσ0).mpr (by rw [mul_comm]; exact hcoarse k)
      have hσ3_le : σ ^ 3 ≤ σ := by
        have hsq : σ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hinv_σ : 1 / σ ≤ 1 / σ ^ 3 := one_div_le_one_div_of_le (pow_pos hσ0 3) hσ3_le
      have hgap_case1 : f (x k) - f x_star ≤
          (5 * ω * D * ‖∇ f x₀‖) / (σ ^ 3 * (k : ℝ) ^ 2) := by
        calc f (x k) - f x_star
            ≤ D * ‖∇ f (x k)‖ := hgap_le k
          _ ≤ D * (‖R.toEuclideanLin (∇ f (x k))‖ / σ) :=
              mul_le_mul_of_nonneg_left hgrad_k hD_nn
          _ = (1 / σ) * (D * ‖R.toEuclideanLin (∇ f (x k))‖) := by ring
          _ ≤ (1 / σ ^ 3) * (D * ((5 / (k : ℝ) ^ 2) * (ω * ‖∇ f x₀‖))) :=
              mul_le_mul hinv_σ (mul_le_mul_of_nonneg_left hRxk hD_nn)
                (mul_nonneg hD_nn (norm_nonneg _)) (by positivity)
          _ = (5 * ω * D * ‖∇ f x₀‖) / (σ ^ 3 * (k : ℝ) ^ 2) := by ring
      exact hgap_case1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hτ_pos : 1 ≤ τ := by omega
      set C_C : ℝ := (σ / D) ^ ((3 : ℝ) / 2) / (128 * Real.sqrt (ω ^ 3 * L / 2))
      have hC_pos : 0 < C_C := by positivity
      have hanti : Antitone fun j ↦ f (x j) - f x_star :=
        fun a b hab ↦ sub_le_sub_right
          (antitone_coarseOnlySeq hf hconv hL hlip R x₀ hab) (f x_star)
      have hstep : ∀ m ∈ Ik,
          C_C * (f (x m) - f x_star) ^ ((3 : ℝ) / 2) ≤
            (f (x m) - f x_star) - (f (x (m + 1)) - f x_star) := fun m hm ↦
        coarseOnly_case2_step hf hconv hbd hL hlip R hσ0 hσ_lt_ω hcoarse hx_min hD_pos
          (Finset.mem_filter.mp hm).2
      have hrec := recurrence_of_finset hanti hgap_nn hIk_sub hτ_pos hC_pos hstep
      have hC_sq : C_C ^ 2 = σ ^ 3 / (8192 * D ^ 3 * ω ^ 3 * L) := by
        have hrpow_sq : ((σ / D) ^ ((3 : ℝ) / 2)) ^ 2 = σ ^ 3 / D ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℝ) by norm_num,
            show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
        simp only [C_C]
        rw [div_pow, hrpow_sq, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hτ_real : (k : ℝ) < 2 * (τ : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hτ
      have hden_ge : (k : ℝ) ^ 2 / 16 ≤ (1 + (τ : ℝ) / 2) ^ 2 := by
        have hlin : (k : ℝ) / 4 ≤ 1 + (τ : ℝ) / 2 := by linarith
        have hsq : ((k : ℝ) / 4) ^ 2 ≤ (1 + (τ : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        linarith [show ((k : ℝ) / 4) ^ 2 = (k : ℝ) ^ 2 / 16 by ring]
      have hprod_ge : (σ ^ 3 * (k : ℝ) ^ 2) / (131072 * D ^ 3 * ω ^ 3 * L) ≤
          C_C ^ 2 * (1 + (τ : ℝ) / 2) ^ 2 := by
        rw [hC_sq]
        calc (σ ^ 3 * (k : ℝ) ^ 2) / (131072 * D ^ 3 * ω ^ 3 * L)
            = (σ ^ 3 / (8192 * D ^ 3 * ω ^ 3 * L)) * ((k : ℝ) ^ 2 / 16) := by ring
          _ ≤ (σ ^ 3 / (8192 * D ^ 3 * ω ^ 3 * L)) * (1 + (τ : ℝ) / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hgap_case2 : f (x k) - f x_star ≤
          (131072 * D ^ 3 * ω ^ 3 * L) / (σ ^ 3 * (k : ℝ) ^ 2) := by
        calc f (x k) - f x_star
            ≤ 1 / (C_C ^ 2 * (1 + (τ : ℝ) / 2) ^ 2) := hrec
          _ ≤ 1 / ((σ ^ 3 * (k : ℝ) ^ 2) / (131072 * D ^ 3 * ω ^ 3 * L)) :=
              one_div_le_one_div_of_le (by positivity) hprod_ge
          _ = (131072 * D ^ 3 * ω ^ 3 * L) / (σ ^ 3 * (k : ℝ) ^ 2) := one_div_div _ _
      exact hgap_case2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Global $\mathcal{O}(k^{-2})$ optimality-gap convergence rate for the coarse-only regularized
Newton sequence. -/
theorem twoLevel_coarse_rate {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < min 1 ‖R‖)
    (hcoarse : ∀ k, σ * ‖∇ f (coarseOnlySeq f L R x₀ k)‖ ≤
      ‖R.toEuclideanLin (∇ f (coarseOnlySeq f L R x₀ k))‖)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) :
    (fun k ↦ f (coarseOnlySeq f L R x₀ k) - f x_star) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
  obtain ⟨K₀, _, hbound⟩ := twoLevel_coarse_poly_bound hf hconv hbd hL hlip R hx_min
  have hspec := hbound σ hσ0 hσ1 hcoarse
  refine isBigO_inv_sq_of_le (K₀ / σ ^ 3)
    (fun k ↦ sub_nonneg.mpr (hx_min (Set.mem_univ _))) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_bound := hspec k hk
  rwa [show K₀ / (σ ^ 3 * (k : ℝ) ^ 2) = (K₀ / σ ^ 3) / (k : ℝ) ^ 2 by ring] at hk_bound

end CoarseOnlyConvergence

end Papers.arxiv_2610_35195
