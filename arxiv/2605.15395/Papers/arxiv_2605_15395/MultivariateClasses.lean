module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2605_15395.UnivariateTransforms

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Multivariate Matrix-Exponential and Phase-Type Distribution Classes

This module formalizes Kulkarni's reward-based classes and Bladt--Nielsen's projection-based
classes of multivariate matrix-exponential and phase-type distributions together with their
preliminary inclusions in Section 2 of Oscar Peralta, *Equivalence and Separation for Multivariate
Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), in Lean with standard
axioms:

1. **Kulkarni reward-based classes**:
   `IsMPHStar` (`mphStarClass`), `IsMMEStar` (`mmeStarClass`), and `IsNormalizedMMEStar`
   (`normalizedMMEStarClass`), with inclusions `mphStarClass_subset_normalizedMMEStarClass`,
   `normalizedMMEStarClass_subset_mmeStarClass`, and `mphStarClass_subset_mmeStarClass`.
2. **Bladt--Nielsen projection-based classes and preliminary inclusions**:
   `IsRationalJointLaplace`, `IsMVME` (`mvmeClass`), and `IsMVPH` (`mvphClass`), with
   `IsRationalJointLaplace.isMVME`, `mvphClass_subset_mvmeClass`, `mmeStarClass_subset_mvmeClass`,
   and `mphStarClass_subset_mvphClass`.

## Main declarations

* `Papers.«arxiv-2605.15395».IsMPHStar`, `Papers.«arxiv-2605.15395».mphStarClass`,
  `Papers.«arxiv-2605.15395».IsMMEStar`, `Papers.«arxiv-2605.15395».mmeStarClass`,
  `Papers.«arxiv-2605.15395».IsNormalizedMMEStar`,
  `Papers.«arxiv-2605.15395».normalizedMMEStarClass`.
* `Papers.«arxiv-2605.15395».IsRationalJointLaplace`, `Papers.«arxiv-2605.15395».IsMVME`,
  `Papers.«arxiv-2605.15395».mvmeClass`, `Papers.«arxiv-2605.15395».IsMVPH`,
  `Papers.«arxiv-2605.15395».mvphClass`.
* `Papers.«arxiv-2605.15395».mphStarClass_subset_normalizedMMEStarClass`,
  `Papers.«arxiv-2605.15395».normalizedMMEStarClass_subset_mmeStarClass`,
  `Papers.«arxiv-2605.15395».mphStarClass_subset_mmeStarClass`,
  `Papers.«arxiv-2605.15395».IsRationalJointLaplace.isMVME`,
  `Papers.«arxiv-2605.15395».mvphClass_subset_mvmeClass`,
  `Papers.«arxiv-2605.15395».mmeStarClass_subset_mvmeClass`,
  `Papers.«arxiv-2605.15395».mphStarClass_subset_mvphClass`.

## Source correspondence

Corresponds to `MVME_MVPH_Final.tex`, Section `\label{sec-defs}`:
* `\label{def-kulkarni}`, `\label{eq-kulkarni}`, and `\label{rem-normalization}`:
  `IsMPHStar`, `mphStarClass`, `IsMMEStar`, `mmeStarClass`, `IsNormalizedMMEStar`,
  `normalizedMMEStarClass`, `mphStarClass_subset_normalizedMMEStarClass`,
  `normalizedMMEStarClass_subset_mmeStarClass`, `mphStarClass_subset_mmeStarClass`.
* `\label{def-bn}` and `\label{rem-trivial}`: `IsRationalJointLaplace`, `IsMVME`, `mvmeClass`,
  `IsMVPH`, `mvphClass`, `IsRationalJointLaplace.isMVME`, `mvphClass_subset_mvmeClass`,
  `mmeStarClass_subset_mvmeClass`, `mphStarClass_subset_mvphClass`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology MeasureTheory

namespace Papers.arxiv_2605_15395

/-! ### 3. Multivariate Kulkarni and Bladt--Nielsen Classes -/

/-- For any transient subgenerator `T` and entrywise nonnegative vector `d`,
`-T + Matrix.diagonal d` is invertible (`IsUnit`). -/
theorem IsTransientSubgenerator.isUnit_neg_add_diagonal_of_nonneg {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : IsTransientSubgenerator T)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsUnit (-T + Matrix.diagonal d) :=
  (hT.isNonsingularMMatrix_neg.add_diagonal hd).isUnit

/-- A probability measure `μ` on `Fin n → ℝ` belongs to Kulkarni's multivariate phase-type class
$\mathrm{MPH}^*_n$ if it is supported on `nonnegOrthant n` and admits an `m`-state Markovian
reward representation `(α, T, K)` (`m ≥ 1`) with `T` a transient subgenerator, `α i ≥ 0`,
`α ⬝ᵥ 1 ≤ 1`, `K` entrywise nonnegative, and
`jointLaplace μ s = (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1)))`
for all `s ∈ nonnegOrthant n`. -/
@[expose] def IsMPHStar {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (K : Matrix (Fin m) (Fin n) ℝ),
      IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
        ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
          jointLaplace μ s =
            (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1)))

/-- Definitional unfolding of `IsMPHStar`. -/
theorem isMPHStar_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsMPHStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (K : Matrix (Fin m) (Fin n) ℝ),
          IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              jointLaplace μ s =
                (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

@[grind =]
theorem isMPHStar_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsMPHStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (K : Matrix (Fin m) (Fin n) ℝ),
          IsTransientSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              jointLaplace μ s =
                (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsMPHStar μ`. -/
theorem IsMPHStar.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMPHStar μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- The set $\mathrm{MPH}^*_n$ of $n$-variate Kulkarni phase-type distributions. -/
@[expose] def mphStarClass (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsMPHStar μ}

/-- Definitional unfolding of `mphStarClass`. -/
theorem mphStarClass_def (n : ℕ) : mphStarClass n = {μ | IsMPHStar μ} :=
  rfl

@[simp, grind =]
theorem mem_mphStarClass_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ mphStarClass n ↔ IsMPHStar μ :=
  Iff.rfl

/-- A probability measure `μ` on `Fin n → ℝ` belongs to Kulkarni's algebraic multivariate
matrix-exponential class $\mathrm{MME}^*_n$ if it is supported on `nonnegOrthant n` and admits a
Hurwitz-stable matrix representation `(α, T, t, K)` (`m ≥ 1`) with
`jointLaplace μ s = (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t)`
for all `s ∈ nonnegOrthant n` where `-T + Matrix.diagonal (K *ᵥ s)` is invertible. -/
@[expose] def IsMMEStar {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (t : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
      T.IsHurwitzStable ∧
        ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
          IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
            jointLaplace μ s =
              (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t)

/-- Definitional unfolding of `IsMMEStar`. -/
theorem isMMEStar_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsMMEStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (t : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
          T.IsHurwitzStable ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
                jointLaplace μ s =
                  (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t) :=
  Iff.rfl

@[grind =]
theorem isMMEStar_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsMMEStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (t : Fin m → ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
          T.IsHurwitzStable ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
                jointLaplace μ s =
                  (1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ t) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsMMEStar μ`. -/
theorem IsMMEStar.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMMEStar μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- The set $\mathrm{MME}^*_n$ of $n$-variate algebraic Kulkarni matrix-exponential distributions.
-/
@[expose] def mmeStarClass (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsMMEStar μ}

/-- Definitional unfolding of `mmeStarClass`. -/
theorem mmeStarClass_def (n : ℕ) : mmeStarClass n = {μ | IsMMEStar μ} :=
  rfl

@[simp, grind =]
theorem mem_mmeStarClass_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ mmeStarClass n ↔ IsMMEStar μ :=
  Iff.rfl

/-- A probability measure `μ` on `Fin n → ℝ` admits a **normalized $\mathrm{MME}^*_n$
representation** if it satisfies the structural normalization conditions `t = -(T *ᵥ 1)`,
`0 ≤ α ⬝ᵥ 1 ≤ 1`, and `K.IsEntrywiseNonneg` with Hurwitz-stable `T`. -/
@[expose] def IsNormalizedMMEStar {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (K : Matrix (Fin m) (Fin n) ℝ),
      T.IsHurwitzStable ∧ 0 ≤ α ⬝ᵥ 1 ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
        ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
          IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
            jointLaplace μ s =
              (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1)))

/-- Definitional unfolding of `IsNormalizedMMEStar`. -/
theorem isNormalizedMMEStar_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsNormalizedMMEStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (K : Matrix (Fin m) (Fin n) ℝ),
          T.IsHurwitzStable ∧ 0 ≤ α ⬝ᵥ 1 ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
                jointLaplace μ s =
                  (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

@[grind =]
theorem isNormalizedMMEStar_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsNormalizedMMEStar μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ (m : ℕ) (_ : 1 ≤ m) (α : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
          (K : Matrix (Fin m) (Fin n) ℝ),
          T.IsHurwitzStable ∧ 0 ≤ α ⬝ᵥ 1 ∧ α ⬝ᵥ 1 ≤ 1 ∧ K.IsEntrywiseNonneg ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
              IsUnit (-T + Matrix.diagonal (K *ᵥ s)) →
                jointLaplace μ s =
                  (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ s))⁻¹ *ᵥ (-(T *ᵥ 1))) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsNormalizedMMEStar μ`. -/
theorem IsNormalizedMMEStar.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsNormalizedMMEStar μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- The set of $n$-variate distributions admitting a normalized $\mathrm{MME}^*_n$
representation. -/
@[expose] def normalizedMMEStarClass (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsNormalizedMMEStar μ}

/-- Definitional unfolding of `normalizedMMEStarClass`. -/
theorem normalizedMMEStarClass_def (n : ℕ) :
    normalizedMMEStarClass n = {μ | IsNormalizedMMEStar μ} :=
  rfl

@[simp, grind =]
theorem mem_normalizedMMEStarClass_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ normalizedMMEStarClass n ↔ IsNormalizedMMEStar μ :=
  Iff.rfl

/-- Every $\mathrm{MPH}^*_n$ distribution admits a normalized $\mathrm{MME}^*_n$ representation:
$\mathrm{MPH}^*_n \subseteq \mathrm{MME}^{*, \mathrm{norm}}_n$. -/
theorem mphStarClass_subset_normalizedMMEStarClass (n : ℕ) :
    mphStarClass n ⊆ normalizedMMEStarClass n := by
  intro μ hμ
  obtain ⟨hsupp, m, hm, α, T, K, hT, hα_nn, hα1, hK, hL⟩ := hμ
  refine ⟨hsupp, m, hm, α, T, K, hT.2.2.2, ?_, hα1, hK, fun s hs _ ↦ hL s hs⟩
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hα_nn i

/-- Every normalized $\mathrm{MME}^*_n$ distribution belongs to $\mathrm{MME}^*_n$. -/
theorem normalizedMMEStarClass_subset_mmeStarClass (n : ℕ) :
    normalizedMMEStarClass n ⊆ mmeStarClass n := by
  intro μ hμ
  obtain ⟨hsupp, m, hm, α, T, K, hT, _hα0, _hα1, _hK, hL⟩ := hμ
  refine ⟨hsupp, m, hm, α, T, -(T *ᵥ 1), K, hT, fun s hs hunit ↦ ?_⟩
  rw [IsHurwitzStable.neg_inv_mulVec_neg_mulVec_one hT]
  exact hL s hs hunit

/-- Every $\mathrm{MPH}^*_n$ distribution belongs to $\mathrm{MME}^*_n$:
$\mathrm{MPH}^*_n \subseteq \mathrm{MME}^*_n$. -/
theorem mphStarClass_subset_mmeStarClass (n : ℕ) :
    mphStarClass n ⊆ mmeStarClass n :=
  (mphStarClass_subset_normalizedMMEStarClass n).trans
    (normalizedMMEStarClass_subset_mmeStarClass n)

/-- A probability measure `μ` on `Fin n → ℝ` has a **proper rational joint Laplace transform**
if it is supported on `nonnegOrthant n` and `jointLaplace μ s = MvPolynomial.eval s P /
MvPolynomial.eval s Q` on `{s ∈ nonnegOrthant n | MvPolynomial.eval s Q ≠ 0}` for multivariate
polynomials `P, Q` with `MvPolynomial.eval 0 Q ≠ 0` and `P.totalDegree ≤ Q.totalDegree`. -/
@[expose] def IsRationalJointLaplace {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∃ P Q : MvPolynomial (Fin n) ℝ,
      MvPolynomial.eval 0 Q ≠ 0 ∧ P.totalDegree ≤ Q.totalDegree ∧
        ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n → MvPolynomial.eval s Q ≠ 0 →
          jointLaplace μ s = MvPolynomial.eval s P / MvPolynomial.eval s Q

/-- Definitional unfolding of `IsRationalJointLaplace`. -/
theorem isRationalJointLaplace_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsRationalJointLaplace μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ P Q : MvPolynomial (Fin n) ℝ,
          MvPolynomial.eval 0 Q ≠ 0 ∧ P.totalDegree ≤ Q.totalDegree ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n → MvPolynomial.eval s Q ≠ 0 →
              jointLaplace μ s = MvPolynomial.eval s P / MvPolynomial.eval s Q :=
  Iff.rfl

@[grind =]
theorem isRationalJointLaplace_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsRationalJointLaplace μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∃ P Q : MvPolynomial (Fin n) ℝ,
          MvPolynomial.eval 0 Q ≠ 0 ∧ P.totalDegree ≤ Q.totalDegree ∧
            ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n → MvPolynomial.eval s Q ≠ 0 →
              jointLaplace μ s = MvPolynomial.eval s P / MvPolynomial.eval s Q :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsRationalJointLaplace μ`. -/
theorem IsRationalJointLaplace.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsRationalJointLaplace μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- Bladt--Nielsen's projection-defined multivariate matrix-exponential class $\mathrm{MVME}_n$:
a probability measure `μ` supported on `nonnegOrthant n` belongs to $\mathrm{MVME}_n$ if every
nonzero nonnegative linear projection `x ↦ a ⬝ᵥ x` (`a ∈ nonnegOrthant n`, `a ≠ 0`) is univariate
matrix-exponential. -/
@[expose] def IsMVME {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
      IsMatrixExponential (μ.map (fun x ↦ a ⬝ᵥ x))

/-- Definitional unfolding of `IsMVME`. -/
theorem isMVME_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsMVME μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
          IsMatrixExponential (μ.map (fun x ↦ a ⬝ᵥ x)) :=
  Iff.rfl

@[grind =]
theorem isMVME_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsMVME μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
          IsMatrixExponential (μ.map (fun x ↦ a ⬝ᵥ x)) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsMVME μ`. -/
theorem IsMVME.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMVME μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- The set $\mathrm{MVME}_n$ of $n$-variate projection-defined matrix-exponential distributions.
-/
@[expose] def mvmeClass (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsMVME μ}

/-- Definitional unfolding of `mvmeClass`. -/
theorem mvmeClass_def (n : ℕ) : mvmeClass n = {μ | IsMVME μ} :=
  rfl

@[simp, grind =]
theorem mem_mvmeClass_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ mvmeClass n ↔ IsMVME μ :=
  Iff.rfl

/-- Bladt--Nielsen's projection-defined multivariate phase-type class $\mathrm{MVPH}_n$: a
probability measure `μ` supported on `nonnegOrthant n` belongs to $\mathrm{MVPH}_n$ if every
nonzero nonnegative linear projection `x ↦ a ⬝ᵥ x` (`a ∈ nonnegOrthant n`, `a ≠ 0`) is univariate
phase-type. -/
@[expose] def IsMVPH {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsSupportedOnNonnegOrthant μ ∧
    ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
      IsPhaseType (μ.map (fun x ↦ a ⬝ᵥ x))

/-- Definitional unfolding of `IsMVPH`. -/
theorem isMVPH_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsMVPH μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
          IsPhaseType (μ.map (fun x ↦ a ⬝ᵥ x)) :=
  Iff.rfl

@[grind =]
theorem isMVPH_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsMVPH μ ↔
      IsSupportedOnNonnegOrthant μ ∧
        ∀ a : Fin n → ℝ, a ∈ nonnegOrthant n → a ≠ 0 →
          IsPhaseType (μ.map (fun x ↦ a ⬝ᵥ x)) :=
  Iff.rfl

/-- Extract `IsSupportedOnNonnegOrthant μ` from `IsMVPH μ`. -/
theorem IsMVPH.isSupportedOnNonnegOrthant {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMVPH μ) :
    IsSupportedOnNonnegOrthant μ :=
  hμ.1

/-- The set $\mathrm{MVPH}_n$ of $n$-variate projection-defined phase-type distributions. -/
@[expose] def mvphClass (n : ℕ) : Set (Measure (Fin n → ℝ)) :=
  {μ | IsMVPH μ}

/-- Definitional unfolding of `mvphClass`. -/
theorem mvphClass_def (n : ℕ) : mvphClass n = {μ | IsMVPH μ} :=
  rfl

@[simp, grind =]
theorem mem_mvphClass_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    μ ∈ mvphClass n ↔ IsMVPH μ :=
  Iff.rfl

/-- Every distribution with a proper rational joint Laplace transform belongs to `mvmeClass`:
any nonzero nonnegative linear projection has a rational univariate Laplace--Stieltjes transform.
-/
theorem IsRationalJointLaplace.isMVME {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsRationalJointLaplace μ) :
    IsMVME μ := by
  obtain ⟨hsupp, P, Q, hQ0, _hdeg, hL⟩ := hμ
  refine ⟨hsupp, fun a ha _ha0 ↦ ?_⟩
  let φ : MvPolynomial (Fin n) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ Polynomial.C (a j) * Polynomial.X)
  let pa : Polynomial ℝ := φ P
  let qa : Polynomial ℝ := φ Q
  have heval_eq : ∀ (u : ℝ) (F : MvPolynomial (Fin n) ℝ),
      (φ F).eval u = MvPolynomial.eval (u • a) F := by
    intro u
    have hhom : (Polynomial.evalRingHom u).comp φ = MvPolynomial.eval (u • a) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
      · simp only [φ, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, MvPolynomial.eval_C]
      · simp only [φ, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact fun F ↦ DFunLike.congr_fun hhom F
  have hqa_ne0 : qa ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
    rw [heval_eq 0 Q, zero_smul, Polynomial.eval_zero] at h0'
    exact hQ0 h0'
  refine isMatrixExponential_of_ae_rational_laplaceStieltjes (hsupp.map_dotProduct ha)
    (P := pa) hqa_ne0 fun u hu hqu ↦ ?_
  rw [laplaceStieltjes_map_dotProduct, heval_eq u P, heval_eq u Q]
  rw [heval_eq u Q] at hqu
  exact hL (u • a) (smul_mem_nonnegOrthant hu ha) hqu

/-- Every $\mathrm{MVPH}_n$ distribution belongs to $\mathrm{MVME}_n$:
$\mathrm{MVPH}_n \subseteq \mathrm{MVME}_n$. -/
theorem mvphClass_subset_mvmeClass (n : ℕ) : mvphClass n ⊆ mvmeClass n := by
  intro μ hμ
  obtain ⟨hsupp, hproj⟩ := hμ
  exact ⟨hsupp, fun a ha ha0 ↦ phClass_subset_meClass (hproj a ha ha0)⟩

/-- Every $\mathrm{MME}^*_n$ distribution belongs to $\mathrm{MVME}_n$:
$\mathrm{MME}^*_n \subseteq \mathrm{MVME}_n$. -/
theorem mmeStarClass_subset_mvmeClass (n : ℕ) : mmeStarClass n ⊆ mvmeClass n := by
  intro μ hμ
  obtain ⟨hsupp, m, _hm, α, T, t, K, hT, hL⟩ := hμ
  refine ⟨hsupp, fun a ha _ha0 ↦ ?_⟩
  let r : Fin m → ℝ := K *ᵥ a
  let Mpoly : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
    (-T).map Polynomial.C + Matrix.diagonal (fun i ↦ Polynomial.C (r i) * Polynomial.X)
  let Q : Polynomial ℝ := Mpoly.det
  let Adj : Matrix (Fin m) (Fin m) (Polynomial ℝ) := Mpoly.adjugate
  let p₀ : ℝ := 1 - α ⬝ᵥ ((-T)⁻¹ *ᵥ t)
  let P : Polynomial ℝ :=
    Polynomial.C p₀ * Q + ∑ i : Fin m, ∑ j : Fin m, Polynomial.C (α i * t j) * Adj i j
  have hM_eval : ∀ u : ℝ, Mpoly.map (Polynomial.eval u) = -T + Matrix.diagonal (K *ᵥ (u • a)) := by
    intro u
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Mpoly, r, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.diagonal_apply_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [Mpoly, hij]
  have hQ_eval : ∀ u : ℝ, Q.eval u = (-T + Matrix.diagonal (K *ᵥ (u • a))).det := by
    intro u
    have hmap : (Polynomial.evalRingHom u).mapMatrix Mpoly = Mpoly.map (Polynomial.eval u) := rfl
    change (Polynomial.evalRingHom u) Mpoly.det = _
    rw [(Polynomial.evalRingHom u).map_det, hmap, hM_eval u]
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
    have h0'' : (-T).det = 0 := by simpa [hQ_eval 0] using h0'
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (IsHurwitzStable.isUnit_neg hT)) h0''
  refine isMatrixExponential_of_ae_rational_laplaceStieltjes (hsupp.map_dotProduct ha)
    (P := P) hQ_ne0 fun u hu hQu ↦ ?_
  have hQu_det : (-T + Matrix.diagonal (K *ᵥ (u • a))).det ≠ 0 := by rwa [← hQ_eval u]
  have hunit : IsUnit (-T + Matrix.diagonal (K *ᵥ (u • a))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQu_det)
  rw [laplaceStieltjes_map_dotProduct, hL (u • a) (smul_mem_nonnegOrthant hu ha) hunit]
  have hadj_u : Adj.map (Polynomial.eval u) = (-T + Matrix.diagonal (K *ᵥ (u • a))).adjugate := by
    have hm := (Polynomial.evalRingHom u).map_adjugate Mpoly
    rw [← hM_eval u]
    exact hm
  have hinv : (-T + Matrix.diagonal (K *ᵥ (u • a)))⁻¹ =
      (Q.eval u)⁻¹ • (-T + Matrix.diagonal (K *ᵥ (u • a))).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hQ_eval]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, Polynomial.C (α i * t j) * Adj i j).eval u =
        α ⬝ᵥ ((-T + Matrix.diagonal (K *ᵥ (u • a))).adjugate *ᵥ t) := by
    change (Polynomial.evalRingHom u) _ = _
    rw [map_sum]
    simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Adj.map (Polynomial.eval u) i j =
        (-T + Matrix.diagonal (K *ᵥ (u • a))).adjugate i j :=
      congrFun (congrFun hadj_u i) j
    rw [← hij, Matrix.map_apply]
    ring
  dsimp only [P, p₀]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hsum,
    hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp [hQu]

private lemma isNonsingularMMatrix_submatrix_of_isNonsingularMMatrix {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (f : κ ↪ ι) :
    (A.submatrix f f).IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix] at hA ⊢
  refine ⟨Matrix.isZMatrix_iff.mpr fun i j hij ↦
    Matrix.isZMatrix_iff.mp hA.1 (f.injective.ne hij), ?_⟩
  rw [Matrix.isPMatrix_iff] at hA ⊢
  intro s hs
  rw [Matrix.principalMinor_submatrix]
  exact hA.2 (s.map f) hs.map

/-- Every $\mathrm{MPH}^*_n$ distribution belongs to $\mathrm{MVPH}_n$:
$\mathrm{MPH}^*_n \subseteq \mathrm{MVPH}_n$. -/
theorem mphStarClass_subset_mvphClass (n : ℕ) : mphStarClass n ⊆ mvphClass n := by
  intro μ hμ
  obtain ⟨hsupp, m, _hm, α, T, K, hT, hα_nn, hα1, hK, hL⟩ := hμ
  refine ⟨hsupp, fun a ha _ha0 ↦ ?_⟩
  have hsupp_proj : IsSupportedOnNonneg (μ.map (fun x ↦ a ⬝ᵥ x)) := hsupp.map_dotProduct ha
  let r : Fin m → ℝ := K *ᵥ a
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    dsimp only [r, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK.apply i j) (ha j)
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < r i
  rcases I.eq_empty_or_nonempty with hI_empty | hI_nonempty
  · have hr_zero : ∀ i, r i = 0 := by
      intro i
      have hnot : i ∉ I := by simp [hI_empty]
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hr_nn i)
    have heq_dirac : μ.map (fun x ↦ a ⬝ᵥ x) = Measure.dirac 0 := by
      refine ext_of_laplaceStieltjes_eq hsupp_proj isSupportedOnNonneg_dirac_zero fun u hu ↦ ?_
      rw [laplaceStieltjes_map_dotProduct, hL (u • a) (smul_mem_nonnegOrthant hu ha),
        laplaceStieltjes_dirac_zero]
      have hKr : K *ᵥ (u • a) = 0 := by
        ext i; simp [r, Matrix.mulVec_smul, hr_zero i]
      have h0 : (1 - α ⬝ᵥ 1) + α ⬝ᵥ ((-T)⁻¹ *ᵥ (-(T *ᵥ 1))) = 1 := by
        rw [hT.neg_inv_mulVec_neg_mulVec_one]
        ring
      simpa [hKr] using h0
    rw [heq_dirac]
    exact dirac_zero_mem_phClass
  · let m₁ : ℕ := I.card
    let m₂ : ℕ := Iᶜ.card
    have hm₁ : 1 ≤ m₁ := Finset.card_pos.mpr hI_nonempty
    let eI : Fin m₁ ≃ ↥(I : Set (Fin m)) := (I.equivFin).symm
    let eIc : Fin m₂ ≃ ↥((I : Set (Fin m))ᶜ) := by
      refine ((Iᶜ.equivFin).symm).trans ?_
      exact Equiv.subtypeEquivRight fun x ↦ by simp
    let e : Fin m₁ ⊕ Fin m₂ ≃ Fin m :=
      (eI.sumCongr eIc).trans (Equiv.Set.sumCompl (I : Set (Fin m)))
    let r₁ : Fin m₁ → ℝ := fun i₁ ↦ r (e (Sum.inl i₁))
    have hr₁_pos : ∀ i₁, 0 < r₁ i₁ := by
      intro i₁
      have hmem : e (Sum.inl i₁) ∈ I := (eI i₁).2
      simpa [I] using hmem
    have hr₂_zero : ∀ i₂, r (e (Sum.inr i₂)) = 0 := by
      intro i₂
      have hmem : e (Sum.inr i₂) ∉ I := (eIc i₂).2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
      exact le_antisymm hmem (hr_nn _)
    let α₁ : Fin m₁ → ℝ := fun i₁ ↦ α (e (Sum.inl i₁))
    let α₂ : Fin m₂ → ℝ := fun i₂ ↦ α (e (Sum.inr i₂))
    let T₁₁ : Matrix (Fin m₁) (Fin m₁) ℝ := fun i j ↦ T (e (Sum.inl i)) (e (Sum.inl j))
    let T₁₂ : Matrix (Fin m₁) (Fin m₂) ℝ := fun i j ↦ T (e (Sum.inl i)) (e (Sum.inr j))
    let T₂₁ : Matrix (Fin m₂) (Fin m₁) ℝ := fun i j ↦ T (e (Sum.inr i)) (e (Sum.inl j))
    let T₂₂ : Matrix (Fin m₂) (Fin m₂) ℝ := fun i j ↦ T (e (Sum.inr i)) (e (Sum.inr j))
    let f₂ : Fin m₂ ↪ Fin m := ⟨fun i₂ ↦ e (Sum.inr i₂), e.injective.comp Sum.inr_injective⟩
    have hA₂₂_eq : -T₂₂ = (-T).submatrix f₂ f₂ := rfl
    have hA₂₂_M : (-T₂₂).IsNonsingularMMatrix := by
      rw [hA₂₂_eq]
      exact isNonsingularMMatrix_submatrix_of_isNonsingularMMatrix hT.isNonsingularMMatrix_neg f₂
    have hA₂₂_inv_nn : ((-T₂₂)⁻¹).IsEntrywiseNonneg :=
      isEntrywiseNonneg_inv_of_isNonsingularMMatrix hA₂₂_M
    have hA₂₂_det : IsUnit (-T₂₂).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hA₂₂_M.isUnit
    have hT₁₂_nn : T₁₂.IsEntrywiseNonneg := fun i j ↦
      hT.1.offDiag (fun h ↦ by cases e.injective h)
    have hT₂₁_nn : T₂₁.IsEntrywiseNonneg := fun i j ↦
      hT.1.offDiag (fun h ↦ by cases e.injective h)
    let t : Fin m → ℝ := -(T *ᵥ 1)
    let t₁ : Fin m₁ → ℝ := fun i₁ ↦ t (e (Sum.inl i₁))
    let t₂ : Fin m₂ → ℝ := fun i₂ ↦ t (e (Sum.inr i₂))
    have ht₁_nn : ∀ i₁, 0 ≤ t₁ i₁ := fun i₁ ↦ neg_nonneg.mpr (hT.2.2.1 _)
    have ht₂_nn : ∀ i₂, 0 ≤ t₂ i₂ := fun i₂ ↦ neg_nonneg.mpr (hT.2.2.1 _)
    have ht₁_rel : T₁₁ *ᵥ 1 + T₁₂ *ᵥ 1 = -t₁ := by
      ext i₁
      have hrow : (T *ᵥ 1) (e (Sum.inl i₁)) =
          (T₁₁ *ᵥ 1) i₁ + (T₁₂ *ᵥ 1) i₁ := by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        rw [← Equiv.sum_comp e (fun j ↦ T (e (Sum.inl i₁)) j), Fintype.sum_sum_type]
      simp only [t₁, t, Pi.neg_apply, neg_neg, hrow]
      rfl
    have ht₂_rel : T₂₁ *ᵥ 1 + T₂₂ *ᵥ 1 = -t₂ := by
      ext i₂
      have hrow : (T *ᵥ 1) (e (Sum.inr i₂)) =
          (T₂₁ *ᵥ 1) i₂ + (T₂₂ *ᵥ 1) i₂ := by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
        rw [← Equiv.sum_comp e (fun j ↦ T (e (Sum.inr i₂)) j), Fintype.sum_sum_type]
      simp only [t₂, t, Pi.neg_apply, neg_neg, hrow]
      rfl
    have hA₂₂_one : (-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ 1) = 1 - (-T₂₂)⁻¹ *ᵥ t₂ := by
      have h1 : (-T₂₂) *ᵥ (1 : Fin m₂ → ℝ) = T₂₁ *ᵥ 1 + t₂ := by
        rw [Matrix.neg_mulVec]
        ext i₂
        have h2 := congrFun ht₂_rel i₂
        simp only [Pi.add_apply, Pi.neg_apply] at h2 ⊢
        linarith
      calc (-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ 1)
          = (-T₂₂)⁻¹ *ᵥ ((-T₂₂) *ᵥ 1 - t₂) := by rw [h1, add_sub_cancel_right]
        _ = (-T₂₂)⁻¹ *ᵥ ((-T₂₂) *ᵥ 1) - (-T₂₂)⁻¹ *ᵥ t₂ := Matrix.mulVec_sub _ _ _
        _ = 1 - (-T₂₂)⁻¹ *ᵥ t₂ := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA₂₂_det, Matrix.one_mulVec]
    let T_tilde : Matrix (Fin m₁) (Fin m₁) ℝ := T₁₁ + T₁₂ * (-T₂₂)⁻¹ * T₂₁
    let t_tilde : Fin m₁ → ℝ := t₁ + T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ t₂)
    have hT_tilde_row_eq : -(T_tilde *ᵥ 1) = t_tilde := by
      have h1 : T_tilde *ᵥ 1 = -t_tilde := by
        calc T_tilde *ᵥ 1 = T₁₁ *ᵥ 1 + (T₁₂ * (-T₂₂)⁻¹ * T₂₁) *ᵥ 1 := Matrix.add_mulVec _ _ _
          _ = T₁₁ *ᵥ 1 + T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ 1)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = T₁₁ *ᵥ 1 + T₁₂ *ᵥ (1 - (-T₂₂)⁻¹ *ᵥ t₂) := by rw [hA₂₂_one]
          _ = (T₁₁ *ᵥ 1 + T₁₂ *ᵥ 1) - T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) := by
              rw [Matrix.mulVec_sub, add_sub_assoc]
          _ = -t₁ - T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) := by rw [ht₁_rel]
          _ = -t_tilde := by dsimp only [t_tilde]; abel
      rw [h1, neg_neg]
    have ht_tilde_nn : ∀ i₁, 0 ≤ t_tilde i₁ := by
      intro i₁
      dsimp only [t_tilde]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      refine add_nonneg (ht₁_nn i₁)
        (Finset.sum_nonneg fun j₂ _ ↦ mul_nonneg (hT₁₂_nn.apply i₁ j₂) ?_)
      exact Finset.sum_nonneg fun k₂ _ ↦ mul_nonneg (hA₂₂_inv_nn.apply j₂ k₂) (ht₂_nn k₂)
    have hT_tilde_unit : IsUnit T_tilde := by
      have hreidx : Matrix.reindex e.symm e.symm (-T) =
          Matrix.fromBlocks (-T₁₁) (-T₁₂) (-T₂₁) (-T₂₂) := by
        ext (i | i) (j | j) <;> rfl
      have hdet_A : (-T).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit_neg)
      rw [← Matrix.det_reindex_self e.symm (-T), hreidx] at hdet_A
      let _ : Invertible (-T₂₂).det := hA₂₂_det.invertible
      let _ : Invertible (-T₂₂) := Matrix.invertibleOfDetInvertible (-T₂₂)
      rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] at hdet_A
      have hschur : -T₁₁ - (-T₁₂) * (-T₂₂)⁻¹ * (-T₂₁) = -T_tilde := by
        dsimp only [T_tilde]
        simp [Matrix.neg_mul, Matrix.mul_neg]
        abel
      rw [hschur] at hdet_A
      nth_rw 2 [Matrix.det_neg] at hdet_A
      have hdet_tilde : T_tilde.det ≠ 0 := by
        intro h0
        rw [h0, mul_zero, mul_zero] at hdet_A
        exact hdet_A rfl
      exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_tilde))
    have hT_tilde : IsTransientSubgenerator T_tilde := by
      rw [isTransientSubgenerator_iff_isUnit]
      refine ⟨?_, fun i₁ ↦ ?_, hT_tilde_unit⟩
      · intro i j hij
        dsimp only [T_tilde]
        simp only [Matrix.add_apply, Matrix.mul_apply]
        refine add_nonneg (hT.1.offDiag (fun h ↦ hij (Sum.inl.inj (e.injective h)))) ?_
        refine Finset.sum_nonneg fun k₂ _ ↦ mul_nonneg ?_ (hT₂₁_nn.apply k₂ j)
        exact Finset.sum_nonneg fun l₂ _ ↦
          mul_nonneg (hT₁₂_nn.apply i l₂) (hA₂₂_inv_nn.apply l₂ k₂)
      · have h1 := congrFun hT_tilde_row_eq i₁
        simp only [Pi.neg_apply] at h1
        linarith [ht_tilde_nn i₁]
    let D₁_inv : Matrix (Fin m₁) (Fin m₁) ℝ := Matrix.diagonal (fun i₁ ↦ (r₁ i₁)⁻¹)
    let T_star : Matrix (Fin m₁) (Fin m₁) ℝ := D₁_inv * T_tilde
    let α_star : Fin m₁ → ℝ := α₁ + α₂ ᵥ* ((-T₂₂)⁻¹ * T₂₁)
    have hD₁_inv_unit : IsUnit D₁_inv := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i₁ _ ↦ inv_ne_zero (hr₁_pos i₁).ne'
    have hT_star : IsTransientSubgenerator T_star := by
      rw [isTransientSubgenerator_iff_isUnit]
      refine ⟨?_, fun i₁ ↦ ?_, hD₁_inv_unit.mul hT_tilde.isUnit⟩
      · intro i j hij
        simp only [T_star, D₁_inv, Matrix.diagonal_mul]
        exact mul_nonneg (inv_nonneg.mpr (hr₁_pos i).le) (hT_tilde.1.offDiag hij)
      · simp only [T_star, D₁_inv, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hr₁_pos i₁).le) (hT_tilde.2.2.1 i₁)
    have hα_star_nn : ∀ i₁, 0 ≤ α_star i₁ := by
      intro i₁
      dsimp only [α_star]
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply]
      refine add_nonneg (hα_nn _) (Finset.sum_nonneg fun i₂ _ ↦ mul_nonneg (hα_nn _) ?_)
      exact Finset.sum_nonneg fun k₂ _ ↦
        mul_nonneg (hA₂₂_inv_nn.apply i₂ k₂) (hT₂₁_nn.apply k₂ i₁)
    have hα_split : α ⬝ᵥ 1 = α₁ ⬝ᵥ 1 + α₂ ⬝ᵥ 1 := by
      simp only [dotProduct, Pi.one_apply, mul_one]
      rw [← Equiv.sum_comp e α, Fintype.sum_sum_type]
    have hα_star_dot : α_star ⬝ᵥ 1 = α ⬝ᵥ 1 - α₂ ⬝ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) := by
      have h1 : α_star ⬝ᵥ 1 = α₁ ⬝ᵥ 1 + α₂ ⬝ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ 1)) := by
        dsimp only [α_star]
        rw [add_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, hA₂₂_one, dotProduct_sub, hα_split]
      ring
    have hα_star_1 : α_star ⬝ᵥ 1 ≤ 1 := by
      have hnonneg : 0 ≤ α₂ ⬝ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) := by
        dsimp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_nonneg fun i₂ _ ↦ mul_nonneg (hα_nn _) ?_
        exact Finset.sum_nonneg fun j₂ _ ↦ mul_nonneg (hA₂₂_inv_nn.apply i₂ j₂) (ht₂_nn j₂)
      linarith
    refine ⟨hsupp_proj, m₁, hm₁, α_star, T_star, hT_star, hα_star_nn, hα_star_1, fun u hu ↦ ?_⟩
    let w₁ : Fin m₁ → ℝ := (u • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T_star)⁻¹ *ᵥ (-(T_star *ᵥ 1))
    let w₂ : Fin m₂ → ℝ := (-T₂₂)⁻¹ *ᵥ (t₂ + T₂₁ *ᵥ w₁)
    let w_sum : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim w₁ w₂
    have hdet_star : IsUnit (u • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T_star).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hT_star.isUnit_sub_of_nonneg hu)
    have hw₁_star : (u • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T_star) *ᵥ w₁ = -(T_star *ᵥ 1) := by
      dsimp only [w₁]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_star, Matrix.one_mulVec]
    have hw₁_tilde :
        (u • Matrix.diagonal r₁ - T_tilde) *ᵥ w₁ = t_tilde := by
      have hD₁_mul : Matrix.diagonal r₁ * D₁_inv = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [D₁_inv, mul_inv_cancel₀ (hr₁_pos i).ne']
        · simp [D₁_inv, hij]
      have hleft : Matrix.diagonal r₁ * (u • (1 : Matrix (Fin m₁) (Fin m₁) ℝ) - T_star) =
          u • Matrix.diagonal r₁ - T_tilde := by
        dsimp only [T_star]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hD₁_mul,
          Matrix.one_mul]
      have hright : Matrix.diagonal r₁ *ᵥ (-(T_star *ᵥ 1)) = t_tilde := by
        dsimp only [T_star]
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          hD₁_mul, Matrix.one_mulVec, hT_tilde_row_eq]
      rw [← hleft, ← Matrix.mulVec_mulVec, hw₁_star, hright]
    have hsys :
        (-T + Matrix.diagonal (K *ᵥ (u • a))) *ᵥ (w_sum ∘ e.symm) = t := by
      ext i
      have hKr : K *ᵥ (u • a) = u • r := Matrix.mulVec_smul K u a
      rw [hKr]
      have hleft :
          ((-T + Matrix.diagonal (u • r)) *ᵥ (w_sum ∘ e.symm)) i =
            ∑ y : Fin m₁ ⊕ Fin m₂,
              (-T + Matrix.diagonal (u • r)) (e.symm.symm (e.symm i)) (e y) * w_sum y := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        have hcomp := (Equiv.sum_comp e
          (fun j ↦ (-T + Matrix.diagonal (u • r)) i j * w_sum (e.symm j))).symm
        simpa [e.symm_apply_apply] using hcomp
      rw [hleft, Equiv.symm_symm, Equiv.apply_symm_apply, Fintype.sum_sum_type]
      rcases hi : e.symm i with i₁ | i₂
      · have hi_eq : i = e (Sum.inl i₁) := e.symm.injective (by simpa using hi)
        rw [hi_eq]
        have hsum1 :
            (∑ x : Fin m₁,
              (-T + Matrix.diagonal (u • r)) (e (Sum.inl i₁)) (e (Sum.inl x)) * w₁ x) =
              ((u • Matrix.diagonal r₁ - T_tilde) *ᵥ w₁) i₁ +
                (T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ w₁))) i₁ := by
          have h1 :
              (∑ x : Fin m₁,
                (-T + Matrix.diagonal (u • r)) (e (Sum.inl i₁)) (e (Sum.inl x)) * w₁ x) =
                ((u • Matrix.diagonal r₁ - T₁₁) *ᵥ w₁) i₁ := by
            rw [Matrix.sub_mulVec, Pi.sub_apply]
            simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.neg_apply,
              Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hix : i₁ = x
            · subst hix; simp [r₁, T₁₁]; ring
            · have he_ne : e (Sum.inl i₁) ≠ e (Sum.inl x) :=
                fun h ↦ hix (Sum.inl.inj (e.injective h))
              simp [hix, he_ne, r₁, T₁₁]
          calc (∑ x : Fin m₁,
                (-T + Matrix.diagonal (u • r)) (e (Sum.inl i₁)) (e (Sum.inl x)) * w₁ x)
              = ((u • Matrix.diagonal r₁ - T₁₁) *ᵥ w₁) i₁ := h1
            _ = ((u • Matrix.diagonal r₁ - T₁₁) *ᵥ w₁) i₁ -
                  ((T₁₂ * (-T₂₂)⁻¹ * T₂₁) *ᵥ w₁) i₁ +
                  (T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ w₁))) i₁ := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  sub_add_cancel]
            _ = ((u • Matrix.diagonal r₁ - T_tilde) *ᵥ w₁) i₁ +
                  (T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ w₁))) i₁ := by
                congr 1
                dsimp only [T_tilde]
                simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]
                ring
        have hsum2 :
            (∑ x : Fin m₂, (-T + Matrix.diagonal (u • r)) (e (Sum.inl i₁)) (e (Sum.inr x)) * w₂ x) =
              -(T₁₂ *ᵥ w₂) i₁ := by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply,
            Matrix.mulVec, dotProduct, T₁₂, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have he_ne : e (Sum.inl i₁) ≠ e (Sum.inr x) := fun h ↦ by cases e.injective h
          simp [he_ne]
        have hw₂_split :
            T₁₂ *ᵥ w₂ = T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) + T₁₂ *ᵥ ((-T₂₂)⁻¹ *ᵥ (T₂₁ *ᵥ w₁)) := by
          dsimp only [w₂]
          rw [Matrix.mulVec_add, Matrix.mulVec_add]
        simp only [w_sum, Sum.elim_inl, Sum.elim_inr]
        rw [hsum1, hsum2, hw₁_tilde, hw₂_split]
        dsimp only [t_tilde, t₁]
        simp only [Pi.add_apply]
        ring
      · have hi_eq : i = e (Sum.inr i₂) := e.symm.injective (by simpa using hi)
        rw [hi_eq]
        have hsum1 :
            (∑ x : Fin m₁, (-T + Matrix.diagonal (u • r)) (e (Sum.inr i₂)) (e (Sum.inl x)) * w₁ x) =
              -(T₂₁ *ᵥ w₁) i₂ := by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply,
            Matrix.mulVec, dotProduct, T₂₁, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have he_ne : e (Sum.inr i₂) ≠ e (Sum.inl x) := fun h ↦ by cases e.injective h
          simp [he_ne]
        have hsum2 :
            (∑ x : Fin m₂, (-T + Matrix.diagonal (u • r)) (e (Sum.inr i₂)) (e (Sum.inr x)) * w₂ x) =
              ((-T₂₂) *ᵥ w₂) i₂ := by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.mulVec,
            dotProduct, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hix : i₂ = x
          · subst hix; simp [hr₂_zero i₂, T₂₂]
          · have he_ne : e (Sum.inr i₂) ≠ e (Sum.inr x) := fun h ↦ hix (Sum.inr.inj (e.injective h))
            simp [he_ne, T₂₂]
        have hw₂_eq : (-T₂₂) *ᵥ w₂ = t₂ + T₂₁ *ᵥ w₁ := by
          dsimp only [w₂]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₂₂_det, Matrix.one_mulVec]
        simp only [w_sum, Sum.elim_inl, Sum.elim_inr]
        rw [hsum1, hsum2, hw₂_eq]
        dsimp only [t₂]
        simp only [Pi.add_apply]
        ring
    have hunit_full := hT.isUnit_neg_add_diagonal_of_nonneg (d := K *ᵥ (u • a)) fun i ↦
      Fintype.sum_nonneg fun j ↦ mul_nonneg (hK.apply i j) (smul_mem_nonnegOrthant hu ha j)
    have hdet_full : IsUnit (-T + Matrix.diagonal (K *ᵥ (u • a))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit_full
    have hinv_full :
        (-T + Matrix.diagonal (K *ᵥ (u • a)))⁻¹ *ᵥ (-(T *ᵥ 1)) = w_sum ∘ e.symm := by
      change (-T + Matrix.diagonal (K *ᵥ (u • a)))⁻¹ *ᵥ t = w_sum ∘ e.symm
      rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_full, Matrix.one_mulVec]
    have hdot_full : α ⬝ᵥ (w_sum ∘ e.symm) = α₁ ⬝ᵥ w₁ + α₂ ⬝ᵥ w₂ := by
      simp only [dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp e (fun j ↦ α j * w_sum (e.symm j)), Fintype.sum_sum_type]
      simp [α₁, α₂, w_sum]
    have hdot_w₂ : α₂ ⬝ᵥ w₂ =
        α₂ ⬝ᵥ ((-T₂₂)⁻¹ *ᵥ t₂) + (α₂ ᵥ* ((-T₂₂)⁻¹ * T₂₁)) ⬝ᵥ w₁ := by
      dsimp only [w₂]
      rw [Matrix.mulVec_add, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
    rw [laplaceStieltjes_map_dotProduct, hL (u • a) (smul_mem_nonnegOrthant hu ha),
      hinv_full, hdot_full, hdot_w₂, hα_star_dot]
    dsimp only [α_star, w₁]
    rw [add_dotProduct]
    ring

end Papers.arxiv_2605_15395
