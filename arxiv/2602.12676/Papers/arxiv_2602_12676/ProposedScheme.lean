module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12676.CayleyPrecession
public import Papers.arxiv_2602_12676.NeumannOperators

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Proposed Two-Step Structure-Preserving Scheme for the LLG Equation

In Lean with standard Lean axioms, this module formalizes the proposed two-step semi-implicit
structure-preserving scheme from Section 3 of Changjian Xie,
*"Semi-implicit Structure Preserving Method for The Landau-Lifshitz Equation"*
(`arXiv:2602.12676v1`, `draft1_simulation_v1.tex`):
* **Step 1 (`IsProposedStepOne`)**: semi-implicit BDF1 linear system `proposedStepOneLM`,
  unconditional invertibility (`proposedStepOneEquiv`) and unique solvability
  (`existsUnique_isProposedStepOne`) for all $k > 0$, $h > 0$, $\alpha \ge 0$ without time-step
  restrictions, and discrete Dirichlet exchange energy dissipation
  (`gridDirichletEnergy_proposedStepOne_le`).
* **Step 2 (`IsProposedStepTwo`)**: Crank--Nicolson norm-preserving precession around
  `proposedEffectiveField`, unconditional unique solvability (`existsUnique_isProposedStepTwo`),
  pointwise and discrete $L^2$ norm conservation (`norm_eq_of_isProposedSchemeStep`,
  `gridNormSq_eq_of_isProposedSchemeStep`), multi-step trajectory unit-sphere invariance
  (`norm_proposedTrajectory_eq_one`), and specialization to `\label{eq-alpha-0}` ($\alpha = 0$,
  `isProposedStepTwo_zero_alpha_iff`).

## Main declarations

* `Papers.arxiv_2602_12676.IsProposedStepOne`, `Papers.arxiv_2602_12676.IsProposedStepTwo`,
  `Papers.arxiv_2602_12676.IsProposedSchemeStep`: two-step scheme predicates.
* `Papers.arxiv_2602_12676.proposedStepOneLM`, `Papers.arxiv_2602_12676.proposedStepOneEquiv`,
  `Papers.arxiv_2602_12676.existsUnique_isProposedStepOne`: Step 1 linear operator and
  unconditional unique solvability.
* `Papers.arxiv_2602_12676.gridDirichletEnergy_identity_of_isProposedStepOne`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_proposedStepOne_le`: Step 1 discrete Dirichlet
  energy balance and dissipation.
* `Papers.arxiv_2602_12676.proposedEffectiveField`,
  `Papers.arxiv_2602_12676.existsUnique_isProposedStepTwo`,
  `Papers.arxiv_2602_12676.existsUnique_isProposedSchemeStep`,
  `Papers.arxiv_2602_12676.norm_eq_of_isProposedSchemeStep`,
  `Papers.arxiv_2602_12676.gridNormSq_eq_of_isProposedSchemeStep`,
  `Papers.arxiv_2602_12676.proposedTrajectory`,
  `Papers.arxiv_2602_12676.norm_proposedTrajectory_eq_one`,
  `Papers.arxiv_2602_12676.isProposedStepTwo_zero_alpha_iff`: Step 2 Cayley update, combined
  unique solvability, norm conservation, multi-step trajectory, and $\alpha = 0$ specialization.

## Source correspondence

* Proposed two-step method `\label{eq-proposed-scheme}` (`draft1_simulation_v1.tex`, Section 3,
  lines 305--317) and undamped `\label{eq-alpha-0}` specialization:
  `IsProposedStepOne`, `IsProposedStepTwo`, `IsProposedSchemeStep`, `proposedStepOneLM`,
  `proposedStepOneEquiv`, `existsUnique_isProposedStepOne`,
  `gridDirichletEnergy_proposedStepOne_le`, `existsUnique_isProposedStepTwo`,
  `existsUnique_isProposedSchemeStep`, `norm_eq_of_isProposedSchemeStep`, `proposedTrajectory`,
  `norm_proposedTrajectory_eq_one`, `isProposedStepTwo_zero_alpha_iff`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_12676

private lemma gridNormSq_eq_of_forall_norm_eq_prop {d N : ℕ} (h : ℝ)
    {u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hnorm : ∀ idx : Fin d → Fin N, ‖u idx‖ = ‖v idx‖) :
    gridNormSq d N h u = gridNormSq d N h v := by
  rw [gridNormSq_def, gridNormSq_def]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [hnorm idx]

section ProposedScheme

/-- First semi-implicit BDF1 step of the proposed method:
$k^{-1}(\tilde{m} - m_{\mathrm{prev}}) =
-m_{\mathrm{prev}} \times \Delta_h \tilde{m} -
\alpha\, m_{\mathrm{prev}} \times (m_{\mathrm{prev}} \times \Delta_h \tilde{m})$. -/
def IsProposedStepOne (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    k⁻¹ • (mTilde idx - mPrev idx) =
      -euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
        α • euclidCross (mPrev idx)
          (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))

/-- Definitional unfolding of `IsProposedStepOne`. -/
theorem isProposedStepOne_def (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepOne d N k h α mPrev mTilde =
      (∀ idx : Fin d → Fin N,
        k⁻¹ • (mTilde idx - mPrev idx) =
          -euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
            α • euclidCross (mPrev idx)
              (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by
  rfl

/-- Characterization of `IsProposedStepOne`. -/
@[simp, grind =]
theorem isProposedStepOne_iff (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepOne d N k h α mPrev mTilde ↔
      ∀ idx : Fin d → Fin N,
        k⁻¹ • (mTilde idx - mPrev idx) =
          -euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
            α • euclidCross (mPrev idx)
              (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)) := by
  exact Iff.rfl

/-- Second Crank--Nicolson norm-preserving step of the proposed method:
$k^{-1}(m_{\mathrm{next}} - m_{\mathrm{prev}}) =
-\frac{1}{2}(m_{\mathrm{next}} + m_{\mathrm{prev}}) \times \Delta_h \tilde{m} -
\alpha \frac{1}{2}(m_{\mathrm{next}} + m_{\mathrm{prev}}) \times
(m_{\mathrm{prev}} \times \Delta_h \tilde{m})$. -/
def IsProposedStepTwo (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ idx : Fin d → Fin N,
    k⁻¹ • (mNext idx - mPrev idx) =
      -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx)) (neumannFDLaplacian d N h mTilde idx) -
        α • euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
          (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))

/-- Definitional unfolding of `IsProposedStepTwo`. -/
theorem isProposedStepTwo_def (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepTwo d N k h α mPrev mTilde mNext =
      (∀ idx : Fin d → Fin N,
        k⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx)) (neumannFDLaplacian d N h mTilde idx) -
            α • euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
              (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by
  rfl

/-- Characterization of `IsProposedStepTwo`. -/
@[simp, grind =]
theorem isProposedStepTwo_iff (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepTwo d N k h α mPrev mTilde mNext ↔
      ∀ idx : Fin d → Fin N,
        k⁻¹ • (mNext idx - mPrev idx) =
          -euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx)) (neumannFDLaplacian d N h mTilde idx) -
            α • euclidCross ((2 : ℝ)⁻¹ • (mNext idx + mPrev idx))
              (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)) := by
  exact Iff.rfl

/-- Combined one-step predicate for the proposed two-step structure-preserving scheme
`\label{eq-proposed-scheme}`. -/
def IsProposedSchemeStep (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsProposedStepOne d N k h α mPrev mTilde ∧ IsProposedStepTwo d N k h α mPrev mTilde mNext

/-- Definitional unfolding of `IsProposedSchemeStep`. -/
theorem isProposedSchemeStep_def (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedSchemeStep d N k h α mPrev mTilde mNext =
      (IsProposedStepOne d N k h α mPrev mTilde ∧
        IsProposedStepTwo d N k h α mPrev mTilde mNext) := by
  rfl

/-- Characterization of `IsProposedSchemeStep`. -/
@[simp, grind =]
theorem isProposedSchemeStep_iff (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedSchemeStep d N k h α mPrev mTilde mNext ↔
      IsProposedStepOne d N k h α mPrev mTilde ∧
        IsProposedStepTwo d N k h α mPrev mTilde mNext := by
  exact Iff.rfl

/-- Step 1 linear endomorphism $L_1(u) = u + k(m_{\mathrm{prev}} \times \Delta_h u +
\alpha \, m_{\mathrm{prev}} \times (m_{\mathrm{prev}} \times \Delta_h u))$ on
`(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def proposedStepOneLM (d N : ℕ) (k h α : ℝ)
    (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) where
  toFun u idx :=
    u idx + k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx) +
      α • euclidCross (mPrev idx) (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx)))
  map_add' u v := by
    ext idx c
    simp only [Pi.add_apply, neumannFDLaplacian_add, euclidCross_add_right, smul_add]
    abel_nf
  map_smul' c u := by
    ext idx j
    simp only [Pi.smul_apply, neumannFDLaplacian_smul, euclidCross_smul_right, RingHom.id_apply,
      smul_add, smul_comm k c, smul_comm α c]

/-- Definitional unfolding of `proposedStepOneLM`. -/
theorem proposedStepOneLM_def (d N : ℕ) (k h α : ℝ)
    (mPrev u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    proposedStepOneLM d N k h α mPrev u idx =
      u idx + k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx) +
        α • euclidCross (mPrev idx)
          (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx))) := by
  rfl

/-- Equivalence for $k \neq 0$ between `proposedStepOneLM d N k h α mPrev mTilde = mPrev` and
`IsProposedStepOne d N k h α mPrev mTilde`. -/
theorem proposedStepOneLM_eq_iff {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedStepOneLM d N k h α mPrev mTilde = mPrev ↔
      IsProposedStepOne d N k h α mPrev mTilde := by
  rw [funext_iff, isProposedStepOne_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [proposedStepOneLM_def]
  constructor
  · intro heq
    have hsub : mTilde idx - mPrev idx =
        k • (-euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
          α • euclidCross (mPrev idx)
            (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by
      have h1 : mTilde idx - mPrev idx = -(k • (euclidCross (mPrev idx)
          (neumannFDLaplacian d N h mTilde idx) + α • euclidCross (mPrev idx)
            (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))) := by
        calc mTilde idx - mPrev idx
            = (mTilde idx + k • (euclidCross (mPrev idx)
                (neumannFDLaplacian d N h mTilde idx) + α • euclidCross (mPrev idx)
                  (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))) -
              mPrev idx - k • (euclidCross (mPrev idx)
                (neumannFDLaplacian d N h mTilde idx) + α • euclidCross (mPrev idx)
                  (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by abel
          _ = -(k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) +
                α • euclidCross (mPrev idx)
                  (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))) := by
              rw [heq]; abel
      rw [h1, ← smul_neg]
      congr 1
      abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · intro heq
    have h1 : mTilde idx - mPrev idx =
        -(k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) +
          α • euclidCross (mPrev idx)
            (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))) := by
      calc mTilde idx - mPrev idx
          = k • (k⁻¹ • (mTilde idx - mPrev idx)) := by
            rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
        _ = k • (-euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
              α • euclidCross (mPrev idx)
                (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by rw [heq]
        _ = -(k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) +
              α • euclidCross (mPrev idx)
                (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))) := by
            rw [← smul_neg]
            congr 1
            abel
    calc mTilde idx + k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) +
          α • euclidCross (mPrev idx)
            (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)))
        = (mTilde idx - mPrev idx) + mPrev idx +
            k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) +
              α • euclidCross (mPrev idx)
                (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by abel
      _ = mPrev idx := by rw [h1]; abel

private lemma gridInner_proposedStepOneLM_neg_laplacian (d N : ℕ) (k h α : ℝ)
    (mPrev u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h (proposedStepOneLM d N k h α mPrev u) (-neumannFDLaplacian d N h u) =
      gridDirichletEnergy d N h u +
        k * α * gridNormSq d N h
          (fun idx ↦ euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx)) := by
  have hfun : proposedStepOneLM d N k h α mPrev u =
      u + (fun idx ↦ k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx) +
        α • euclidCross (mPrev idx)
          (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx)))) := by
    ext idx c; rfl
  rw [hfun, gridInner_add_left, ← gridDirichletEnergy_def, gridInner_def, gridNormSq_def]
  congr 1
  have hterm : ∀ idx : Fin d → Fin N,
      ⟪k • (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx) +
          α • euclidCross (mPrev idx)
            (euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx))),
          (-neumannFDLaplacian d N h u) idx⟫ =
        k * α * ‖euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx)‖ ^ 2 := fun idx ↦ by
    rw [Pi.neg_apply, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      inner_neg_right, inner_neg_right, inner_self_euclidCross_right, neg_zero, zero_add,
      inner_euclidCross_euclidCross_right]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Unconditional injectivity of Step 1** (`proposedStepOneLM`) for all $k \ge 0$, $\alpha \ge 0$,
and $h > 0$, without any time-step restriction or unit-norm assumption on $m_{\mathrm{prev}}$. -/
theorem proposedStepOneLM_injective {d N : ℕ} {k h α : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (proposedStepOneLM d N k h α mPrev) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hid := gridInner_proposedStepOneLM_neg_laplacian d N k h α mPrev u
  rw [hu, gridInner_zero_left] at hid
  have henergy_nn : 0 ≤ gridDirichletEnergy d N h u := gridDirichletEnergy_nonneg hh.le u
  have hdiss_nn : 0 ≤ k * α * gridNormSq d N h
      (fun idx ↦ euclidCross (mPrev idx) (neumannFDLaplacian d N h u idx)) :=
    mul_nonneg (mul_nonneg hk hα) (gridNormSq_nonneg hh.le _)
  have henergy0 : gridDirichletEnergy d N h u = 0 := by linarith
  have hlap0 : neumannFDLaplacian d N h u = 0 :=
    (gridDirichletEnergy_eq_zero_iff_neumannFDLaplacian_eq_zero hh u).mp henergy0
  ext idx c
  have huidx := congrFun hu idx
  rw [proposedStepOneLM_def, hlap0, Pi.zero_apply, euclidCross_zero_right,
    euclidCross_zero_right, smul_zero, add_zero, smul_zero, add_zero] at huidx
  rw [huidx, Pi.zero_apply]

/-- Unconditional bijectivity of Step 1 (`proposedStepOneLM`) for $k \ge 0$, $h > 0$,
$\alpha \ge 0$. -/
theorem proposedStepOneLM_bijective {d N : ℕ} {k h α : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (proposedStepOneLM d N k h α mPrev) :=
  ⟨proposedStepOneLM_injective hk hh hα mPrev,
    LinearMap.injective_iff_surjective.mp (proposedStepOneLM_injective hk hh hα mPrev)⟩

/-- Linear equivalence for the Step 1 linear operator `proposedStepOneLM` when $k \ge 0$, $h > 0$,
and $\alpha \ge 0$. -/
noncomputable def proposedStepOneEquiv (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.ofBijective (proposedStepOneLM d N k h α mPrev)
    (proposedStepOneLM_bijective hk hh hα mPrev)

/-- Definitional unfolding of `proposedStepOneEquiv`. -/
theorem proposedStepOneEquiv_def (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedStepOneEquiv d N k h α hk hh hα mPrev =
      LinearEquiv.ofBijective (proposedStepOneLM d N k h α mPrev)
        (proposedStepOneLM_bijective hk hh hα mPrev) := by
  rfl

/-- Application of `proposedStepOneEquiv` agrees with `proposedStepOneLM`. -/
@[simp]
theorem proposedStepOneEquiv_apply (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedStepOneEquiv d N k h α hk hh hα mPrev u =
      proposedStepOneLM d N k h α mPrev u := by
  rfl

/-- Unique closed-form Step 1 predictor $\tilde{m}^{n+1}$ of the proposed scheme. -/
noncomputable def proposedStepOneUpdate (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3) :=
  (proposedStepOneEquiv d N k h α hk hh hα mPrev).symm mPrev

/-- Definitional unfolding of `proposedStepOneUpdate`. -/
theorem proposedStepOneUpdate_def (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedStepOneUpdate d N k h α hk hh hα mPrev =
      (proposedStepOneEquiv d N k h α hk hh hα mPrev).symm mPrev := by
  rfl

/-- **Unconditional unique solvability of Step 1** (`IsProposedStepOne`) for $k > 0$, $h > 0$, and
$\alpha \ge 0$. -/
theorem existsUnique_isProposedStepOne {d N : ℕ} {k h α : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! mTilde, IsProposedStepOne d N k h α mPrev mTilde := by
  refine ⟨proposedStepOneUpdate d N k h α hk.le hh hα mPrev, ?_, fun mTilde hm ↦ ?_⟩
  · dsimp only
    rw [← proposedStepOneLM_eq_iff hk.ne']
    exact (proposedStepOneEquiv d N k h α hk.le hh hα mPrev).apply_symm_apply mPrev
  · dsimp only at hm
    rw [← proposedStepOneLM_eq_iff hk.ne'] at hm
    have hleft : proposedStepOneEquiv d N k h α hk.le hh hα mPrev mTilde = mPrev := hm
    rw [proposedStepOneUpdate_def]
    exact ((proposedStepOneEquiv d N k h α hk.le hh hα mPrev).eq_symm_apply).mpr hleft

/-- Exact discrete Dirichlet energy balance along Step 1 of the proposed method when $k \neq 0$:
$E_h(\tilde{m}) - E_h(m_{\mathrm{prev}}) + E_h(\tilde{m} - m_{\mathrm{prev}}) =
-2 k \alpha \|m_{\mathrm{prev}} \times \Delta_h \tilde{m}\|_h^2$. -/
theorem gridDirichletEnergy_identity_of_isProposedStepOne {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    {mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsProposedStepOne d N k h α mPrev mTilde) :
    gridDirichletEnergy d N h mTilde - gridDirichletEnergy d N h mPrev +
      gridDirichletEnergy d N h (mTilde - mPrev) =
        -2 * k * α * gridNormSq d N h
          (fun idx ↦ euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)) := by
  have hinner :
      gridInner d N h (mTilde - mPrev) (-neumannFDLaplacian d N h mTilde) =
        -k * α * gridNormSq d N h
          (fun idx ↦ euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)) := by
    rw [gridInner_def, gridNormSq_def]
    have hpt : ∀ idx : Fin d → Fin N,
        ⟪(mTilde - mPrev) idx, (-neumannFDLaplacian d N h mTilde) idx⟫ =
          -k * α * ‖euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)‖ ^ 2 :=
      fun idx ↦ by
        have heq := (isProposedStepOne_iff d N k h α mPrev mTilde).mp hstep idx
        have hdiff : mTilde idx - mPrev idx =
            k • (-euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) -
              α • euclidCross (mPrev idx)
                (euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx))) := by
          calc mTilde idx - mPrev idx
              = k • (k⁻¹ • (mTilde idx - mPrev idx)) := by
                rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
            _ = _ := by rw [heq]
        rw [Pi.sub_apply, hdiff, Pi.neg_apply, real_inner_smul_left, inner_sub_left,
          inner_neg_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
          inner_self_euclidCross_right, neg_zero, inner_euclidCross_euclidCross_right]
        ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hpol := gridInner_sub_neg_neumannFDLaplacian d N h mTilde mPrev
  linarith

/-- Discrete Dirichlet energy dissipation along Step 1 of the proposed scheme for $k > 0$,
$h \ge 0$, and $\alpha \ge 0$: $E_h(\tilde{m}) \le E_h(m_{\mathrm{prev}})$. -/
theorem gridDirichletEnergy_proposedStepOne_le {d N : ℕ} {k h α : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hα : 0 ≤ α) {mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsProposedStepOne d N k h α mPrev mTilde) :
    gridDirichletEnergy d N h mTilde ≤ gridDirichletEnergy d N h mPrev := by
  have hid := gridDirichletEnergy_identity_of_isProposedStepOne hk.ne' hstep
  have hnn_diff : 0 ≤ gridDirichletEnergy d N h (mTilde - mPrev) :=
    gridDirichletEnergy_nonneg hh (mTilde - mPrev)
  have hnn_diss : 0 ≤ k * α * gridNormSq d N h
      (fun idx ↦ euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)) :=
    mul_nonneg (mul_nonneg hk.le hα) (gridNormSq_nonneg hh _)
  linarith

/-- Effective precession vector $\Delta_h \tilde{m} + \alpha\, m_{\mathrm{prev}} \times
\Delta_h \tilde{m}$ driving Step 2 of the proposed scheme. -/
noncomputable def proposedEffectiveField (d N : ℕ) (h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  neumannFDLaplacian d N h mTilde idx +
    α • euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx)

/-- Definitional unfolding of `proposedEffectiveField`. -/
theorem proposedEffectiveField_def (d N : ℕ) (h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    proposedEffectiveField d N h α mPrev mTilde idx =
      neumannFDLaplacian d N h mTilde idx +
        α • euclidCross (mPrev idx) (neumannFDLaplacian d N h mTilde idx) := by
  rfl

/-- Exact reduction of Step 2 (`IsProposedStepTwo`) to cellwise Crank--Nicolson linear precession
with effective field `proposedEffectiveField`. -/
theorem isProposedStepTwo_iff_forall_crankNicolsonPrecession (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepTwo d N k h α mPrev mTilde mNext ↔
      ∀ idx : Fin d → Fin N,
        IsCrankNicolsonPrecessionStep k
          (proposedEffectiveField d N h α mPrev mTilde idx) (mPrev idx) (mNext idx) := by
  rw [isProposedStepTwo_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [isCrankNicolsonPrecessionStep_iff, proposedEffectiveField_def, euclidCross_add_right,
    euclidCross_smul_right, neg_add]
  rfl

/-- Closed-form Cayley update map for Step 2 of the proposed scheme. -/
noncomputable def proposedStepTwoUpdate (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  cnPrecessionUpdate k (proposedEffectiveField d N h α mPrev mTilde idx) (mPrev idx)

/-- Definitional unfolding of `proposedStepTwoUpdate`. -/
theorem proposedStepTwoUpdate_def (d N : ℕ) (k h α : ℝ)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedStepTwoUpdate d N k h α mPrev mTilde = fun idx ↦
      cnPrecessionUpdate k (proposedEffectiveField d N h α mPrev mTilde idx) (mPrev idx) := by
  rfl

/-- **Unconditional unique solvability of Step 2** (`IsProposedStepTwo`) for every nonzero time step
$k \neq 0$. -/
theorem existsUnique_isProposedStepTwo {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    (mPrev mTilde : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! mNext, IsProposedStepTwo d N k h α mPrev mTilde mNext := by
  refine ⟨proposedStepTwoUpdate d N k h α mPrev mTilde, ?_, fun mNext hm ↦ ?_⟩
  · dsimp only
    rw [isProposedStepTwo_iff_forall_crankNicolsonPrecession]
    intro idx
    exact isCrankNicolsonPrecessionStep_cnPrecessionUpdate hk _ _
  · dsimp only at hm
    rw [isProposedStepTwo_iff_forall_crankNicolsonPrecession] at hm
    funext idx
    exact (isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate hk _ _ _).mp (hm idx)

/-- Combined next-step update map $\mathbf{m}_h^n \mapsto \mathbf{m}_h^{n+1}$ of the proposed
two-step scheme for $k \ge 0$, $h > 0$, $\alpha \ge 0$. -/
noncomputable def proposedNextUpdate (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3) :=
  proposedStepTwoUpdate d N k h α mPrev (proposedStepOneUpdate d N k h α hk hh hα mPrev)

/-- Definitional unfolding of `proposedNextUpdate`. -/
theorem proposedNextUpdate_def (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedNextUpdate d N k h α hk hh hα mPrev =
      proposedStepTwoUpdate d N k h α mPrev (proposedStepOneUpdate d N k h α hk hh hα mPrev) := by
  rfl

/-- The canonical pair `(proposedStepOneUpdate, proposedNextUpdate)` satisfies
`IsProposedSchemeStep` whenever $k > 0$, $h > 0$, and $\alpha \ge 0$. -/
theorem isProposedSchemeStep_updates {d N : ℕ} {k h α : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedSchemeStep d N k h α mPrev
      (proposedStepOneUpdate d N k h α hk.le hh hα mPrev)
      (proposedNextUpdate d N k h α hk.le hh hα mPrev) := by
  refine ⟨?_, ?_⟩
  · rw [← proposedStepOneLM_eq_iff hk.ne']
    exact (proposedStepOneEquiv d N k h α hk.le hh hα mPrev).apply_symm_apply mPrev
  · rw [isProposedStepTwo_iff_forall_crankNicolsonPrecession]
    intro idx
    exact isCrankNicolsonPrecessionStep_cnPrecessionUpdate hk.ne' _ _

/-- **Combined unconditional unique solvability of the proposed two-step scheme**: for every $k
> 0$, $h > 0$, $\alpha \ge 0$, and previous grid field
$m_{\mathrm{prev}}$, there is a unique pair $(\tilde{m}, m_{\mathrm{next}})$ solving Steps 1 and 2.
-/
theorem existsUnique_isProposedSchemeStep {d N : ℕ} {k h α : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hα : 0 ≤ α) (mPrev : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! p : ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) ×
        ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)),
      IsProposedSchemeStep d N k h α mPrev p.1 p.2 := by
  refine ⟨(proposedStepOneUpdate d N k h α hk.le hh hα mPrev,
      proposedNextUpdate d N k h α hk.le hh hα mPrev),
    isProposedSchemeStep_updates hk hh hα mPrev, fun ⟨mTilde, mNext⟩ ⟨h1, h2⟩ ↦ ?_⟩
  have hm1 : mTilde = proposedStepOneUpdate d N k h α hk.le hh hα mPrev := by
    rw [← proposedStepOneLM_eq_iff hk.ne'] at h1
    rw [proposedStepOneUpdate_def]
    exact ((proposedStepOneEquiv d N k h α hk.le hh hα mPrev).eq_symm_apply).mpr h1
  subst hm1
  have hm2 : mNext = proposedNextUpdate d N k h α hk.le hh hα mPrev := by
    funext idx
    rw [isProposedStepTwo_iff_forall_crankNicolsonPrecession] at h2
    exact (isCrankNicolsonPrecessionStep_iff_eq_cnPrecessionUpdate hk.ne' _ _ _).mp (h2 idx)
  exact Prod.ext rfl hm2

/-- **Pointwise Euclidean norm preservation of Step 2 of the proposed scheme**:
$\|m_{\mathrm{next}}(\mathrm{idx})\|_2 = \|m_{\mathrm{prev}}(\mathrm{idx})\|_2$ for $k \neq 0$. -/
theorem norm_eq_of_isProposedStepTwo {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    {mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsProposedStepTwo d N k h α mPrev mTilde mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isCrankNicolsonPrecessionStep hk
    ((isProposedStepTwo_iff_forall_crankNicolsonPrecession d N k h α mPrev mTilde mNext).mp
      hstep idx)

/-- **Pointwise Euclidean norm preservation of the proposed two-step scheme** (`k ≠ 0`). -/
theorem norm_eq_of_isProposedSchemeStep {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    {mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsProposedSchemeStep d N k h α mPrev mTilde mNext) (idx : Fin d → Fin N) :
    ‖mNext idx‖ = ‖mPrev idx‖ :=
  norm_eq_of_isProposedStepTwo hk hstep.2 idx

/-- Discrete $L^2$ norm preservation along any step of the proposed two-step scheme (`k ≠ 0`). -/
theorem gridNormSq_eq_of_isProposedSchemeStep {d N : ℕ} {k h α : ℝ} (hk : k ≠ 0)
    {mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hstep : IsProposedSchemeStep d N k h α mPrev mTilde mNext) :
    gridNormSq d N h mNext = gridNormSq d N h mPrev :=
  gridNormSq_eq_of_forall_norm_eq_prop h (norm_eq_of_isProposedSchemeStep hk hstep)

/-- Discrete trajectory generated by iterating `proposedNextUpdate` from initial grid field `m₀`
when $k \ge 0$, $h > 0$, $\alpha \ge 0$. -/
noncomputable def proposedTrajectory (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ℕ → (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)
  | 0 => m₀
  | n + 1 => proposedNextUpdate d N k h α hk hh hα (proposedTrajectory d N k h α hk hh hα m₀ n)

/-- Zero-step unfolding of `proposedTrajectory`. -/
@[simp]
theorem proposedTrajectory_zero (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    proposedTrajectory d N k h α hk hh hα m₀ 0 = m₀ := by
  rfl

/-- Successor unfolding of `proposedTrajectory`. -/
@[simp]
theorem proposedTrajectory_succ (d N : ℕ) (k h α : ℝ) (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    proposedTrajectory d N k h α hk hh hα m₀ (n + 1) =
      proposedNextUpdate d N k h α hk hh hα (proposedTrajectory d N k h α hk hh hα m₀ n) := by
  rfl

/-- Pointwise norm conservation along all time steps of `proposedTrajectory`. -/
theorem norm_proposedTrajectory_eq {d N : ℕ} {k h α : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (n : ℕ) (idx : Fin d → Fin N) :
    ‖proposedTrajectory d N k h α hk hh hα m₀ n idx‖ = ‖m₀ idx‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [proposedTrajectory_succ, proposedNextUpdate_def, proposedStepTwoUpdate_def,
      norm_cnPrecessionUpdate, ih]

/-- **Unit-sphere invariance of `proposedTrajectory`**: if $\|m_0(\mathrm{idx})\|_2 = 1$ at every
grid cell, then $\|m^n(\mathrm{idx})\|_2 = 1$ for every time index $n \in \mathbb{N}$ and cell
`idx`. -/
theorem norm_proposedTrajectory_eq_one {d N : ℕ} {k h α : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) {m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)}
    (hm₀ : ∀ idx, ‖m₀ idx‖ = 1) (n : ℕ) (idx : Fin d → Fin N) :
    ‖proposedTrajectory d N k h α hk hh hα m₀ n idx‖ = 1 :=
  (norm_proposedTrajectory_eq hk hh hα m₀ n idx).trans (hm₀ idx)

/-- Discrete $L^2$ norm conservation along all time steps of `proposedTrajectory`. -/
theorem gridNormSq_proposedTrajectory_eq {d N : ℕ} {k h α : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hα : 0 ≤ α) (m₀ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    gridNormSq d N h (proposedTrajectory d N k h α hk hh hα m₀ n) = gridNormSq d N h m₀ :=
  gridNormSq_eq_of_forall_norm_eq_prop h (norm_proposedTrajectory_eq hk hh hα m₀ n)

/-- Specialization of Step 2 (`IsProposedStepTwo`) to the undamped equation `\label{eq-alpha-0}`
($\alpha = 0$), reducing directly to Crank--Nicolson precession around $\Delta_h \tilde{m}$. -/
theorem isProposedStepTwo_zero_alpha_iff (d N : ℕ) (k h : ℝ)
    (mPrev mTilde mNext : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    IsProposedStepTwo d N k h 0 mPrev mTilde mNext ↔
      ∀ idx : Fin d → Fin N,
        IsCrankNicolsonPrecessionStep k
          (neumannFDLaplacian d N h mTilde idx) (mPrev idx) (mNext idx) := by
  simp only [isProposedStepTwo_iff, zero_smul, sub_zero, isCrankNicolsonPrecessionStep_iff]

end ProposedScheme

end Papers.arxiv_2602_12676
