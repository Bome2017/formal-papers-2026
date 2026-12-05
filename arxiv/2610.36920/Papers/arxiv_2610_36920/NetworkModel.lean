module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Papers.arxiv_2610_36920.Defs
public import Papers.arxiv_2610_36920.EquilibriaAndSpectrum
public import Papers.arxiv_2610_36920.GeneralDDE

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Region Coupled Delayed Wilson--Cowan Neural Mass Network

Exact single-region recovery, block-matrix formulation, global well-posedness, positive invariance
of `[0, 1]^{2N}`, Fréchet linearisation at spatially uniform equilibria, eigenvector mode reduction,
and complete Schur-based `2N × 2N` characteristic determinant factorization for the `N`-region
coupled Wilson--Cowan network with equal delays (`Section 7.1`, `eqn:network` of Martin R. Nelson
and Jonathan J. Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation
Analysis Approach*, `arXiv:2610.36920v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36920.finOneSumEquiv`, `Papers.arxiv_2610_36920.networkWCRHS_fin_one_zero`,
  `Papers.arxiv_2610_36920.networkDelayJacReal_fin_one_zero`: exact recovery of the
  two-population Wilson--Cowan model (`eqn:WC`) and its delayed Jacobian when `N = 1` and `ε = 0`.
* `Papers.arxiv_2610_36920.networkWCRHS_eq_blockMatrix`: `2N × 2N` block-matrix representation
  in terms of `networkEqualDelayMatrix p W ε`.
* `Papers.arxiv_2610_36920.networkWCLipConst`,
  `Papers.arxiv_2610_36920.networkWCRHS_lipschitz`,
  `Papers.arxiv_2610_36920.isStepLipschitz_networkWCRHS`,
  `Papers.arxiv_2610_36920.existsUnique_isGlobalConstantDelaySol_networkWCRHS`,
  `Papers.arxiv_2610_36920.networkWCRHS_invariant_unitBox`: global Lipschitzness, global
  well-posedness, and `[0, 1]^{2N}` positive invariance.
* `Papers.arxiv_2610_36920.uniformNetworkState`,
  `Papers.arxiv_2610_36920.networkWCRHS_uniform_eq_zero_iff`,
  `Papers.arxiv_2610_36920.isEquilibrium_networkWCRHS_uniform_iff`,
  `Papers.arxiv_2610_36920.hasFDerivAt_networkWCRHS_at_uniform`: constant-row-sum spatially
  uniform equilibrium reduction (`a ↦ a + ε r`) and explicit Fréchet derivative.
* `Papers.arxiv_2610_36920.shiftedWCModesMatrix`,
  `Papers.arxiv_2610_36920.networkDelayJac_mulVec_eigenvector`,
  `Papers.arxiv_2610_36920.network_delayCharQuasipoly_eq_zero_of_eigenvector`,
  `Papers.arxiv_2610_36920.exists_unitary_network_delayCharQuasipoly_eq_prod`,
  `Papers.arxiv_2610_36920.exists_unitary_network_delayCharQuasipoly_symmetric_eq_prod`:
  eigenvector reduction, full `2N × 2N` Schur characteristic determinant factorization, and
  symmetric scalar splitting over all network modes `γ = T i i`.

## Source correspondence

* `DDEsSIAMRev.tex`: Section `\label{sec:networks}`
  (`Section 7.1`, lines 380--402, Equation `\eqref{eqn:network}`, `arXiv:2610.36920v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

open Filter Function Matrix Metric Set

/-! ### 1. Single-Region Recovery (`N = 1, ε = 0`) and Block-Matrix Representation -/

/-- Canonical equivalence `(Fin 1 ⊕ Fin 1) ≃ Fin 2` sending `Sum.inl 0 ↦ 0` and `Sum.inr 0 ↦ 1`.
-/
@[expose] def finOneSumEquiv : (Fin 1 ⊕ Fin 1) ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv k := by
    rcases k with i | i <;> fin_cases i <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

@[simp]
lemma finOneSumEquiv_inl (i : Fin 1) : finOneSumEquiv (Sum.inl i) = 0 := rfl

@[simp]
lemma finOneSumEquiv_inr (i : Fin 1) : finOneSumEquiv (Sum.inr i) = 1 := rfl

@[simp]
lemma finOneSumEquiv_symm_zero : finOneSumEquiv.symm 0 = Sum.inl 0 := rfl

@[simp]
lemma finOneSumEquiv_symm_one : finOneSumEquiv.symm 1 = Sum.inr 0 := rfl

/-- When `N = 1` and `ε = 0`, the network right-hand side `networkWCRHS p W 0` recovers the
two-population Wilson--Cowan vector field `wcRHS p` (`eqn:WC`) under `finOneSumEquiv`. -/
theorem networkWCRHS_fin_one_zero (p : WCParams) (W : Matrix (Fin 1) (Fin 1) ℝ)
    (x xd : Fin 2 → ℝ) :
    networkWCRHS p W 0 (x ∘ finOneSumEquiv) (xd ∘ finOneSumEquiv) =
      wcRHS p x xd ∘ finOneSumEquiv := by
  ext k
  rcases k with i | i <;> fin_cases i
  · simp [networkWCRHS_inl, wcRHS_zero]
  · simp [networkWCRHS_inr, wcRHS_one]

/-- When `N = 1` and `ε = 0`, reindexing `networkDelayJacReal p W 0 uStar vStar` along
`finOneSumEquiv` recovers `wcJacDelayReal p uStar vStar`. -/
theorem networkDelayJacReal_fin_one_zero (p : WCParams) (W : Matrix (Fin 1) (Fin 1) ℝ)
    (uStar vStar : ℝ) :
    Matrix.reindex finOneSumEquiv finOneSumEquiv
        (networkDelayJacReal p W 0 uStar vStar) =
      wcJacDelayReal p uStar vStar := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [networkDelayJacReal_def, Matrix.reindex_apply]

/-- Block-matrix formulation of the equal-delay network right-hand side (`Section 7.1`, lines
394--396) in terms of `networkEqualDelayMatrix p W ε`. -/
theorem networkWCRHS_eq_blockMatrix {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (x xd : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    networkWCRHS p W ε x xd (Sum.inl i) =
        -x (Sum.inl i) +
          wcSigmoid p.β ((networkEqualDelayMatrix p W ε).mulVec xd (Sum.inl i) + p.P) ∧
      networkWCRHS p W ε x xd (Sum.inr i) =
        -x (Sum.inr i) +
          wcSigmoid p.β ((networkEqualDelayMatrix p W ε).mulVec xd (Sum.inr i) + p.Q) := by
  have hinl : (networkEqualDelayMatrix p W ε).mulVec xd (Sum.inl i) =
      p.a * xd (Sum.inl i) + p.b * xd (Sum.inr i) + ε * ∑ j : Fin N, W i j * xd (Sum.inl j) := by
    rw [networkEqualDelayMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i (fun j ↦ p.a * xd (Sum.inl j))]
    simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have hinr : (networkEqualDelayMatrix p W ε).mulVec xd (Sum.inr i) =
      p.c * xd (Sum.inl i) + p.d * xd (Sum.inr i) := by
    rw [networkEqualDelayMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [networkWCRHS_inl, networkWCRHS_inr, hinl, hinr]
  exact ⟨rfl, rfl⟩

/-! ### 2. Global Well-Posedness and Positive Invariance of `[0, 1]^{2N}` -/

private lemma continuous_sum_fin {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_fin {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (S : Set α) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Global Lipschitz constant for the `N`-region coupled Wilson--Cowan vector field
`networkWCRHS p W ε`. -/
@[expose] noncomputable def networkWCLipConst {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) : ℝ :=
  1 + (|p.β| / 4) *
    max (|p.a| + |p.b| + |ε| * (∑ i : Fin N, ∑ j : Fin N, |W i j|)) (|p.c| + |p.d|)

lemma networkWCLipConst_def {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) :
    networkWCLipConst p W ε =
      1 + (|p.β| / 4) *
        max (|p.a| + |p.b| + |ε| * (∑ i : Fin N, ∑ j : Fin N, |W i j|)) (|p.c| + |p.d|) := rfl

lemma networkWCLipConst_nonneg {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    0 ≤ networkWCLipConst p W ε := by
  rw [networkWCLipConst_def]
  have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |W i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Global joint Lipschitz bound for `networkWCRHS p W ε` on
`(Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ)`. -/
theorem networkWCRHS_lipschitz {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ)
    (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N → ℝ) :
    ‖networkWCRHS p W ε x₁ y₁ - networkWCRHS p W ε x₂ y₂‖ ≤
      networkWCLipConst p W ε * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hLip : 0 ≤ networkWCLipConst p W ε := networkWCLipConst_nonneg p W ε
  have h1le : (1 : ℝ) ≤ networkWCLipConst p W ε := by
    rw [networkWCLipConst_def]
    have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |W i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmax_nn : 0 ≤
        max (|p.a| + |p.b| + |ε| * ∑ i : Fin N, ∑ j : Fin N, |W i j|) (|p.c| + |p.d|) :=
      le_max_of_le_right (by positivity)
    linarith [mul_nonneg (show 0 ≤ |p.β| / 4 by positivity) hmax_nn]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  have hy_norm : ∀ m : Fin N ⊕ Fin N, |y₁ m - y₂ m| ≤ ‖y₁ - y₂‖ := fun m ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ - y₂) m
  have hx_norm : |x₁ k - x₂ k| ≤ ‖x₁ - x₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) k
  rcases k with i | i
  · simp only [Pi.sub_apply, networkWCRHS_inl, Real.norm_eq_abs]
    set z₁ := p.a * y₁ (Sum.inl i) + p.b * y₁ (Sum.inr i) +
      ε * ∑ j : Fin N, W i j * y₁ (Sum.inl j) + p.P
    set z₂ := p.a * y₂ (Sum.inl i) + p.b * y₂ (Sum.inr i) +
      ε * ∑ j : Fin N, W i j * y₂ (Sum.inl j) + p.P
    have hW_row : ∑ j : Fin N, |W i j| ≤ ∑ i' : Fin N, ∑ j : Fin N, |W i' j| :=
      Finset.single_le_sum (f := fun i' : Fin N ↦ ∑ j : Fin N, |W i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsum_bd : |∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))| ≤
        (∑ j : Fin N, |W i j|) * ‖y₁ - y₂‖ := by
      calc |∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))|
          ≤ ∑ j : Fin N, |W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, |W i j| * |y₁ (Sum.inl j) - y₂ (Sum.inl j)| := by
            simp only [abs_mul]
        _ ≤ ∑ j : Fin N, |W i j| * ‖y₁ - y₂‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_norm _) (abs_nonneg _)
        _ = (∑ j : Fin N, |W i j|) * ‖y₁ - y₂‖ := (Finset.sum_mul _ _ _).symm
    have hz_diff : z₁ - z₂ = p.a * (y₁ (Sum.inl i) - y₂ (Sum.inl i)) +
        p.b * (y₁ (Sum.inr i) - y₂ (Sum.inr i)) +
        ε * ∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j)) := by
      dsimp only [z₁, z₂]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      ring
    have hz_bd : |z₁ - z₂| ≤
        (|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) * ‖y₁ - y₂‖ := by
      rw [hz_diff]
      calc |p.a * (y₁ (Sum.inl i) - y₂ (Sum.inl i)) +
              p.b * (y₁ (Sum.inr i) - y₂ (Sum.inr i)) +
              ε * ∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))|
          ≤ |p.a * (y₁ (Sum.inl i) - y₂ (Sum.inl i)) +
              p.b * (y₁ (Sum.inr i) - y₂ (Sum.inr i))| +
              |ε * ∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))| := abs_add_le _ _
        _ ≤ (|p.a * (y₁ (Sum.inl i) - y₂ (Sum.inl i))| +
              |p.b * (y₁ (Sum.inr i) - y₂ (Sum.inr i))|) +
              |ε| * |∑ j : Fin N, W i j * (y₁ (Sum.inl j) - y₂ (Sum.inl j))| := by
            gcongr
            · exact abs_add_le _ _
            · exact (abs_mul _ _).le
        _ ≤ (|p.a| * ‖y₁ - y₂‖ + |p.b| * ‖y₁ - y₂‖) +
              |ε| * ((∑ i' : Fin N, ∑ j : Fin N, |W i' j|) * ‖y₁ - y₂‖) := by
            rw [abs_mul, abs_mul]
            gcongr
            · exact hy_norm _
            · exact hy_norm _
            · exact hsum_bd.trans (mul_le_mul_of_nonneg_right hW_row (norm_nonneg _))
        _ = (|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) * ‖y₁ - y₂‖ := by ring
    have hs := (wcSigmoid_lipschitz p.β z₁ z₂).trans
      (mul_le_mul_of_nonneg_left hz_bd (by positivity))
    have hcoeff : (|p.β| / 4) * (|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) ≤
        networkWCLipConst p W ε := by
      rw [networkWCLipConst_def]
      have hle : |p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j| ≤
          max (|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) (|p.c| + |p.d|) :=
        le_max_left _ _
      nlinarith [abs_nonneg p.β]
    calc |-x₁ (Sum.inl i) + wcSigmoid p.β z₁ - (-x₂ (Sum.inl i) + wcSigmoid p.β z₂)|
        = |-(x₁ (Sum.inl i) - x₂ (Sum.inl i)) + (wcSigmoid p.β z₁ - wcSigmoid p.β z₂)| := by
            ring_nf
      _ ≤ |-(x₁ (Sum.inl i) - x₂ (Sum.inl i))| + |wcSigmoid p.β z₁ - wcSigmoid p.β z₂| :=
            abs_add_le _ _
      _ ≤ ‖x₁ - x₂‖ + (|p.β| / 4) *
            ((|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) * ‖y₁ - y₂‖) := by
            rw [abs_neg]
            exact add_le_add hx_norm hs
      _ ≤ networkWCLipConst p W ε * ‖x₁ - x₂‖ + networkWCLipConst p W ε * ‖y₁ - y₂‖ := by
            have hA : ‖x₁ - x₂‖ ≤ networkWCLipConst p W ε * ‖x₁ - x₂‖ := by
              nlinarith [norm_nonneg (x₁ - x₂)]
            have hB : (|p.β| / 4) *
                ((|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) * ‖y₁ - y₂‖) ≤
                networkWCLipConst p W ε * ‖y₁ - y₂‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            linarith
      _ = networkWCLipConst p W ε * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
  · simp only [Pi.sub_apply, networkWCRHS_inr, Real.norm_eq_abs]
    set z₁ := p.c * y₁ (Sum.inl i) + p.d * y₁ (Sum.inr i) + p.Q
    set z₂ := p.c * y₂ (Sum.inl i) + p.d * y₂ (Sum.inr i) + p.Q
    have hz_bd : |z₁ - z₂| ≤ (|p.c| + |p.d|) * ‖y₁ - y₂‖ := by
      calc |z₁ - z₂|
          = |p.c * (y₁ (Sum.inl i) - y₂ (Sum.inl i)) +
              p.d * (y₁ (Sum.inr i) - y₂ (Sum.inr i))| := by
              dsimp only [z₁, z₂]; ring_nf
        _ ≤ |p.c * (y₁ (Sum.inl i) - y₂ (Sum.inl i))| +
              |p.d * (y₁ (Sum.inr i) - y₂ (Sum.inr i))| := abs_add_le _ _
        _ = |p.c| * |y₁ (Sum.inl i) - y₂ (Sum.inl i)| +
              |p.d| * |y₁ (Sum.inr i) - y₂ (Sum.inr i)| := by rw [abs_mul, abs_mul]
        _ ≤ |p.c| * ‖y₁ - y₂‖ + |p.d| * ‖y₁ - y₂‖ := by
            gcongr <;> exact hy_norm _
        _ = (|p.c| + |p.d|) * ‖y₁ - y₂‖ := by ring
    have hs := (wcSigmoid_lipschitz p.β z₁ z₂).trans
      (mul_le_mul_of_nonneg_left hz_bd (by positivity))
    have hcoeff : (|p.β| / 4) * (|p.c| + |p.d|) ≤ networkWCLipConst p W ε := by
      rw [networkWCLipConst_def]
      have hle : |p.c| + |p.d| ≤
          max (|p.a| + |p.b| + |ε| * ∑ i' : Fin N, ∑ j : Fin N, |W i' j|) (|p.c| + |p.d|) :=
        le_max_right _ _
      nlinarith [abs_nonneg p.β]
    calc |-x₁ (Sum.inr i) + wcSigmoid p.β z₁ - (-x₂ (Sum.inr i) + wcSigmoid p.β z₂)|
        = |-(x₁ (Sum.inr i) - x₂ (Sum.inr i)) + (wcSigmoid p.β z₁ - wcSigmoid p.β z₂)| := by
            ring_nf
      _ ≤ |-(x₁ (Sum.inr i) - x₂ (Sum.inr i))| + |wcSigmoid p.β z₁ - wcSigmoid p.β z₂| :=
            abs_add_le _ _
      _ ≤ ‖x₁ - x₂‖ + (|p.β| / 4) * ((|p.c| + |p.d|) * ‖y₁ - y₂‖) := by
            rw [abs_neg]
            exact add_le_add hx_norm hs
      _ ≤ networkWCLipConst p W ε * ‖x₁ - x₂‖ + networkWCLipConst p W ε * ‖y₁ - y₂‖ := by
            have hA : ‖x₁ - x₂‖ ≤ networkWCLipConst p W ε * ‖x₁ - x₂‖ := by
              nlinarith [norm_nonneg (x₁ - x₂)]
            have hB : (|p.β| / 4) * ((|p.c| + |p.d|) * ‖y₁ - y₂‖) ≤
                networkWCLipConst p W ε * ‖y₁ - y₂‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            linarith
      _ = networkWCLipConst p W ε * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring

lemma continuous_networkWCRHS {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    Continuous (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
      networkWCRHS p W ε q.1 q.2) := by
  refine continuous_pi fun k ↦ ?_
  rcases k with i | i
  · simp only [networkWCRHS_inl]
    refine ((continuous_apply (Sum.inl i)).comp continuous_fst).neg.add ?_
    refine (continuous_wcSigmoid p.β).comp ?_
    exact (((((continuous_const.mul ((continuous_apply (Sum.inl i)).comp continuous_snd)).add
      (continuous_const.mul ((continuous_apply (Sum.inr i)).comp continuous_snd))).add
      (continuous_const.mul (continuous_sum_fin Finset.univ _ fun j _ ↦
        continuous_const.mul ((continuous_apply (Sum.inl j)).comp continuous_snd))))).add
      continuous_const)
  · simp only [networkWCRHS_inr]
    exact ((continuous_apply (Sum.inr i)).comp continuous_fst).neg.add
      ((continuous_wcSigmoid p.β).comp
        (((continuous_const.mul ((continuous_apply (Sum.inl i)).comp continuous_snd)).add
          (continuous_const.mul ((continuous_apply (Sum.inr i)).comp continuous_snd))).add
          continuous_const))

/-- The autonomous network Wilson--Cowan vector field `fun _ ↦ networkWCRHS p W ε` is globally
step-Lipschitz (with instantaneous spatial Lipschitz constant `1`). -/
theorem isStepLipschitz_networkWCRHS {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) :
    ODE.IsStepLipschitz (fun _ ↦ networkWCRHS p W ε) := by
  rw [ODE.isStepLipschitz_iff]
  refine ODE.isStepLipschitzOn_of_lipschitz (K := 1) ?_ fun _ _ xd x y ↦ ?_
  · exact ((continuous_networkWCRHS p W ε).comp continuous_snd).continuousOn
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    rcases k with i | i
    · simp only [Pi.sub_apply, networkWCRHS_inl, Real.norm_eq_abs, one_mul]
      rw [show -x (Sum.inl i) + wcSigmoid p.β (p.a * xd (Sum.inl i) + p.b * xd (Sum.inr i) +
            ε * ∑ j : Fin N, W i j * xd (Sum.inl j) + p.P) -
          (-y (Sum.inl i) + wcSigmoid p.β (p.a * xd (Sum.inl i) + p.b * xd (Sum.inr i) +
            ε * ∑ j : Fin N, W i j * xd (Sum.inl j) + p.P)) =
          -(x (Sum.inl i) - y (Sum.inl i)) by ring, abs_neg]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) (Sum.inl i)
    · simp only [Pi.sub_apply, networkWCRHS_inr, Real.norm_eq_abs, one_mul]
      rw [show -x (Sum.inr i) + wcSigmoid p.β (p.c * xd (Sum.inl i) + p.d * xd (Sum.inr i) +
            p.Q) -
          (-y (Sum.inr i) + wcSigmoid p.β (p.c * xd (Sum.inl i) + p.d * xd (Sum.inr i) +
            p.Q)) =
          -(x (Sum.inr i) - y (Sum.inr i)) by ring, abs_neg]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) (Sum.inr i)

/-- **Global well-posedness of the equal-delay `N`-region Wilson--Cowan network (`eqn:network`)**:
for any `p : WCParams`, connectivity matrix `W`, coupling strength `ε`, positive delay `0 < τ`, and
continuous history `φ` on `[-τ, 0]`, there exists a unique global constant-delay solution on
`[-τ, ∞)`. -/
theorem existsUnique_isGlobalConstantDelaySol_networkWCRHS {N : ℕ} (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → (Fin N ⊕ Fin N → ℝ)} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) :
    ∃ x : ℝ → (Fin N ⊕ Fin N → ℝ),
      ODE.IsGlobalConstantDelaySol τ (fun _ ↦ networkWCRHS p W ε) φ x ∧
        ∀ y : ℝ → (Fin N ⊕ Fin N → ℝ),
          ODE.IsGlobalConstantDelaySol τ (fun _ ↦ networkWCRHS p W ε) φ y →
            Set.EqOn y x (Set.Ici (-τ)) :=
  ODE.existsUnique_isGlobalConstantDelaySol hτ hφ (isStepLipschitz_networkWCRHS p W ε)

/-- **Positive invariance of `[0, 1]^{2N}` for the `N`-region Wilson--Cowan network
(`eqn:network`)**: if `0 ≤ τ`, `x` is a global constant-delay solution of `networkWCRHS p W ε`
starting from `φ`, and `φ 0 k ∈ [0, 1]` for all `k : Fin N ⊕ Fin N`, then `x t k ∈ [0, 1]` for all
`t ≥ 0` and all `k`. -/
theorem networkWCRHS_invariant_unitBox {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {φ x : ℝ → (Fin N ⊕ Fin N → ℝ)}
    (hx : ODE.IsGlobalConstantDelaySol τ (fun _ ↦ networkWCRHS p W ε) φ x)
    (h0 : ∀ k : Fin N ⊕ Fin N, φ 0 k ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ k : Fin N ⊕ Fin N, x t k ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 : x 0 = φ 0 := hx.apply_zero hτ
  let S : (Fin N ⊕ Fin N) → ℝ → ℝ := fun k s ↦
    match k with
    | Sum.inl i =>
        wcSigmoid p.β (p.a * x (s - τ) (Sum.inl i) + p.b * x (s - τ) (Sum.inr i) +
          ε * ∑ j : Fin N, W i j * x (s - τ) (Sum.inl j) + p.P)
    | Sum.inr i =>
        wcSigmoid p.β (p.c * x (s - τ) (Sum.inl i) + p.d * x (s - τ) (Sum.inr i) + p.Q)
  have hS_bounds : ∀ k : Fin N ⊕ Fin N, ∀ s : ℝ, 0 < S k s ∧ S k s < 1 := fun k s ↦ by
    rcases k with i | i <;> exact ⟨wcSigmoid_pos _ _, wcSigmoid_lt_one _ _⟩
  have hw : ∀ k : Fin N ⊕ Fin N, ∀ s : ℝ,
      networkWCRHS p W ε (x s) (x (s - τ)) k = -x s k + S k s := fun k s ↦ by
    rcases k with i | i <;> simp [networkWCRHS_inl, networkWCRHS_inr, S]
  intro t ht k
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [hx0] using h0 k
  have hk0 : x 0 k ∈ Set.Icc (0 : ℝ) 1 := by simpa [hx0] using h0 k
  have hS_cont : ContinuousOn (S k) (Set.Icc 0 t) := by
    have hdel : ContinuousOn (fun s : ℝ ↦ x (s - τ)) (Set.Icc 0 t) :=
      hx.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ Set.mem_Ici.mpr (by linarith [hs.1])
    have hcoord : ∀ m : Fin N ⊕ Fin N, ContinuousOn (fun s : ℝ ↦ x (s - τ) m) (Set.Icc 0 t) :=
      fun m ↦ (continuous_apply m).comp_continuousOn hdel
    rcases k with i | i
    · refine (continuous_wcSigmoid p.β).continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
      exact ((((continuousOn_const.mul (hcoord (Sum.inl i))).add
        (continuousOn_const.mul (hcoord (Sum.inr i)))).add
        (continuousOn_const.mul (continuousOn_sum_fin Finset.univ _ _ fun j _ ↦
          continuousOn_const.mul (hcoord (Sum.inl j))))).add continuousOn_const)
    · refine (continuous_wcSigmoid p.β).continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
      exact ((continuousOn_const.mul (hcoord (Sum.inl i))).add
        (continuousOn_const.mul (hcoord (Sum.inr i)))).add continuousOn_const
  have hx_cont : ContinuousOn (fun s : ℝ ↦ x s k) (Set.Icc 0 t) :=
    (continuous_apply k).comp_continuousOn
      (hx.continuousOn.mono fun s hs ↦ Set.mem_Ici.mpr (by linarith [hτ, hs.1]))
  have hg_cont : ContinuousOn (fun s : ℝ ↦ Real.exp s * x s k) (Set.Icc 0 t) :=
    Real.continuous_exp.continuousOn.mul hx_cont
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun r : ℝ ↦ Real.exp r * x r k) (Real.exp s * S k s) s := by
    intro s hs
    have hpi :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt s (hx.hasDerivAt hs.1)
    change HasDerivAt (fun r : ℝ ↦ x r k) (networkWCRHS p W ε (x s) (x (s - τ)) k) s at hpi
    rw [hw k s] at hpi
    convert (Real.hasDerivAt_exp s).mul hpi using 1
    ring
  have hint_S : IntervalIntegrable (fun s ↦ Real.exp s * S k s) MeasureTheory.volume 0 t :=
    (Real.continuous_exp.continuousOn.mul hS_cont).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint_S
  have hlow : 0 ≤ Real.exp t * x t k := by
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp s * S k s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (Real.exp_pos s).le (hS_bounds k s).1.le
    have h0_nn : 0 ≤ Real.exp 0 * x 0 k := by
      rw [Real.exp_zero, one_mul]; exact hk0.1
    linarith
  have hhigh : Real.exp t * x t k ≤ Real.exp t := by
    have hint_exp : IntervalIntegrable Real.exp MeasureTheory.volume 0 t :=
      Real.continuous_exp.intervalIntegrable 0 t
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp s * S k s ≤ ∫ s in (0 : ℝ)..t, Real.exp s :=
      intervalIntegral.integral_mono_on ht hint_S hint_exp fun s _ ↦ by
        nlinarith [Real.exp_pos s, (hS_bounds k s).2]
    rw [integral_exp] at hint_le
    have h0_le : Real.exp 0 * x 0 k ≤ Real.exp 0 := by
      rw [Real.exp_zero, one_mul]; exact hk0.2
    linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  exact ⟨nonneg_of_mul_nonneg_right hlow hexp_pos, (mul_le_iff_le_one_right hexp_pos).mp hhigh⟩

/-! ### 3. Spatially Uniform Equilibria and Fréchet Linearisation -/

/-- Spatially uniform network state `(u*, …, u*, v*, …, v*) : Fin N ⊕ Fin N → ℝ` with excitatory
activity `uStar` and inhibitory activity `vStar` across all `N` regions. -/
@[expose] def uniformNetworkState {N : ℕ} (uStar vStar : ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun _ ↦ uStar) (fun _ ↦ vStar)

@[simp]
lemma uniformNetworkState_inl {N : ℕ} (uStar vStar : ℝ) (i : Fin N) :
    uniformNetworkState uStar vStar (Sum.inl i) = uStar := rfl

@[simp]
lemma uniformNetworkState_inr {N : ℕ} (uStar vStar : ℝ) (i : Fin N) :
    uniformNetworkState uStar vStar (Sum.inr i) = vStar := rfl

/-- When the connectivity matrix `W` has constant row sum `r` (`W *ᵥ 1 = r • 1`) and `N ≠ 0`,
the spatially uniform state `uniformNetworkState uStar vStar` is a steady state of
`networkWCRHS p W ε` if and only if `(uStar, vStar)` is a single-region equilibrium with shifted
excitatory self-coupling `a ↦ a + ε * r` (`Section 7.1`). -/
theorem networkWCRHS_uniform_eq_zero_iff {N : ℕ} [NeZero N] (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε r uStar vStar : ℝ)
    (hrow : W.mulVec (fun _ ↦ 1) = r • (fun _ ↦ 1)) :
    networkWCRHS p W ε (uniformNetworkState uStar vStar) (uniformNetworkState uStar vStar) = 0 ↔
      IsWCEquilibrium { p with a := p.a + ε * r } uStar vStar := by
  have hsum : ∀ i : Fin N, ∑ j : Fin N, W i j = r := fun i ↦ by
    have hi := congr_fun hrow i
    simpa [Matrix.mulVec, dotProduct] using hi
  rw [isWCEquilibrium_def, funext_iff]
  constructor
  · intro h
    have i0 : Fin N := 0
    have h0 := h (Sum.inl i0)
    have h1 := h (Sum.inr i0)
    simp only [networkWCRHS_inl, networkWCRHS_inr, uniformNetworkState_inl,
      uniformNetworkState_inr, Pi.zero_apply, ← Finset.sum_mul, hsum i0] at h0 h1
    have harg : (p.a + ε * r) * uStar + p.b * vStar + p.P =
        p.a * uStar + p.b * vStar + ε * (r * uStar) + p.P := by ring
    rw [harg]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hu, hv⟩ k
    rcases k with i | i
    · simp only [networkWCRHS_inl, uniformNetworkState_inl, uniformNetworkState_inr,
        Pi.zero_apply, ← Finset.sum_mul, hsum i]
      have harg : p.a * uStar + p.b * vStar + ε * (r * uStar) + p.P =
          (p.a + ε * r) * uStar + p.b * vStar + p.P := by ring
      rw [harg]
      linarith
    · simp only [networkWCRHS_inr, uniformNetworkState_inl, uniformNetworkState_inr,
        Pi.zero_apply]
      linarith

/-- Reindexed `IsEquilibrium` form of `networkWCRHS_uniform_eq_zero_iff` on `Fin (N + N) → ℝ`
along `finSumFinEquiv`. -/
theorem isEquilibrium_networkWCRHS_uniform_iff {N : ℕ} [NeZero N] (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε r uStar vStar : ℝ)
    (hrow : W.mulVec (fun _ ↦ 1) = r • (fun _ ↦ 1)) :
    IsEquilibrium
        (fun x xd : Fin (N + N) → ℝ ↦
          networkWCRHS p W ε (x ∘ finSumFinEquiv) (xd ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm)
        (uniformNetworkState uStar vStar ∘ finSumFinEquiv.symm) ↔
      IsWCEquilibrium { p with a := p.a + ε * r } uStar vStar := by
  rw [isEquilibrium_def, ← networkWCRHS_uniform_eq_zero_iff p W ε r uStar vStar hrow]
  have hcomp :
      (uniformNetworkState (N := N) uStar vStar ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
        uniformNetworkState (N := N) uStar vStar := by
    ext k
    simp
  rw [hcomp]
  constructor
  · intro h
    ext k
    simpa using congr_fun h (finSumFinEquiv k)
  · intro h
    rw [h]
    rfl

/-- Continuous linear map
`(δ₀, δ₁) ↦ -(1) *ᵥ δ₀ + (networkDelayJacReal p W ε uStar vStar) *ᵥ δ₁`
representing the Fréchet derivative of `Function.uncurry (networkWCRHS p W ε)` at a spatially
uniform equilibrium `(uniformNetworkState uStar vStar, uniformNetworkState uStar vStar)`. -/
@[expose] noncomputable def networkLinearizedCLM {N : ℕ} (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε uStar vStar : ℝ) :
    ((Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ)) →L[ℝ] (Fin N ⊕ Fin N → ℝ) :=
  (Matrix.toLin' (-(1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin N ⊕ Fin N → ℝ) (Fin N ⊕ Fin N → ℝ)) +
    (Matrix.toLin' (networkDelayJacReal p W ε uStar vStar)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (Fin N ⊕ Fin N → ℝ) (Fin N ⊕ Fin N → ℝ))

@[simp]
theorem networkLinearizedCLM_apply {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) (δ₀ δ₁ : Fin N ⊕ Fin N → ℝ) :
    networkLinearizedCLM p W ε uStar vStar (δ₀, δ₁) =
      (-(1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).mulVec δ₀ +
        (networkDelayJacReal p W ε uStar vStar).mulVec δ₁ := rfl

/-- At a spatially uniform equilibrium `uniformNetworkState uStar vStar` (with constant row sum `r`
for `W` and `IsWCEquilibrium { p with a := p.a + ε * r } uStar vStar`), the Fréchet derivative of
`Function.uncurry (networkWCRHS p W ε)` has instantaneous Jacobian `-I_{2N}` and delayed Jacobian
`networkDelayJacReal p W ε uStar vStar` (`Section 7.1`). -/
theorem hasFDerivAt_networkWCRHS_at_uniform {N : ℕ} (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε r uStar vStar : ℝ)
    (hrow : W.mulVec (fun _ ↦ 1) = r • (fun _ ↦ 1))
    (heq : IsWCEquilibrium { p with a := p.a + ε * r } uStar vStar) :
    HasFDerivAt (Function.uncurry (networkWCRHS p W ε))
      (networkLinearizedCLM p W ε uStar vStar)
      (uniformNetworkState uStar vStar, uniformNetworkState uStar vStar) := by
  have heq' := (isWCEquilibrium_def { p with a := p.a + ε * r } uStar vStar).mp heq
  have hsum : ∀ i : Fin N, ∑ j : Fin N, W i j = r := fun i ↦ by
    have hi := congr_fun hrow i
    simpa [Matrix.mulVec, dotProduct] using hi
  let xStar : Fin N ⊕ Fin N → ℝ := uniformNetworkState uStar vStar
  let fstCLM := ContinuousLinearMap.fst ℝ (Fin N ⊕ Fin N → ℝ) (Fin N ⊕ Fin N → ℝ)
  let sndCLM := ContinuousLinearMap.snd ℝ (Fin N ⊕ Fin N → ℝ) (Fin N ⊕ Fin N → ℝ)
  let ev : (Fin N ⊕ Fin N) → ((Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ) := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ) k
  let Lcomp : (Fin N ⊕ Fin N) → ((Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ)) →L[ℝ] ℝ :=
    fun k ↦
      match k with
      | Sum.inl i =>
          -(ev (Sum.inl i)).comp fstCLM + (p.β * uStar * (1 - uStar)) •
            (p.a • (ev (Sum.inl i)).comp sndCLM + p.b • (ev (Sum.inr i)).comp sndCLM +
              ε • ∑ j : Fin N, W i j • (ev (Sum.inl j)).comp sndCLM)
      | Sum.inr i =>
          -(ev (Sum.inr i)).comp fstCLM + (p.β * vStar * (1 - vStar)) •
            (p.c • (ev (Sum.inl i)).comp sndCLM + p.d • (ev (Sum.inr i)).comp sndCLM)
  have hcoord : ∀ k : Fin N ⊕ Fin N,
      HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
        Function.uncurry (networkWCRHS p W ε) q k) (Lcomp k) (xStar, xStar) := by
    intro k
    rcases k with i | i
    · have hfn : (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
          Function.uncurry (networkWCRHS p W ε) q (Sum.inl i)) =
          fun q ↦ -q.1 (Sum.inl i) +
            wcSigmoid p.β (p.a * q.2 (Sum.inl i) + p.b * q.2 (Sum.inr i) +
              ε * ∑ j : Fin N, W i j * q.2 (Sum.inl j) + p.P) := by
        ext q
        exact networkWCRHS_inl p W ε q.1 q.2 i
      rw [hfn]
      have ha : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.a * q.2 (Sum.inl i)) (p.a • (ev (Sum.inl i)).comp sndCLM) (xStar, xStar) :=
        ((ev (Sum.inl i)).comp sndCLM).hasFDerivAt.const_mul p.a
      have hb : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.b * q.2 (Sum.inr i)) (p.b • (ev (Sum.inr i)).comp sndCLM) (xStar, xStar) :=
        ((ev (Sum.inr i)).comp sndCLM).hasFDerivAt.const_mul p.b
      have hsum_deriv : HasFDerivAt
          (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            ∑ j : Fin N, W i j * q.2 (Sum.inl j))
          (∑ j : Fin N, W i j • (ev (Sum.inl j)).comp sndCLM) (xStar, xStar) :=
        HasFDerivAt.fun_sum fun j _ ↦ ((ev (Sum.inl j)).comp sndCLM).hasFDerivAt.const_mul (W i j)
      have hW_deriv : HasFDerivAt
          (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            ε * ∑ j : Fin N, W i j * q.2 (Sum.inl j))
          (ε • ∑ j : Fin N, W i j • (ev (Sum.inl j)).comp sndCLM) (xStar, xStar) :=
        hsum_deriv.const_mul ε
      have harg_deriv : HasFDerivAt
          (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.a * q.2 (Sum.inl i) + p.b * q.2 (Sum.inr i) +
              ε * ∑ j : Fin N, W i j * q.2 (Sum.inl j) + p.P)
          (p.a • (ev (Sum.inl i)).comp sndCLM + p.b • (ev (Sum.inr i)).comp sndCLM +
            ε • ∑ j : Fin N, W i j • (ev (Sum.inl j)).comp sndCLM) (xStar, xStar) := by
        simpa [add_assoc] using ((ha.add hb).add hW_deriv).add_const p.P
      have hsig : HasDerivAt (wcSigmoid p.β) (p.β * uStar * (1 - uStar))
          (p.a * xStar (Sum.inl i) + p.b * xStar (Sum.inr i) +
            ε * ∑ j : Fin N, W i j * xStar (Sum.inl j) + p.P) := by
        have hraw := hasDerivAt_wcSigmoid p.β
          (p.a * xStar (Sum.inl i) + p.b * xStar (Sum.inr i) +
            ε * ∑ j : Fin N, W i j * xStar (Sum.inl j) + p.P)
        have hval : wcSigmoid p.β
            (p.a * xStar (Sum.inl i) + p.b * xStar (Sum.inr i) +
              ε * ∑ j : Fin N, W i j * xStar (Sum.inl j) + p.P) = uStar := by
          simp only [xStar, uniformNetworkState_inl, uniformNetworkState_inr, ← Finset.sum_mul,
            hsum i]
          have harg_eq : p.a * uStar + p.b * vStar + ε * (r * uStar) + p.P =
              (p.a + ε * r) * uStar + p.b * vStar + p.P := by ring
          rw [harg_eq]
          exact heq'.1.symm
        rwa [hval] at hraw
      have hneg : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
          -q.1 (Sum.inl i)) (-((ev (Sum.inl i)).comp fstCLM)) (xStar, xStar) :=
        ((ev (Sum.inl i)).comp fstCLM).hasFDerivAt.neg
      exact hneg.add (hsig.comp_hasFDerivAt (xStar, xStar) harg_deriv)
    · have hfn : (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
          Function.uncurry (networkWCRHS p W ε) q (Sum.inr i)) =
          fun q ↦ -q.1 (Sum.inr i) +
            wcSigmoid p.β (p.c * q.2 (Sum.inl i) + p.d * q.2 (Sum.inr i) + p.Q) := by
        ext q
        exact networkWCRHS_inr p W ε q.1 q.2 i
      rw [hfn]
      have hc : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.c * q.2 (Sum.inl i)) (p.c • (ev (Sum.inl i)).comp sndCLM) (xStar, xStar) :=
        ((ev (Sum.inl i)).comp sndCLM).hasFDerivAt.const_mul p.c
      have hd : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.d * q.2 (Sum.inr i)) (p.d • (ev (Sum.inr i)).comp sndCLM) (xStar, xStar) :=
        ((ev (Sum.inr i)).comp sndCLM).hasFDerivAt.const_mul p.d
      have harg_deriv : HasFDerivAt
          (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
            p.c * q.2 (Sum.inl i) + p.d * q.2 (Sum.inr i) + p.Q)
          (p.c • (ev (Sum.inl i)).comp sndCLM + p.d • (ev (Sum.inr i)).comp sndCLM)
          (xStar, xStar) := by
        simpa [add_assoc] using (hc.add hd).add_const p.Q
      have hsig : HasDerivAt (wcSigmoid p.β) (p.β * vStar * (1 - vStar))
          (p.c * xStar (Sum.inl i) + p.d * xStar (Sum.inr i) + p.Q) := by
        have hraw := hasDerivAt_wcSigmoid p.β
          (p.c * xStar (Sum.inl i) + p.d * xStar (Sum.inr i) + p.Q)
        have hval : wcSigmoid p.β (p.c * xStar (Sum.inl i) + p.d * xStar (Sum.inr i) + p.Q) =
            vStar := by
          simp only [xStar, uniformNetworkState_inl, uniformNetworkState_inr]
          exact heq'.2.symm
        rwa [hval] at hraw
      have hneg : HasFDerivAt (fun q : (Fin N ⊕ Fin N → ℝ) × (Fin N ⊕ Fin N → ℝ) ↦
          -q.1 (Sum.inr i)) (-((ev (Sum.inr i)).comp fstCLM)) (xStar, xStar) :=
        ((ev (Sum.inr i)).comp fstCLM).hasFDerivAt.neg
      exact hneg.add (hsig.comp_hasFDerivAt (xStar, xStar) harg_deriv)
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hlin : networkLinearizedCLM p W ε uStar vStar = ContinuousLinearMap.pi Lcomp := by
    refine ContinuousLinearMap.ext fun ⟨δ₀, δ₁⟩ ↦ funext fun k ↦ ?_
    rcases k with i | i
    · simp only [networkLinearizedCLM_apply, ContinuousLinearMap.pi_apply, Pi.add_apply,
        Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Lcomp, add_apply, neg_apply,
        ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, ev, ContinuousLinearMap.proj_apply, fstCLM, sndCLM,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', networkDelayJacReal_def,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      simp_rw [mul_add, add_mul]
      rw [Finset.sum_add_distrib]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ i (fun j ↦
        p.β * uStar * (1 - uStar) * p.a * δ₁ (Sum.inl j))]
      have hW_factor : ∑ x : Fin N, (p.β * uStar * (1 - uStar)) * (ε * W i x) * δ₁ (Sum.inl x) =
          (p.β * uStar * (1 - uStar)) * (ε * ∑ x : Fin N, W i x * δ₁ (Sum.inl x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hW_factor]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [networkLinearizedCLM_apply, ContinuousLinearMap.pi_apply, Pi.add_apply,
        Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Lcomp, add_apply, neg_apply,
        ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ev,
        ContinuousLinearMap.proj_apply, fstCLM, sndCLM, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', networkDelayJacReal_def, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
  rw [hlin]
  exact hpi

/-! ### 4. Eigenvector Subspace Invariance and Characteristic Determinant Factorization -/

/-- The shifted `2 × 2` complex delayed Jacobian associated with a connectivity eigenvalue `γ ∈ ℂ`
(`Section 7.1`, line 399): obtained from `wcJacDelay` by replacing `p.a` with `p.a + ε * γ`. -/
@[expose] noncomputable def shiftedWCModesMatrix (p : WCParams) (ε uStar vStar : ℝ) (γ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let ku : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
  let kv : ℂ := ((p.β * vStar * (1 - vStar) : ℝ) : ℂ)
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => ku * ((p.a : ℂ) + (ε : ℂ) * γ)
    | 0, 1 => ku * (p.b : ℂ)
    | 1, 0 => kv * (p.c : ℂ)
    | 1, 1 => kv * (p.d : ℂ)

@[simp]
lemma shiftedWCModesMatrix_00 (p : WCParams) (ε uStar vStar : ℝ) (γ : ℂ) :
    shiftedWCModesMatrix p ε uStar vStar γ 0 0 =
      ((p.β * uStar * (1 - uStar) : ℝ) : ℂ) * ((p.a : ℂ) + (ε : ℂ) * γ) := rfl

@[simp]
lemma shiftedWCModesMatrix_01 (p : WCParams) (ε uStar vStar : ℝ) (γ : ℂ) :
    shiftedWCModesMatrix p ε uStar vStar γ 0 1 =
      ((p.β * uStar * (1 - uStar) : ℝ) : ℂ) * (p.b : ℂ) := rfl

@[simp]
lemma shiftedWCModesMatrix_10 (p : WCParams) (ε uStar vStar : ℝ) (γ : ℂ) :
    shiftedWCModesMatrix p ε uStar vStar γ 1 0 =
      ((p.β * vStar * (1 - vStar) : ℝ) : ℂ) * (p.c : ℂ) := rfl

@[simp]
lemma shiftedWCModesMatrix_11 (p : WCParams) (ε uStar vStar : ℝ) (γ : ℂ) :
    shiftedWCModesMatrix p ε uStar vStar γ 1 1 =
      ((p.β * vStar * (1 - vStar) : ℝ) : ℂ) * (p.d : ℂ) := rfl

/-- Invariance of the two-dimensional spatial pattern subspace `span {(y, 0), (0, y)}` under the
complex delayed network Jacobian (`Section 7.1`): when `W *ᵥ y = γ • y`, the action of
`networkDelayJac p W ε uStar vStar` on `Sum.elim (α • y) (β • y)` reduces to applying
`shiftedWCModesMatrix p ε uStar vStar γ` to `![α, β]`. -/
theorem networkDelayJac_mulVec_eigenvector {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) {y : Fin N → ℂ} {γ : ℂ}
    (hy : (W.map (algebraMap ℝ ℂ)).mulVec y = γ • y) (α β : ℂ) :
    (networkDelayJac p W ε uStar vStar).mulVec (Sum.elim (α • y) (β • y)) =
      Sum.elim ((shiftedWCModesMatrix p ε uStar vStar γ *ᵥ ![α, β]) 0 • y)
        ((shiftedWCModesMatrix p ε uStar vStar γ *ᵥ ![α, β]) 1 • y) := by
  have hy_i : ∀ i : Fin N, ∑ j : Fin N, (W i j : ℂ) * y j = γ * y i := fun i ↦ by
    have hi := congr_fun hy i
    simpa [Matrix.mulVec, dotProduct] using hi
  ext k
  rcases k with i | i
  · simp only [networkDelayJac_def, networkDelayJacReal_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Sum.elim_inl,
      Sum.elim_inr, Pi.smul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, shiftedWCModesMatrix_00, shiftedWCModesMatrix_01]
    have hmap : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    simp only [hmap, Complex.ofReal_add, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
    push_cast
    simp_rw [mul_add, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin N,
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) *
          ((p.a : ℂ) * if i = j then (1 : ℂ) else 0) * (α * y j) =
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) * (p.a : ℂ) * (α * y i) := by
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ j : Fin N,
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) *
          ((ε : ℂ) * (W i j : ℂ)) * (α * y j) =
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) * (ε : ℂ) * α * (γ * y i) := by
      rw [← hy_i i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h3 : ∑ j : Fin N,
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) * (p.b : ℂ) *
          (if i = j then (1 : ℂ) else 0) * (β * y j) =
        ((p.β : ℂ) * (uStar : ℂ) * (1 - (uStar : ℂ))) * (p.b : ℂ) * (β * y i) := by
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3]
    ring
  · simp only [networkDelayJac_def, networkDelayJacReal_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      shiftedWCModesMatrix_10, shiftedWCModesMatrix_11]
    have hmap : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
    simp only [hmap, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
    push_cast
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring

/-- Every root `λ` of the shifted `2 × 2` characteristic equation associated with a nonzero
eigenvector `y` of `W` (`W *ᵥ y = γ • y`) is a root of the full `2N × 2N` network characteristic
quasi-polynomial (`Section 7.1`). -/
theorem network_delayCharQuasipoly_eq_zero_of_eigenvector {N : ℕ} (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε uStar vStar τ : ℝ) (lam : ℂ)
    {y : Fin N → ℂ} {γ : ℂ} (hy_ne : y ≠ 0)
    (hy : (W.map (algebraMap ℝ ℂ)).mulVec y = γ • y)
    (hdet : (-lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) + -(1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.exp (-lam * (τ : ℂ)) • shiftedWCModesMatrix p ε uStar vStar γ).det = 0) :
    ODE.delayCharQuasipoly (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
      (networkDelayJacReal p W ε uStar vStar) τ lam = 0 := by
  obtain ⟨v2, hv2_ne, hv2_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv2_eta : ![v2 0, v2 1] = v2 := by
    ext j
    fin_cases j <;> rfl
  set v : Fin N ⊕ Fin N → ℂ := Sum.elim (v2 0 • y) (v2 1 • y)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hy_ne
    have h01 : v2 0 ≠ 0 ∨ v2 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv2_ne
      ext i
      fin_cases i <;> simp [hboth]
    ext i
    rcases h01 with h0 | h1
    · have hi := congr_fun hv0 (Sum.inl i)
      simp only [v, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left h0
    · have hi := congr_fun hv0 (Sum.inr i)
      simp only [v, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left h1
  rw [ODE.delayCharQuasipoly_def]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv_ne, ?_⟩
  rw [ODE.delayCharMatrix_def]
  have hneg1 : (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ).map (algebraMap ℝ ℂ) =
      -(1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [hneg1, ← networkDelayJac_def, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, networkDelayJac_mulVec_eigenvector p W ε uStar vStar hy (v2 0) (v2 1),
    hv2_eta]
  have hv2_0 : (-lam - 1) * v2 0 +
      Complex.exp (-lam * (τ : ℂ)) * (shiftedWCModesMatrix p ε uStar vStar γ *ᵥ v2) 0 = 0 := by
    have h0 := congr_fun hv2_ker 0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    linear_combination h0
  have hv2_1 : (-lam - 1) * v2 1 +
      Complex.exp (-lam * (τ : ℂ)) * (shiftedWCModesMatrix p ε uStar vStar γ *ᵥ v2) 1 = 0 := by
    have h1 := congr_fun hv2_ker 1
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    linear_combination h1
  ext k
  rcases k with i | i
  · simp only [v, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inl, Pi.zero_apply]
    linear_combination (y i) * hv2_0
  · simp only [v, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inr, Pi.zero_apply]
    linear_combination (y i) * hv2_1

private noncomputable def lexPairEquiv (N : ℕ) : (Fin N ⊕ Fin N) ≃ (Fin N ×ₗ Fin 2) where
  toFun := Sum.elim (fun i ↦ toLex (i, 0)) (fun i ↦ toLex (i, 1))
  invFun p := if (ofLex p).2 = 0 then Sum.inl (ofLex p).1 else Sum.inr (ofLex p).1
  left_inv k := by
    rcases k with i | i <;> simp
  right_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases j <;> rfl

private lemma blockMatrix_char_conj_eq {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar τ : ℝ) (lam : ℂ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    let T := star U * W.map (algebraMap ℝ ℂ) * U
    let U2 := Matrix.fromBlocks U 0 0 U
    let M := ODE.delayCharMatrix (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
      (networkDelayJacReal p W ε uStar vStar) τ lam
    let ku : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
    let kv : ℂ := ((p.β * vStar * (1 - vStar) : ℝ) : ℂ)
    let eexp : ℂ := Complex.exp (-lam * (τ : ℂ))
    star U2 * M * U2 =
      Matrix.fromBlocks
        ((-lam - 1) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (eexp * ku) • ((p.a : ℂ) • 1 + (ε : ℂ) • T))
        ((eexp * ku * (p.b : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((eexp * kv * (p.c : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((-lam - 1) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (eexp * kv * (p.d : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  intro T U2 M ku kv eexp
  have hU_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU_star : star U2 = Matrix.fromBlocks (star U) 0 0 (star U) := by
    simp [U2, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
  have hM_blocks : M =
      Matrix.fromBlocks
        ((-lam - 1) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (eexp * ku) • ((p.a : ℂ) • 1 + (ε : ℂ) • W.map (algebraMap ℝ ℂ)))
        ((eexp * ku * (p.b : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((eexp * kv * (p.c : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))
        ((-lam - 1) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (eexp * kv * (p.d : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [M, ODE.delayCharMatrix_def, networkDelayJacReal_def, Matrix.sub_apply,
        Matrix.add_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ku, kv, eexp]
    · by_cases hij : i = j <;> simp [hij] <;> ring
    · simp only [reduceCtorEq, ↓reduceIte]; by_cases hij : i = j <;> simp [hij]; ring
    · simp only [reduceCtorEq, ↓reduceIte]; by_cases hij : i = j <;> simp [hij]; ring
    · by_cases hij : i = j <;> simp [hij]; ring
  rw [hM_blocks, hU_star, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp only [Matrix.mul_zero, add_zero, zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, T]
  · simp only [Matrix.mul_zero, zero_mul, zero_add, add_zero, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU_mul]
  · simp only [Matrix.mul_zero, zero_mul, zero_add, add_zero, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU_mul]
  · simp only [Matrix.mul_zero, zero_mul, zero_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]

/-- **Complete `2N × 2N` characteristic determinant factorization (`Section 7.1`, line 399)**:
for any `N : ℕ` and any connectivity matrix `W : Matrix (Fin N) (Fin N) ℝ`, there exists a unitary
matrix `U ∈ unitaryGroup (Fin N) ℂ` such that `T := star U * W.map (algebraMap ℝ ℂ) * U` is
upper-triangular and for all `τ : ℝ` and `lam : ℂ`, the `2N × 2N` network characteristic
quasi-polynomial factors as the product of the `N` shifted `2 × 2` mode determinants at the
eigenvalues `γ = T i i`. -/
theorem exists_unitary_network_delayCharQuasipoly_eq_prod {N : ℕ} (p : WCParams)
    (W : Matrix (Fin N) (Fin N) ℝ) (ε uStar vStar : ℝ) :
    ∃ U ∈ unitaryGroup (Fin N) ℂ,
      let T := star U * W.map (algebraMap ℝ ℂ) * U
      T.IsUpperTriangular ∧ ∀ (τ : ℝ) (lam : ℂ),
        ODE.delayCharQuasipoly (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
          (networkDelayJacReal p W ε uStar vStar) τ lam =
          ∏ i : Fin N, (-lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            -(1 : Matrix (Fin 2) (Fin 2) ℂ) +
            Complex.exp (-lam * (τ : ℂ)) • shiftedWCModesMatrix p ε uStar vStar (T i i)).det := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (W.map (algebraMap ℝ ℂ))
  refine ⟨U, hU, hT, fun τ lam ↦ ?_⟩
  let T := star U * W.map (algebraMap ℝ ℂ) * U
  let U2 := Matrix.fromBlocks U 0 0 U
  have hU2 : U2 ∈ unitaryGroup (Fin N ⊕ Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar : star U2 = Matrix.fromBlocks (star U) 0 0 (star U) := by
      simp [U2, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
    rw [hstar, Matrix.fromBlocks_multiply]
    simp [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.fromBlocks_one]
  let M := ODE.delayCharMatrix (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (networkDelayJacReal p W ε uStar vStar) τ lam
  have hdet_conj : M.det = (star U2 * M * U2).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Unitary.star_mul_self_of_mem hU2, Matrix.det_one, one_mul]
  rw [ODE.delayCharQuasipoly_def, hdet_conj]
  let C := Matrix.reindex (lexPairEquiv N) (lexPairEquiv N) (star U2 * M * U2)
  have hC_det : (star U2 * M * U2).det = C.det :=
    (Matrix.det_reindex_self (lexPairEquiv N) (star U2 * M * U2)).symm
  rw [hC_det]
  have hconj := blockMatrix_char_conj_eq p W ε uStar vStar τ lam hU
  let ku : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
  let kv : ℂ := ((p.β * vStar * (1 - vStar) : ℝ) : ℂ)
  let eexp : ℂ := Complex.exp (-lam * (τ : ℂ))
  have hC_tri : C.BlockTriangular (fun q : Fin N ×ₗ Fin 2 ↦ (ofLex q).1) := by
    intro p1 p2 hp
    change (ofLex p2).1 < (ofLex p1).1 at hp
    dsimp only [C]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hconj]
    rcases h1 : ofLex p1 with ⟨i1, j1⟩
    rcases h2 : ofLex p2 with ⟨i2, j2⟩
    have hp1 : p1 = toLex (i1, j1) := by rw [← h1]; exact (toLex_ofLex p1).symm
    have hp2 : p2 = toLex (i2, j2) := by rw [← h2]; exact (toLex_ofLex p2).symm
    have hi_lt : i2 < i1 := by simpa [h1, h2] using hp
    have hine : i1 ≠ i2 := ne_of_gt hi_lt
    rw [hp1, hp2]
    fin_cases j1 <;> fin_cases j2 <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hs1 : (lexPairEquiv N).symm (toLex (i1, (0 : Fin 2))) = Sum.inl i1 := by
        simp [lexPairEquiv]
      have hs2 : (lexPairEquiv N).symm (toLex (i2, (0 : Fin 2))) = Sum.inl i2 := by
        simp [lexPairEquiv]
      have hT0 : (star U * W.map (algebraMap ℝ ℂ) * U) i1 i2 = 0 := hT hi_lt
      rw [hs1, hs2, Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hine,
        mul_zero, add_zero, hT0]
    · have hs1 : (lexPairEquiv N).symm (toLex (i1, (0 : Fin 2))) = Sum.inl i1 := by
        simp [lexPairEquiv]
      have hs2 : (lexPairEquiv N).symm (toLex (i2, (1 : Fin 2))) = Sum.inr i2 := by
        simp [lexPairEquiv]
      rw [hs1, hs2, Matrix.fromBlocks_apply₁₂]
      simp [Matrix.one_apply_ne hine]
    · have hs1 : (lexPairEquiv N).symm (toLex (i1, (1 : Fin 2))) = Sum.inr i1 := by
        simp [lexPairEquiv]
      have hs2 : (lexPairEquiv N).symm (toLex (i2, (0 : Fin 2))) = Sum.inl i2 := by
        simp [lexPairEquiv]
      rw [hs1, hs2, Matrix.fromBlocks_apply₂₁]
      simp [Matrix.one_apply_ne hine]
    · have hs1 : (lexPairEquiv N).symm (toLex (i1, (1 : Fin 2))) = Sum.inr i1 := by
        simp [lexPairEquiv]
      have hs2 : (lexPairEquiv N).symm (toLex (i2, (1 : Fin 2))) = Sum.inr i2 := by
        simp [lexPairEquiv]
      rw [hs1, hs2, Matrix.fromBlocks_apply₂₂]
      simp [Matrix.one_apply_ne hine]
  rw [Matrix.BlockTriangular.det_fintype hC_tri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e_i : { q : Fin N ×ₗ Fin 2 // (ofLex q).1 = i } ≃ Fin 2 :=
    { toFun := fun q ↦ (ofLex q.1).2
      invFun := fun j ↦ ⟨toLex (i, j), rfl⟩
      left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (by
        have hq' : toLex ((ofLex q).1, (ofLex q).2) = q := toLex_ofLex q
        rw [hq] at hq'
        exact hq')
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e_i (C.toSquareBlock (fun q : Fin N ×ₗ Fin 2 ↦ (ofLex q).1) i)]
  congr 1
  ext a b
  dsimp only [e_i, C]
  change (star U2 * M * U2) ((lexPairEquiv N).symm (toLex (i, a)))
    ((lexPairEquiv N).symm (toLex (i, b))) = _
  rw [hconj]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hs : (lexPairEquiv N).symm (toLex (i, (0 : Fin 2))) = Sum.inl i := by
      simp [lexPairEquiv]
    rw [hs, Matrix.fromBlocks_apply₁₁]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
      Matrix.one_apply_eq, shiftedWCModesMatrix_00]
    ring
  · have hs1 : (lexPairEquiv N).symm (toLex (i, (0 : Fin 2))) = Sum.inl i := by
      simp [lexPairEquiv]
    have hs2 : (lexPairEquiv N).symm (toLex (i, (1 : Fin 2))) = Sum.inr i := by
      simp [lexPairEquiv]
    rw [hs1, hs2, Matrix.fromBlocks_apply₁₂]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.neg_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      shiftedWCModesMatrix_01]
    ring
  · have hs1 : (lexPairEquiv N).symm (toLex (i, (1 : Fin 2))) = Sum.inr i := by
      simp [lexPairEquiv]
    have hs2 : (lexPairEquiv N).symm (toLex (i, (0 : Fin 2))) = Sum.inl i := by
      simp [lexPairEquiv]
    rw [hs1, hs2, Matrix.fromBlocks_apply₂₁]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.neg_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      shiftedWCModesMatrix_10]
    ring
  · have hs : (lexPairEquiv N).symm (toLex (i, (1 : Fin 2))) = Sum.inr i := by
      simp [lexPairEquiv]
    rw [hs, Matrix.fromBlocks_apply₂₂]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
      Matrix.one_apply_eq, shiftedWCModesMatrix_11]
    ring

/-- General scalar factorization of the shifted `2 × 2` mode determinant (`Remark 3.1`,
`Section 7.1`): whenever `η₁, η₂ : ℂ` have sum equal to the trace and product equal to the
determinant of `shiftedWCModesMatrix p ε uStar vStar γ`, the mode determinant splits as
`scalarCharPoly η₁ τ lam * scalarCharPoly η₂ τ lam`. -/
theorem shiftedWCModesMatrix_det_eq_mul (p : WCParams) (ε uStar vStar : ℝ) (γ η₁ η₂ : ℂ)
    (htr : η₁ + η₂ =
      ((p.β * uStar * (1 - uStar) : ℝ) : ℂ) * ((p.a : ℂ) + (ε : ℂ) * γ) +
        ((p.β * vStar * (1 - vStar) : ℝ) : ℂ) * (p.d : ℂ))
    (hdet : η₁ * η₂ =
      ((p.β * uStar * (1 - uStar) : ℝ) : ℂ) * ((p.β * vStar * (1 - vStar) : ℝ) : ℂ) *
        (((p.a : ℂ) + (ε : ℂ) * γ) * (p.d : ℂ) - (p.b : ℂ) * (p.c : ℂ)))
    (τ : ℝ) (lam : ℂ) :
    (-lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) + -(1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.exp (-lam * (τ : ℂ)) • shiftedWCModesMatrix p ε uStar vStar γ).det =
      scalarCharPoly η₁ τ lam * scalarCharPoly η₂ τ lam := by
  let ku : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
  let kv : ℂ := ((p.β * vStar * (1 - vStar) : ℝ) : ℂ)
  let eexp : ℂ := Complex.exp (-lam * (τ : ℂ))
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
    shiftedWCModesMatrix_00, shiftedWCModesMatrix_01, shiftedWCModesMatrix_10,
    shiftedWCModesMatrix_11, scalarCharPoly_def]
  change (-lam * 1 + -1 + eexp * (ku * ((p.a : ℂ) + (ε : ℂ) * γ))) *
        (-lam * 1 + -1 + eexp * (kv * (p.d : ℂ))) -
      (-lam * 0 + -0 + eexp * (ku * (p.b : ℂ))) *
        (-lam * 0 + -0 + eexp * (kv * (p.c : ℂ))) =
    (lam + 1 - η₁ * eexp) * (lam + 1 - η₂ * eexp)
  have htr' : η₁ + η₂ = ku * ((p.a : ℂ) + (ε : ℂ) * γ) + kv * (p.d : ℂ) := htr
  have hdet' :
      η₁ * η₂ = ku * kv * (((p.a : ℂ) + (ε : ℂ) * γ) * (p.d : ℂ) - (p.b : ℂ) * (p.c : ℂ)) :=
    hdet
  calc (-lam * 1 + -1 + eexp * (ku * ((p.a : ℂ) + (ε : ℂ) * γ))) *
          (-lam * 1 + -1 + eexp * (kv * (p.d : ℂ))) -
        (-lam * 0 + -0 + eexp * (ku * (p.b : ℂ))) *
          (-lam * 0 + -0 + eexp * (kv * (p.c : ℂ)))
      = (lam + 1) ^ 2 -
          (lam + 1) * eexp * (ku * ((p.a : ℂ) + (ε : ℂ) * γ) + kv * (p.d : ℂ)) +
          eexp ^ 2 *
            (ku * kv * (((p.a : ℂ) + (ε : ℂ) * γ) * (p.d : ℂ) - (p.b : ℂ) * (p.c : ℂ))) := by
          ring
    _ = (lam + 1) ^ 2 - (lam + 1) * eexp * (η₁ + η₂) + eexp ^ 2 * (η₁ * η₂) := by
          rw [← htr', ← hdet']
    _ = (lam + 1 - η₁ * eexp) * (lam + 1 - η₂ * eexp) := by ring

/-- **Symmetric uniform network characteristic determinant splitting (`Section 7.1`)**: when `p`
is symmetric (`a = d`, `b = c`, `P = Q`) and the uniform equilibrium satisfies `u* = v*`, there
exist a unitary triangularizing matrix `U` (`T = star U * W_ℂ * U`) and complex mode eigenvalues
`η₁ i, η₂ i : ℂ` (roots of `[[k (a + ε T_{ii}), k b], [k b, k a]]` with `k = β u* (1 - u*)`)
such that the `2N × 2N` characteristic quasi-polynomial factors completely into `2N` scalar
quasi-polynomials `scalarCharPoly (η₁ i) τ lam * scalarCharPoly (η₂ i) τ lam`. -/
theorem exists_unitary_network_delayCharQuasipoly_symmetric_eq_prod {N : ℕ} (p : WCParams)
    (hp : p.IsSymmetric) (W : Matrix (Fin N) (Fin N) ℝ) (ε uStar : ℝ) :
    ∃ (U : Matrix (Fin N) (Fin N) ℂ) (η₁ η₂ : Fin N → ℂ),
      U ∈ unitaryGroup (Fin N) ℂ ∧
      let T := star U * W.map (algebraMap ℝ ℂ) * U
      let k : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
      T.IsUpperTriangular ∧
      (∀ i : Fin N,
        η₁ i + η₂ i = k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i) ∧
        η₁ i * η₂ i = k ^ 2 * (((p.a : ℂ) + (ε : ℂ) * T i i) * (p.a : ℂ) - (p.b : ℂ) ^ 2)) ∧
      ∀ (τ : ℝ) (lam : ℂ),
        ODE.delayCharQuasipoly (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
          (networkDelayJacReal p W ε uStar uStar) τ lam =
          ∏ i : Fin N, scalarCharPoly (η₁ i) τ lam * scalarCharPoly (η₂ i) τ lam := by
  obtain ⟨U, hU, hT, hfac⟩ :=
    exists_unitary_network_delayCharQuasipoly_eq_prod p W ε uStar uStar
  let T := star U * W.map (algebraMap ℝ ℂ) * U
  let k : ℂ := ((p.β * uStar * (1 - uStar) : ℝ) : ℂ)
  have hsqrt : ∀ i : Fin N, ∃ Δ : ℂ, Δ ^ 2 = ((ε : ℂ) * T i i) ^ 2 + 4 * (p.b : ℂ) ^ 2 :=
    fun i ↦ IsAlgClosed.exists_pow_nat_eq (((ε : ℂ) * T i i) ^ 2 + 4 * (p.b : ℂ) ^ 2) zero_lt_two
  choose Δ hΔ using hsqrt
  let η₁ : Fin N → ℂ := fun i ↦ k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i + Δ i) / 2
  let η₂ : Fin N → ℂ := fun i ↦ k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i - Δ i) / 2
  have hη_spec : ∀ i : Fin N,
      η₁ i + η₂ i = k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i) ∧
      η₁ i * η₂ i = k ^ 2 * (((p.a : ℂ) + (ε : ℂ) * T i i) * (p.a : ℂ) - (p.b : ℂ) ^ 2) := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp only [η₁, η₂]
      ring
    · dsimp only [η₁, η₂]
      calc (k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i + Δ i) / 2) *
              (k * (2 * (p.a : ℂ) + (ε : ℂ) * T i i - Δ i) / 2)
          = k ^ 2 * ((2 * (p.a : ℂ) + (ε : ℂ) * T i i) ^ 2 - (Δ i) ^ 2) / 4 := by ring
        _ = k ^ 2 * ((2 * (p.a : ℂ) + (ε : ℂ) * T i i) ^ 2 -
              (((ε : ℂ) * T i i) ^ 2 + 4 * (p.b : ℂ) ^ 2)) / 4 := by rw [hΔ i]
        _ = k ^ 2 * (((p.a : ℂ) + (ε : ℂ) * T i i) * (p.a : ℂ) - (p.b : ℂ) ^ 2) := by ring
  refine ⟨U, η₁, η₂, hU, hT, hη_spec, fun τ lam ↦ ?_⟩
  rw [hfac τ lam]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  obtain ⟨htr_i, hdet_i⟩ := hη_spec i
  refine shiftedWCModesMatrix_det_eq_mul p ε uStar uStar (T i i) (η₁ i) (η₂ i) ?_ ?_ τ lam
  · change η₁ i + η₂ i = k * ((p.a : ℂ) + (ε : ℂ) * T i i) + k * (p.d : ℂ)
    rw [htr_i, ← had]
    ring
  · change η₁ i * η₂ i = k * k * (((p.a : ℂ) + (ε : ℂ) * T i i) * (p.d : ℂ) - (p.b : ℂ) * (p.c : ℂ))
    rw [hdet_i, ← had, ← hbc]
    ring

/-- At the spatially uniform network mode `γ = 0` (or when `ε = 0`), the symmetric `2 × 2`
mode determinant splits directly into the single-region in-phase and anti-phase scalar factors
`scalarCharPoly (inPhaseEig p uStar : ℂ) τ lam * scalarCharPoly (antiPhaseEig p uStar : ℂ) τ lam`.
-/
theorem shiftedWCModesMatrix_det_symmetric_zero_mode (p : WCParams) (hp : p.IsSymmetric)
    (ε uStar τ : ℝ) {γ : ℂ} (hmode : (ε : ℂ) * γ = 0) (lam : ℂ) :
    (-lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) + -(1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.exp (-lam * (τ : ℂ)) • shiftedWCModesMatrix p ε uStar uStar γ).det =
      scalarCharPoly (inPhaseEig p uStar : ℂ) τ lam *
        scalarCharPoly (antiPhaseEig p uStar : ℂ) τ lam := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  refine shiftedWCModesMatrix_det_eq_mul p ε uStar uStar γ
    (inPhaseEig p uStar : ℂ) (antiPhaseEig p uStar : ℂ) ?_ ?_ τ lam
  · simp only [inPhaseEig_def, antiPhaseEig_def, hmode, add_zero, ← had]
    push_cast
    ring
  · simp only [inPhaseEig_def, antiPhaseEig_def, hmode, add_zero, ← had, ← hbc]
    push_cast
    ring

end Papers.arxiv_2610_36920
