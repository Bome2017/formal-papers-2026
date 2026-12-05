/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Jia-Yin Peng, Bing-Zhao Li,
   "Graph Fractional Fourier Transform: A Unified and Efficient Sampling Theory",
   arXiv:2605.26180 (v1), https://arxiv.org/abs/2605.26180v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26180.CutoffAndErrorCriteria
public import Papers.arxiv_2605_26180.LocalizedBasisCriteria
public import Papers.arxiv_2605_26180.FastSampling

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unified Greedy Sampling Algorithm and Table 2 Complexity Bounds

Concrete Algorithm 1 instantiations, order-equivalence bridges, and Table 2 arithmetic operation
bounds unifying all seven graph fractional sampling strategies (`MaxCut`, `MaxSigMin`, `MinTrac`,
`MinPinv`, `MaxSig`, `MaxVol`, and `MaxCov`) from Section 5.2 of *Graph Fractional Fourier
Transform: A Unified and Efficient Sampling Theory* (`arXiv:2605.26180v1`) under standard Lean
axioms.

## Main declarations

* Algorithm 1 trajectories: `maxCutEigGreedySample`, `maxCutFreqGreedySample`,
  `maxCutEnergyGreedySample`, `maxCutLocalizedGreedySample`, `maxSigMinGreedySample`,
  `maxSigMinLocalizedGreedySample`, `minTracGreedySample`, `minTracLocalizedGreedySample`,
  `minPinvGreedySample`, `maxSigGreedySample`, `maxSigLocalizedGreedySample`,
  `maxSigDiagGreedySample`, `maxVolGreedySample`, `maxVolLocalizedGreedySample`,
  `maxVolDOptGreedySample`, `maxCovGreedySample_eq_greedySample`.
* Trajectory and step equivalences: `maxCutFreqGreedySample_eq_maxCutEigGreedySample`,
  `maxCutFreqGreedyStep_eq_localized`, `maxCutEnergyGreedySample_succ_max`,
  `maxSigMinGreedyStep_eq_localized`, `maxSigMinGreedySample_eq_localized`,
  `minTracGreedyStep_eq_localized`, `minPinvGreedyStep_eq_localized`,
  `minTracGreedyStep_eq_minPinvGreedyStep`, `maxSigGreedySample_eq_localized`,
  `maxSigLocalizedGreedySample_eq_diag`, `maxVolGreedySample_eq_localized`,
  `maxVolGreedyStep_eq_dOpt`.
* Table 2 complexity bounds: `table2_operator_mul_ops_eq`, `table2_maxCut_ops_le`,
  `table2_maxSigMin_minPinv_maxSig_ops_le`, `table2_minTrac_ops_le`, `table2_maxVol_ops_le`,
  `table2_maxCov_ops_le`.

## Source correspondence

* `elsarticle-template.tex`: Section 4 (`\label{OptimalSampling}`, line 606, `\eqref{y0}`,
  `\eqref{y1}`, `\eqref{y2}`, `\eqref{y3}`, `\eqref{y4}`, `\eqref{y5}`), Section 5.2
  (`\label{Computation}`, Table 2, lines 1014–1037; `\label{alg01}`, Algorithm 1, lines
  1041–1074).

## Formalization Notes

* Algorithm 1 initializes `S = \emptyset`; at early steps `m + 1 < |F|`, `MinTrac` inverses and
  `MaxSigMin` / `MinPinv` smallest singular values degenerate, while for `m + 1 > |F|` `MinTrac` /
  `MaxVol` submatrices are singular (`not_isUnit_submatrixSlice_spectralLimiting_of_card_lt` and
  `det_submatrixSlice_spectralLimiting_eq_zero_of_card_lt`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2605_26180

/-! ### 1. Algorithm 1 Instantiations Across Strategies 1–7 -/

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strategy 1 (`MaxCut`, eigenvalue form): greedy selector maximizing `cutoffMinEig` over
lookahead sets `insert y S`. -/
def maxCutEigGreedySample (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k m : ℕ) : Finset V :=
  greedySample (fun S y ↦ cutoffMinEig Fα δ α k (insert y S)) m

/-- Strategy 1 (`MaxCut`, cutoff-frequency form): greedy selector maximizing `cutoffFreq` over
lookahead sets `insert y S`. -/
def maxCutFreqGreedySample (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k m : ℕ) : Finset V :=
  greedySample (fun S y ↦ cutoffFreq Fα δ α k (insert y S)) m

/-- Strategy 1 (`MaxCut`, ambiguity-energy rule, line 606): greedy selector maximizing
`|φ*_k(y)|^2` (`maxCutEnergyScore`). -/
def maxCutEnergyGreedySample (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k m : ℕ) :
    Finset V :=
  greedySample (maxCutEnergyScore Fα δ α k) m

/-- Strategy 1 (`MaxCut`, localized E-optimal form): greedy selector minimizing
`‖(cutoffSubmatrix Fα δ α k (insert y S))⁻¹‖`. -/
def maxCutLocalizedGreedySample (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k m : ℕ) :
    Finset V :=
  greedySample (fun S y ↦ -‖(cutoffSubmatrix Fα δ α k (insert y S))⁻¹‖) m

/-- Strategy 2 (`MaxSigMin`, Eq. `\eqref{y1}` repaired to `argmax`): greedy selector maximizing
`(submatrixSlice Fαᴴ (insert y S) F).minSingularValue`. -/
def maxSigMinGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample
    (fun S y ↦ (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y S) F).minSingularValue) m

/-- Strategy 2 (`MaxSigMin`, localized E-optimal form): greedy selector minimizing
`‖(spectralLimiting Fα F * inclMatrix (insert y S)).pinv‖`. -/
def maxSigMinLocalizedGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦ -‖(spectralLimiting Fα F * inclMatrix (insert y S)).pinv‖) m

/-- Strategy 3 (`MinTrac`, Eq. `\eqref{y2}`): greedy selector minimizing
`RCLike.re (((F^{-α}_{(insert y S) F})ᴴ * F^{-α}_{(insert y S) F})⁻¹).trace`. -/
def minTracGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    -RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y S) F)ᴴ *
      submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y S) F)⁻¹).trace) m

/-- Strategy 3/4 (`MinTrac` / `MinPinv`, localized A-optimal form): greedy selector minimizing
`RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).pinv).trace`. -/
def minTracLocalizedGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    -RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).pinv).trace) m

/-- Strategy 4 (`MinPinv`, Eq. `\eqref{y3}` repaired to squared singular values): greedy selector
minimizing `∑ i : Fin F.card, (σ_i(Σ_F F^α D_{insert y S}))⁻¹ ^ 2`. -/
def minPinvGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    -∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
      vertexLimiting (insert y S)).toEuclideanLin.singularValues i)⁻¹ ^ 2) m

/-- Strategy 5 (`MaxSig`, Eq. `\eqref{y4}` repaired to squared singular values): greedy selector
maximizing `∑ i : Fin F.card, (σ_i(Σ_F F^α D_{insert y S})) ^ 2`. -/
def maxSigGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    ∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
      vertexLimiting (insert y S)).toEuclideanLin.singularValues i) ^ 2) m

/-- Strategy 5 (`MaxSig`, localized T-optimal trace form): greedy selector maximizing
`RCLike.re (submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).trace`. -/
def maxSigLocalizedGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    RCLike.re (submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).trace) m

/-- Strategy 5 (`MaxSig`, diagonal T-optimal form): greedy selector maximizing
`RCLike.re (spectralLimiting Fα F y y)`. -/
def maxSigDiagGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun _ y ↦ RCLike.re (spectralLimiting Fα F y y)) m

/-- Strategy 6 (`MaxVol`, Eq. `\eqref{y5}`): greedy selector maximizing
`RCLike.re ((F^{-α}_{(insert y S) F} * F^α_{F (insert y S)}).det)`. -/
def maxVolGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    RCLike.re (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y S) F *
      submatrixSlice (Fα : Matrix V V ℂ) F (insert y S)).det) m

/-- Strategy 6 (`MaxVol`, localized form): greedy selector maximizing
`RCLike.re (submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).det`. -/
def maxVolLocalizedGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    RCLike.re (submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S)).det) m

/-- Strategy 6 (`MaxVol`, D-optimal inverse-determinant form): greedy selector minimizing
`RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S))⁻¹).det`. -/
def maxVolDOptGreedySample (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) : Finset V :=
  greedySample (fun S y ↦
    -RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y S) (insert y S))⁻¹).det) m

/-- Strategy 7 (`MaxCov`, Eq. `\eqref{yopt}`): `maxCovGreedySample` directly instantiates
`greedySample`. -/
theorem maxCovGreedySample_eq_greedySample (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (m : ℕ) :
    maxCovGreedySample Fα w ε m = greedySample (maxCovGain (fracLocalizationMatrix Fα w) ε) m :=
  maxCovGreedySample_def Fα w ε m

/-- Strategy 1 (`MaxCut`): for `k ≠ 0`, `cutoffFreq` and `cutoffMinEig` produce identical
greedy trajectories from `∅`. -/
theorem maxCutFreqGreedySample_eq_maxCutEigGreedySample (Fα : unitaryGroup V ℂ) (δ : V → ℝ)
    (α : ℝ) {k : ℕ} (hk : k ≠ 0) (m : ℕ) :
    maxCutFreqGreedySample Fα δ α k m = maxCutEigGreedySample Fα δ α k m := by
  rw [maxCutFreqGreedySample, maxCutEigGreedySample]
  refine greedySample_congr_order fun _ _ _ _ _ _ ↦ ?_
  rw [cutoffFreq_of_ne_zero Fα δ α hk, cutoffFreq_of_ne_zero Fα δ α hk]
  exact Real.rpow_le_rpow_iff (cutoffMinEig_nonneg _ _ _ _ _)
    (cutoffMinEig_nonneg _ _ _ _ _) (inv_pos.mpr (by positivity))

/-- Strategy 1 (`MaxCut`): single greedy step equivalence between `cutoffFreq` and the localized
E-optimal inverse norm criterion when lookahead submatrices are `PosDef`. -/
theorem maxCutFreqGreedyStep_eq_localized (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) {k : ℕ}
    (hk : k ≠ 0) {S : Finset V}
    (hpos : ∀ y ∈ Finset.univ \ S, (cutoffSubmatrix Fα δ α k (insert y S)).PosDef)
    (hne : ∀ y ∈ Finset.univ \ S, (Finset.univ \ insert y S).Nonempty) :
    greedySampleStep (fun A y ↦ cutoffFreq Fα δ α k (insert y A)) S =
      greedySampleStep (fun A y ↦ -‖(cutoffSubmatrix Fα δ α k (insert y A))⁻¹‖) S := by
  refine greedySampleStep_congr_order fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff]
  exact maxCut_greedy_le_iff_inv_l2_opNorm_le hk (hpos y₁ hy₁) (hne y₁ hy₁)
    (hpos y₂ hy₂) (hne y₂ hy₂)

/-- Strategy 1 (`MaxCut`, line 606): each iteration `m < Fintype.card V` of
`maxCutEnergyGreedySample` selects an unsampled vertex `yOpt` maximizing `|φ*_k(y)|^2` with
energy at least `(|S_m^c|)⁻¹`. -/
theorem maxCutEnergyGreedySample_succ_max (Fα : unitaryGroup V ℂ) (δ : V → ℝ) (α : ℝ) (k : ℕ)
    {m : ℕ} (hm : m < Fintype.card V) :
    let S_m := maxCutEnergyGreedySample Fα δ α k m
    ∃ yOpt ∈ Finset.univ \ S_m,
      maxCutEnergyGreedySample Fα δ α k (m + 1) = insert yOpt S_m ∧
        (∀ y ∈ Finset.univ \ S_m,
          maxCutEnergyScore Fα δ α k S_m y ≤ maxCutEnergyScore Fα δ α k S_m yOpt) ∧
        ((Finset.univ \ S_m).card : ℝ)⁻¹ ≤ maxCutEnergyScore Fα δ α k S_m yOpt := by
  intro S_m
  obtain ⟨yOpt, hyOpt, hstep, hge⟩ :=
    greedySample_succ_mem_sdiff_and_ge (maxCutEnergyScore Fα δ α k) hm
  refine ⟨yOpt, hyOpt, hstep, hge, ?_⟩
  have hne : (Finset.univ \ S_m).Nonempty := ⟨yOpt, hyOpt⟩
  have hsum : (1 : ℝ) ≤ (Finset.univ \ S_m).card * maxCutEnergyScore Fα δ α k S_m yOpt := by
    rw [← sum_maxCutEnergyScore_sdiff Fα δ α k hne, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ hge y hy
  have hcard : (0 : ℝ) < (Finset.univ \ S_m).card := Nat.cast_pos.mpr hne.card_pos
  exact (inv_le_iff_one_le_mul₀' hcard).mpr hsum

/-- Strategy 2 (`MaxSigMin`): single greedy step equivalence with the localized E-optimal
pseudoinverse spectral norm criterion when all lookahead extensions permit recovery. -/
theorem maxSigMinGreedyStep_eq_localized {Fα : unitaryGroup V ℂ} {F : Finset V} (hF : F.Nonempty)
    {S : Finset V} (hrec : ∀ y ∈ Finset.univ \ S, PermitsPerfectRecovery Fα (insert y S) F) :
    greedySampleStep
        (fun A y ↦ (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F).minSingularValue) S =
      greedySampleStep
        (fun A y ↦ -‖(spectralLimiting Fα F * inclMatrix (insert y A)).pinv‖) S := by
  refine greedySampleStep_congr_order fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff]
  exact maxSigMin_le_iff_pinv_l2_opNorm_le hF (hrec y₁ hy₁) (hrec y₂ hy₂)

/-- Strategy 2 (`MaxSigMin`): multi-step trajectory equivalence starting from any `S₀` whenever
intermediate lookahead extensions permit recovery. -/
theorem maxSigMinGreedySampleFrom_eq_localized {Fα : unitaryGroup V ℂ} {F : Finset V}
    (hF : F.Nonempty) (S₀ : Finset V) (m : ℕ)
    (hrec : ∀ k < m, ∀ y ∈ Finset.univ \ greedySampleFrom
        (fun A y ↦ (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F).minSingularValue) S₀ k,
      PermitsPerfectRecovery Fα (insert y (greedySampleFrom
        (fun A y ↦ (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F).minSingularValue) S₀ k))
        F) :
    greedySampleFrom
        (fun A y ↦ (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F).minSingularValue) S₀ m =
      greedySampleFrom
        (fun A y ↦ -‖(spectralLimiting Fα F * inclMatrix (insert y A)).pinv‖) S₀ m := by
  refine greedySampleFrom_congr_order fun k hk y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff]
  exact maxSigMin_le_iff_pinv_l2_opNorm_le hF (hrec k hk y₁ hy₁) (hrec k hk y₂ hy₂)

/-- Strategy 2 (`MaxSigMin`): full trajectory equivalence from `∅` when every singleton `{y}`
permits recovery (e.g., `|F| = 1`). -/
theorem maxSigMinGreedySample_eq_localized {Fα : unitaryGroup V ℂ} {F : Finset V} (hF : F.Nonempty)
    (hsing : ∀ y : V, PermitsPerfectRecovery Fα {y} F) (m : ℕ) :
    maxSigMinGreedySample Fα F m = maxSigMinLocalizedGreedySample Fα F m := by
  rw [maxSigMinGreedySample, maxSigMinLocalizedGreedySample,
    greedySample_eq_greedySampleFrom_empty, greedySample_eq_greedySampleFrom_empty]
  exact maxSigMinGreedySampleFrom_eq_localized hF ∅ m fun k _ y _ ↦
    (hsing y).subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self y _))

/-- Strategy 3 (`MinTrac`): single greedy step equivalence with the localized A-optimal
pseudoinverse trace criterion under perfect recovery. -/
theorem minTracGreedyStep_eq_localized (Fα : unitaryGroup V ℂ) (F : Finset V) {S : Finset V}
    (hrec : ∀ y ∈ Finset.univ \ S, PermitsPerfectRecovery Fα (insert y S) F) :
    greedySampleStep (fun A y ↦
        -RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F)ᴴ *
          submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F)⁻¹).trace) S =
      greedySampleStep (fun A y ↦
        -RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y A)
          (insert y A)).pinv).trace) S := by
  refine greedySampleStep_congr_order fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff, neg_le_neg_iff]
  exact minTrac_greedy_le_iff_pinv_trace_le (hrec y₂ hy₂) (hrec y₁ hy₁)

/-- Strategy 4 (`MinPinv`): single greedy step equivalence with the localized A-optimal
pseudoinverse trace criterion under perfect recovery. -/
theorem minPinvGreedyStep_eq_localized (Fα : unitaryGroup V ℂ) (F : Finset V) {S : Finset V}
    (hrec : ∀ y ∈ Finset.univ \ S, PermitsPerfectRecovery Fα (insert y S) F) :
    greedySampleStep (fun A y ↦
        -∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting (insert y A)).toEuclideanLin.singularValues i)⁻¹ ^ 2) S =
      greedySampleStep (fun A y ↦
        -RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y A)
          (insert y A)).pinv).trace) S := by
  refine greedySampleStep_congr_order fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff, neg_le_neg_iff]
  exact minPinv_greedy_le_iff (hrec y₂ hy₂) (hrec y₁ hy₁)

/-- Unification of Strategies 3 and 4 (`elsarticle-template.tex:858`): under perfect recovery,
`MinTrac` and `MinPinv` select the exact same greedy vertex at each step. -/
theorem minTracGreedyStep_eq_minPinvGreedyStep (Fα : unitaryGroup V ℂ) (F : Finset V)
    {S : Finset V} (hrec : ∀ y ∈ Finset.univ \ S, PermitsPerfectRecovery Fα (insert y S) F) :
    greedySampleStep (fun A y ↦
        -RCLike.re (((submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F)ᴴ *
          submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F)⁻¹).trace) S =
      greedySampleStep (fun A y ↦
        -∑ i : Fin F.card, ((vertexLimiting F * (Fα : Matrix V V ℂ) *
          vertexLimiting (insert y A)).toEuclideanLin.singularValues i)⁻¹ ^ 2) S :=
  (minTracGreedyStep_eq_localized Fα F hrec).trans
    (minPinvGreedyStep_eq_localized Fα F hrec).symm

/-- Strategy 5 (`MaxSig`): unconditional trajectory equality between squared singular values and
localized T-optimal trace across all iterations `m`. -/
theorem maxSigGreedySample_eq_localized (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) :
    maxSigGreedySample Fα F m = maxSigLocalizedGreedySample Fα F m := by
  rw [maxSigGreedySample, maxSigLocalizedGreedySample]
  refine greedySample_congr_order fun k _ y₁ _ y₂ _ ↦ ?_
  rw [← maxSig_le_iff_sum_sq_le, maxSig_le_iff_trace_le]

/-- Strategy 5 (`MaxSig`): unconditional trajectory equality between localized T-optimal trace
and single-vertex diagonal entry selection across all iterations `m`. -/
theorem maxSigLocalizedGreedySample_eq_diag (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) :
    maxSigLocalizedGreedySample Fα F m = maxSigDiagGreedySample Fα F m := by
  rw [maxSigLocalizedGreedySample, maxSigDiagGreedySample]
  refine greedySample_congr_order fun k _ y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [re_trace_submatrixSlice_insert _ (Finset.mem_sdiff.mp hy₁).2,
    re_trace_submatrixSlice_insert _ (Finset.mem_sdiff.mp hy₂).2, add_le_add_iff_right]

/-- Strategy 6 (`MaxVol`): unconditional trajectory equality between the submatrix product
determinant and the localized determinant across all iterations `m`. -/
theorem maxVolGreedySample_eq_localized (Fα : unitaryGroup V ℂ) (F : Finset V) (m : ℕ) :
    maxVolGreedySample Fα F m = maxVolLocalizedGreedySample Fα F m := by
  rw [maxVolGreedySample, maxVolLocalizedGreedySample]
  refine greedySample_congr_order fun k _ y₁ _ y₂ _ ↦ ?_
  rw [maxVol_greedy_det_eq, maxVol_greedy_det_eq]

/-- Strategy 6 (`MaxVol`): critical-size single-step equivalence with localized D-optimal
inverse-determinant minimization (`|insert y S| = |F|`). -/
theorem maxVolGreedyStep_eq_dOpt (Fα : unitaryGroup V ℂ) (F : Finset V) {S : Finset V}
    (hcard : ∀ y ∈ Finset.univ \ S, (insert y S).card = F.card)
    (hrec : ∀ y ∈ Finset.univ \ S, PermitsPerfectRecovery Fα (insert y S) F) :
    greedySampleStep (fun A y ↦
        RCLike.re (submatrixSlice (Fα : Matrix V V ℂ)ᴴ (insert y A) F *
          submatrixSlice (Fα : Matrix V V ℂ) F (insert y A)).det) S =
      greedySampleStep (fun A y ↦
        -RCLike.re ((submatrixSlice (spectralLimiting Fα F) (insert y A)
          (insert y A))⁻¹).det) S := by
  refine greedySampleStep_congr_order fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [neg_le_neg_iff]
  exact maxVol_greedy_le_iff (hcard y₁ hy₁) (hrec y₁ hy₁) (hcard y₂ hy₂) (hrec y₂ hy₂)

/-- Every Algorithm 1 greedy trajectory produces exact sampling-set cardinality `sCard` whenever
`sCard ≤ Fintype.card V`. -/
theorem card_greedySample_trajectory_eq (score : Finset V → V → ℝ) {sCard : ℕ}
    (hs : sCard ≤ Fintype.card V) : (greedySample score sCard).card = sCard := by
  rw [card_greedySample, min_eq_left hs]

end Algorithm1

/-! ### 2. Table 2 Operation-Count Complexity Bounds -/

section Table2Complexity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sdiff_card_le_card (S : Finset V) : (Finset.univ \ S).card ≤ Fintype.card V :=
  (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_univ)

omit [DecidableEq V] in
/-- Table 2 (Operator Computations, `O(N^3)`): an `N × N × N` matrix-multiplication triple loop
performs exact `(Fintype.card V) ^ 3` scalar operations. -/
theorem table2_operator_mul_ops_eq :
    ∑ _i : V, ∑ _j : V, (Finset.univ : Finset V).card = (Fintype.card V) ^ 3 := by
  simp [Finset.card_univ, pow_three]

omit [DecidableEq V] in
/-- Table 2 Row 1 (`MaxCut`, `O(N^2 |S|)`): over `sCard` greedy iterations, quadratic complement
eigensolver cost `(N - (S k).card) ^ 2` sums to at most `(Fintype.card V) ^ 2 * sCard`. -/
theorem table2_maxCut_ops_le (S : ℕ → Finset V) (sCard : ℕ) :
    ∑ k ∈ Finset.range sCard, (Fintype.card V - (S k).card) ^ 2 ≤
      (Fintype.card V) ^ 2 * sCard := by
  calc ∑ k ∈ Finset.range sCard, (Fintype.card V - (S k).card) ^ 2
      ≤ ∑ _k ∈ Finset.range sCard, (Fintype.card V) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    _ = (Fintype.card V) ^ 2 * sCard := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Table 2 Rows 2, 4, 5 (`MaxSigMin`, `MinPinv`, `MaxSig`, `O(N |S|^2 |F|^2)`): scanning all
candidates `y ∈ univ \ S k` with per-candidate `(k + 1) × |F|` SVD cost `(k + 1) * |F|^2` sums
to at most `Fintype.card V * sCard ^ 2 * F.card ^ 2`. -/
theorem table2_maxSigMin_minPinv_maxSig_ops_le (S : ℕ → Finset V) (F : Finset V) (sCard : ℕ) :
    ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * ((k + 1) * F.card ^ 2) ≤
      Fintype.card V * sCard ^ 2 * F.card ^ 2 := by
  calc ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * ((k + 1) * F.card ^ 2)
      ≤ ∑ _k ∈ Finset.range sCard, Fintype.card V * (sCard * F.card ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k + 1 ≤ sCard := Finset.mem_range.mp hk
        exact Nat.mul_le_mul (sdiff_card_le_card (S k)) (Nat.mul_le_mul_right _ hlt)
    _ = Fintype.card V * sCard ^ 2 * F.card ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Table 2 Row 3 (`MinTrac`, `O(N |S|^4)`): scanning all candidates `y ∈ univ \ S k` with
per-candidate `(k + 1) × (k + 1)` matrix-inversion cost `(k + 1) ^ 3` sums to at most
`Fintype.card V * sCard ^ 4`. -/
theorem table2_minTrac_ops_le (S : ℕ → Finset V) (sCard : ℕ) :
    ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * (k + 1) ^ 3 ≤
      Fintype.card V * sCard ^ 4 := by
  calc ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * (k + 1) ^ 3
      ≤ ∑ _k ∈ Finset.range sCard, Fintype.card V * sCard ^ 3 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hlt : k + 1 ≤ sCard := Finset.mem_range.mp hk
        exact Nat.mul_le_mul (sdiff_card_le_card (S k)) (Nat.pow_le_pow_left hlt 3)
    _ = Fintype.card V * sCard ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Table 2 Row 6 (`MaxVol`, `O(N |S| |F|^3)`): scanning all candidates `y ∈ univ \ S k` with
per-candidate `|F| × |F|` determinant cost `F.card ^ 3` sums to at most
`Fintype.card V * sCard * F.card ^ 3`. -/
theorem table2_maxVol_ops_le (S : ℕ → Finset V) (F : Finset V) (sCard : ℕ) :
    ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * F.card ^ 3 ≤
      Fintype.card V * sCard * F.card ^ 3 := by
  calc ∑ k ∈ Finset.range sCard, (Finset.univ \ S k).card * F.card ^ 3
      ≤ ∑ _k ∈ Finset.range sCard, Fintype.card V * F.card ^ 3 :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (sdiff_card_le_card (S k))
    _ = Fintype.card V * sCard * F.card ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Table 2 Row 7 (`MaxCov`, `O(P |S|)`): total column-support vector operations across `sCard`
iterations of `maxCovGreedySample` are bounded by `sCard * P`, where `P` is the nonzero support
cardinality of `fracLocalizationMatrix Fα w`. -/
theorem table2_maxCov_ops_le (Fα : unitaryGroup V ℂ) (w : V → ℝ) (ε : ℝ) (sCard : ℕ) :
    ∑ k ∈ Finset.range sCard,
        ∑ y ∈ Finset.univ \ maxCovGreedySample Fα w ε k,
          (colSupportFinset (fracLocalizationMatrix Fα w) y).card ≤
      sCard * (matrixSupportFinset (fracLocalizationMatrix Fα w)).card :=
  sum_range_maxCovGreedySample_colSupport_le Fα w ε sCard

end Table2Complexity

end Papers.arxiv_2605_26180
