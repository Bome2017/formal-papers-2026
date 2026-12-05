module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2601_11397.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-!
# Multi-Level ResNet Recursion, VPAE Parameterization, and Model-Based LSI

Formalization of Section 4.2 architectures and Model-Based Latent Space
Inference (M-LSI) from Emma Hart, Bas Peters, Julianne Chung, and Matthias Chung, *"Latent Space
Inference via Paired Autoencoders"* (`arXiv:2601.11397v1`):

1. **Multi-level ResNet-ASPP encoder recursion**: `resnetBlockStep`, `heteroResNetBlockStep`, and
   `resnetEncoderFold`, 0-based `k ∈ {0..8}` / 1-based `(k + 1) ∈ {1..9}`
   transition indicator `isSeismicTransitionLayer` (`k ∈ {2, 5, 8}` ↔ `k + 1 ∈ {3, 6, 9}`),
   3-level channel schedule `seismicResNetChannels` (`64 → 128 → 256` across levels `0..2`, `3..5`,
   `6..8`), single-step / 9-layer Lipschitz propagation (`resnetBlockStep_lipschitz`,
   `resnetEncoderFold_lipschitz`, `seismicResNet_encoderFold_lipschitz`), and the dimension-indexed
   3-level spatial-halving / channel-doubling encoder `seismicThreeLevelEncoder`.
2. **Variational Paired Autoencoder (VPAE) Gaussian parameterization**: diagonal latent covariance
   `vpaeDiagCov` (`\mathrm{diag}(\boldsymbol{\sigma})`), positive semidefiniteness and positive
   definiteness (`posSemidef_vpaeDiagCov`, `posDef_vpaeDiagCov`), `ℝ≥0`-guarded Gaussian
   reparameterization `vpaeReparam` / `vpaeReparamRV`, and first/second-moment covariance theorems
   (`integral_vpaeReparamRV`, `secondMomentMatrix_vpaeReparamRV_sub`,
   `covMatrix_map_vpaeReparamRV`).
3. **Model-Based LSI and `NeuralNetwork.ANN` realization**:
   `IsModelBasedLSIMin`, `isModelBasedLSIMin_iff_sq`, projected residual stability bound
   `modelBasedLSI_proj_res_bound`, `annPairedAutoencoder` built from `NeuralNetwork.ANN`
   networks with continuity via `ANN.continuous_realizeAt`, and concrete ReLU `ANN` paired
   autoencoder witness `exists_relu_ann_pairedAutoencoder`.

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Section 4.2):

- VPAE Gaussian latent parameterization (line 551): `vpaeDiagCov`, `posSemidef_vpaeDiagCov`,
  `posDef_vpaeDiagCov`, `vpaeReparam`, `vpaeReparamRV`, `integral_vpaeReparamRV`,
  `secondMomentMatrix_vpaeReparamRV_sub`, `covMatrix_map_vpaeReparamRV`.
- `\label{eq:resnetblock}` and multi-level ResNet schedule (lines 586–595): `resnetBlockStep`,
  `heteroResNetBlockStep`, `resnetEncoderFold`, `isSeismicTransitionLayer`,
  `seismicResNetChannels`, `seismicResNet_schedule`, `resnetBlockStep_lipschitz`,
  `heteroResNetBlockStep_lipschitz`, `resnetEncoderFold_lipschitz`,
  `seismicResNet_encoderFold_lipschitz`, `seismicLevelEncoder`, `seismicThreeLevelEncoder`,
  `seismicLevelEncoder_lipschitz`, `seismicThreeLevelEncoder_lipschitz`.
- `\label{eq:mslsi}` (lines 606–610): `IsModelBasedLSIMin`, `isModelBasedLSIMin_iff`,
  `isModelBasedLSIMin_iff_sq`, `modelBasedLSI_proj_res_bound`.
- Feedforward neural-network realization: `annPairedAutoencoder`,
  `continuous_annPairedAutoencoder_surrogates`, `exists_relu_ann_pairedAutoencoder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

open Matrix WithLp NeuralNetwork MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Multi-Level ResNet Encoder Recursion and VPAE Latent Parameterization -/

section ResNetAndVPAE

/-- Single ResNet-ASPP encoder block step:
`S_{k+1} = P_k(C_k(S_k) - ASPP_k(S_k))`. -/
def resnetBlockStep {State : Type*} [Sub State] (P C ASPP : State → State) (S : State) : State :=
  P (C S - ASPP S)

@[simp]
theorem resnetBlockStep_apply {State : Type*} [Sub State] (P C ASPP : State → State) (S : State) :
    resnetBlockStep P C ASPP S = P (C S - ASPP S) :=
  rfl

/-- Heterogeneous-dimension ResNet-ASPP encoder block step allowing
`C` and `ASPP` to map `StateIn → StateMid` and pooling `P` to map `StateMid → StateOut`. -/
def heteroResNetBlockStep {StateIn StateMid StateOut : Type*} [Sub StateMid]
    (P : StateMid → StateOut) (C ASPP : StateIn → StateMid) (S : StateIn) : StateOut :=
  P (C S - ASPP S)

@[simp]
theorem heteroResNetBlockStep_apply {StateIn StateMid StateOut : Type*} [Sub StateMid]
    (P : StateMid → StateOut) (C ASPP : StateIn → StateMid) (S : StateIn) :
    heteroResNetBlockStep P C ASPP S = P (C S - ASPP S) :=
  rfl

/-- `K`-layer ResNet encoder fold iterating `S_{k+1} = P_k(C_k(S_k) - ASPP_k(S_k))`
for 0-based `k = 0, ..., K - 1` (corresponding to 1-based layer indices `k + 1 = 1, ..., K`). -/
def resnetEncoderFold {State : Type*} [Sub State] (P C ASPP : ℕ → State → State) :
    ℕ → State → State
  | 0, S => S
  | k + 1, S => resnetBlockStep (P k) (C k) (ASPP k) (resnetEncoderFold P C ASPP k S)

@[simp]
theorem resnetEncoderFold_zero {State : Type*} [Sub State] (P C ASPP : ℕ → State → State)
    (S : State) :
    resnetEncoderFold P C ASPP 0 S = S :=
  rfl

@[simp]
theorem resnetEncoderFold_succ {State : Type*} [Sub State] (P C ASPP : ℕ → State → State)
    (k : ℕ) (S : State) :
    resnetEncoderFold P C ASPP (k + 1) S =
      resnetBlockStep (P k) (C k) (ASPP k) (resnetEncoderFold P C ASPP k S) :=
  rfl

/-- Predicate marking the 0-based transition layers `k ∈ {2, 5, 8}` (corresponding to 1-based
layers `k + 1 ∈ {3, 6, 9}` at the end of the three 3-layer levels `{0,1,2}`, `{3,4,5}`,
`{6,7,8}`) where `P_k` pools spatially and `C_k` doubles the channel count. -/
def isSeismicTransitionLayer (k : ℕ) : Bool :=
  decide (k = 2 ∨ k = 5 ∨ k = 8)

/-- Channel schedule `64 · 2^{⌊k / 3⌋}` at 0-based layer `k`: `64` on level 0 (`k < 3`),
`128` on level 1 (`3 ≤ k < 6`), `256` on level 2 (`6 ≤ k < 9`), and `512` at output (`k = 9`). -/
def seismicResNetChannels (k : ℕ) : ℕ :=
  64 * 2 ^ (k / 3)

/-- Verification that `seismicResNetChannels` matches `64 → 128 → 256` across levels `0..2`,
`3..5`, `6..8` and doubles precisely at the transition layers `k ∈ {2, 5, 8}`
(1-based `k + 1 ∈ {3, 6, 9}`). -/
theorem seismicResNet_schedule :
    (∀ k, k < 3 → seismicResNetChannels k = 64) ∧
    (∀ k, 3 ≤ k → k < 6 → seismicResNetChannels k = 128) ∧
    (∀ k, 6 ≤ k → k < 9 → seismicResNetChannels k = 256) ∧
    seismicResNetChannels 9 = 512 ∧
    (∀ k, k < 9 → (isSeismicTransitionLayer k = true ↔
      seismicResNetChannels (k + 1) = 2 * seismicResNetChannels k)) ∧
    (∀ k, k < 9 → (isSeismicTransitionLayer k = false ↔
      seismicResNetChannels (k + 1) = seismicResNetChannels k)) := by
  refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_, by decide,
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hdiv : k / 3 = 0 := Nat.div_eq_of_lt hk
    simp [seismicResNetChannels, hdiv]
  · have hdiv : k / 3 = 1 := by omega
    simp [seismicResNetChannels, hdiv]
  · have hdiv : k / 3 = 2 := by omega
    simp [seismicResNetChannels, hdiv]
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Single-step Lipschitz bound for `heteroResNetBlockStep`: if `P` is `L_P`-Lipschitz
(`0 ≤ L_P`), `C` is `L_C`-Lipschitz, and `ASPP` is `L_ASPP`-Lipschitz, then
`heteroResNetBlockStep P C ASPP` is `L_P * (L_C + L_ASPP)`-Lipschitz. -/
theorem heteroResNetBlockStep_lipschitz {StateIn StateMid StateOut : Type*}
    [NormedAddCommGroup StateIn] [NormedAddCommGroup StateMid] [NormedAddCommGroup StateOut]
    {P : StateMid → StateOut} {C ASPP : StateIn → StateMid} {LP LC LASPP : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ u v, ‖P u - P v‖ ≤ LP * ‖u - v‖)
    (hC : ∀ u v, ‖C u - C v‖ ≤ LC * ‖u - v‖)
    (hASPP : ∀ u v, ‖ASPP u - ASPP v‖ ≤ LASPP * ‖u - v‖)
    (S₁ S₂ : StateIn) :
    ‖heteroResNetBlockStep P C ASPP S₁ - heteroResNetBlockStep P C ASPP S₂‖ ≤
      LP * (LC + LASPP) * ‖S₁ - S₂‖ := by
  have hdiff : (C S₁ - ASPP S₁) - (C S₂ - ASPP S₂) = (C S₁ - C S₂) - (ASPP S₁ - ASPP S₂) := by
    abel
  calc ‖heteroResNetBlockStep P C ASPP S₁ - heteroResNetBlockStep P C ASPP S₂‖
      = ‖P (C S₁ - ASPP S₁) - P (C S₂ - ASPP S₂)‖ := by rfl
    _ ≤ LP * ‖(C S₁ - ASPP S₁) - (C S₂ - ASPP S₂)‖ := hP _ _
    _ = LP * ‖(C S₁ - C S₂) - (ASPP S₁ - ASPP S₂)‖ := by rw [hdiff]
    _ ≤ LP * (‖C S₁ - C S₂‖ + ‖ASPP S₁ - ASPP S₂‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hLP
    _ ≤ LP * (LC * ‖S₁ - S₂‖ + LASPP * ‖S₁ - S₂‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hC S₁ S₂) (hASPP S₁ S₂)) hLP
    _ = LP * (LC + LASPP) * ‖S₁ - S₂‖ := by ring

/-- Single-step Lipschitz bound for `resnetBlockStep`:
if `P` is `L_P`-Lipschitz, `C` is `L_C`-Lipschitz, and `ASPP` is `L_ASPP`-Lipschitz, then
`resnetBlockStep P C ASPP` is `L_P * (L_C + L_ASPP)`-Lipschitz. -/
theorem resnetBlockStep_lipschitz {State : Type*} [NormedAddCommGroup State]
    {P C ASPP : State → State} {LP LC LASPP : ℝ}
    (hLP : 0 ≤ LP) (hP : ∀ u v, ‖P u - P v‖ ≤ LP * ‖u - v‖)
    (hC : ∀ u v, ‖C u - C v‖ ≤ LC * ‖u - v‖)
    (hASPP : ∀ u v, ‖ASPP u - ASPP v‖ ≤ LASPP * ‖u - v‖)
    (S₁ S₂ : State) :
    ‖resnetBlockStep P C ASPP S₁ - resnetBlockStep P C ASPP S₂‖ ≤
      LP * (LC + LASPP) * ‖S₁ - S₂‖ := by
  change ‖heteroResNetBlockStep P C ASPP S₁ - heteroResNetBlockStep P C ASPP S₂‖ ≤ _
  exact heteroResNetBlockStep_lipschitz hLP hP hC hASPP S₁ S₂

/-- Multi-layer Lipschitz propagation across `K` ResNet-ASPP encoder blocks. -/
theorem resnetEncoderFold_lipschitz {State : Type*} [NormedAddCommGroup State]
    (P C ASPP : ℕ → State → State) (LP LC LASPP : ℕ → ℝ)
    (hLP : ∀ k, 0 ≤ LP k)
    (hP : ∀ k u v, ‖P k u - P k v‖ ≤ LP k * ‖u - v‖)
    (hC : ∀ k u v, ‖C k u - C k v‖ ≤ LC k * ‖u - v‖)
    (hASPP : ∀ k u v, ‖ASPP k u - ASPP k v‖ ≤ LASPP k * ‖u - v‖)
    (K : ℕ) (S₁ S₂ : State) :
    ‖resnetEncoderFold P C ASPP K S₁ - resnetEncoderFold P C ASPP K S₂‖ ≤
      (∏ k ∈ Finset.range K, LP k * (LC k + LASPP k)) * ‖S₁ - S₂‖ := by
  by_cases hS : S₁ = S₂
  · subst hS
    simp
  have hpos : 0 < ‖S₁ - S₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hS)
  induction K with
  | zero => simp
  | succ k ih =>
    rw [resnetEncoderFold_succ, resnetEncoderFold_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ (LC k + LASPP k) * ‖S₁ - S₂‖ := by
      have h0 : 0 ≤ ‖C k S₁ - C k S₂‖ + ‖ASPP k S₁ - ASPP k S₂‖ :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h1 : ‖C k S₁ - C k S₂‖ + ‖ASPP k S₁ - ASPP k S₂‖ ≤ (LC k + LASPP k) * ‖S₁ - S₂‖ := by
        calc ‖C k S₁ - C k S₂‖ + ‖ASPP k S₁ - ASPP k S₂‖
            ≤ LC k * ‖S₁ - S₂‖ + LASPP k * ‖S₁ - S₂‖ := add_le_add (hC k S₁ S₂) (hASPP k S₁ S₂)
          _ = (LC k + LASPP k) * ‖S₁ - S₂‖ := by ring
      exact h0.trans h1
    have hstep_nonneg : 0 ≤ LP k * (LC k + LASPP k) :=
      mul_nonneg (hLP k) (nonneg_of_mul_nonneg_left hsum hpos)
    calc ‖resnetBlockStep (P k) (C k) (ASPP k) (resnetEncoderFold P C ASPP k S₁) -
            resnetBlockStep (P k) (C k) (ASPP k) (resnetEncoderFold P C ASPP k S₂)‖
        ≤ LP k * (LC k + LASPP k) *
            ‖resnetEncoderFold P C ASPP k S₁ - resnetEncoderFold P C ASPP k S₂‖ :=
          resnetBlockStep_lipschitz (hLP k) (hP k) (hC k) (hASPP k) _ _
      _ ≤ LP k * (LC k + LASPP k) *
            ((∏ j ∈ Finset.range k, LP j * (LC j + LASPP j)) * ‖S₁ - S₂‖) :=
          mul_le_mul_of_nonneg_left ih hstep_nonneg
      _ = (∏ j ∈ Finset.range k, LP j * (LC j + LASPP j)) *
            (LP k * (LC k + LASPP k)) * ‖S₁ - S₂‖ := by
          ring

private lemma resnetEncoderFold_congr_lt {State : Type*} [Sub State]
    (P P' C C' ASPP : ℕ → State → State) (m : ℕ)
    (hP : ∀ k < m, P k = P' k) (hC : ∀ k < m, C k = C' k) (S : State) :
    resnetEncoderFold P C ASPP m S = resnetEncoderFold P' C' ASPP m S := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [resnetEncoderFold_succ, resnetEncoderFold_succ,
      ih (fun j hj ↦ hP j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hC j (Nat.lt_succ_of_lt hj)),
      hP k (Nat.lt_succ_self k), hC k (Nat.lt_succ_self k)]

/-- **9-layer seismic ResNet-ASPP Lipschitz specialization.**
When non-transition layers (`isSeismicTransitionLayer k = false`, i.e. `k ∉ {2, 5, 8}`) have
`P k = id` and `C k = id`, the 9-layer fold `resnetEncoderFold P C ASPP 9` admits the exact
3-level product bound combining `(1 + LASPP k)` on `k ∈ {0, 1, 3, 4, 6, 7}` with
`LP k * (LC k + LASPP k)` on transition layers `k ∈ {2, 5, 8}`. -/
theorem seismicResNet_encoderFold_lipschitz {State : Type*} [NormedAddCommGroup State]
    (P C ASPP : ℕ → State → State) (LP LC LASPP : ℕ → ℝ)
    (hLP : ∀ k, k < 9 → isSeismicTransitionLayer k = true → 0 ≤ LP k)
    (hP : ∀ k u v, k < 9 → isSeismicTransitionLayer k = true → ‖P k u - P k v‖ ≤ LP k * ‖u - v‖)
    (hC : ∀ k u v, k < 9 → isSeismicTransitionLayer k = true → ‖C k u - C k v‖ ≤ LC k * ‖u - v‖)
    (hASPP : ∀ k u v, k < 9 → ‖ASPP k u - ASPP k v‖ ≤ LASPP k * ‖u - v‖)
    (hNonTrans : ∀ k, k < 9 → isSeismicTransitionLayer k = false → P k = id ∧ C k = id)
    (S₁ S₂ : State) :
    ‖resnetEncoderFold P C ASPP 9 S₁ - resnetEncoderFold P C ASPP 9 S₂‖ ≤
      ((1 + LASPP 0) * (1 + LASPP 1) * (LP 2 * (LC 2 + LASPP 2)) *
       (1 + LASPP 3) * (1 + LASPP 4) * (LP 5 * (LC 5 + LASPP 5)) *
       (1 + LASPP 6) * (1 + LASPP 7) * (LP 8 * (LC 8 + LASPP 8))) * ‖S₁ - S₂‖ := by
  let P' : ℕ → State → State := fun k ↦ if k < 9 then P k else id
  let C' : ℕ → State → State := fun k ↦ if k < 9 then C k else id
  let ASPP' : ℕ → State → State := fun k ↦ if k < 9 then ASPP k else fun _ ↦ 0
  let LP' : ℕ → ℝ := fun k ↦
    if _ : k < 9 ∧ isSeismicTransitionLayer k = true then LP k else 1
  let LC' : ℕ → ℝ := fun k ↦
    if _ : k < 9 ∧ isSeismicTransitionLayer k = true then LC k else 1
  let LASPP' : ℕ → ℝ := fun k ↦ if k < 9 then LASPP k else 0
  have hfold : ∀ S, resnetEncoderFold P C ASPP 9 S = resnetEncoderFold P' C' ASPP' 9 S := by
    intro S
    have h₁ := resnetEncoderFold_congr_lt P P' C C' ASPP 9
      (fun k hk ↦ by simp [P', hk]) (fun k hk ↦ by simp [C', hk]) S
    rw [h₁]
    clear h₁
    suffices h : ∀ m ≤ 9, resnetEncoderFold P' C' ASPP m S = resnetEncoderFold P' C' ASPP' m S from
      h 9 le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [resnetEncoderFold_succ, resnetEncoderFold_succ, ih (Nat.le_of_succ_le hm)]
      have hk9 : k < 9 := by omega
      simp [ASPP', hk9]
  have hLP' : ∀ k, 0 ≤ LP' k := fun k ↦ by
    dsimp [LP']
    split_ifs with h
    · exact hLP k h.1 h.2
    · exact zero_le_one
  have hP' : ∀ k u v, ‖P' k u - P' k v‖ ≤ LP' k * ‖u - v‖ := fun k u v ↦ by
    dsimp [P', LP']
    by_cases hk : k < 9
    · by_cases ht : isSeismicTransitionLayer k = true
      · simp only [hk, ht, and_self, ↓reduceIte]
        exact hP k u v hk ht
      · have hnt : isSeismicTransitionLayer k = false := Bool.eq_false_iff.mpr ht
        simp only [hk, ht, ↓reduceIte, (hNonTrans k hk hnt).1]
        simp
    · simp only [hk, false_and, ↓reduceIte]
      simp
  have hC' : ∀ k u v, ‖C' k u - C' k v‖ ≤ LC' k * ‖u - v‖ := fun k u v ↦ by
    dsimp [C', LC']
    by_cases hk : k < 9
    · by_cases ht : isSeismicTransitionLayer k = true
      · simp only [hk, ht, and_self, ↓reduceIte]
        exact hC k u v hk ht
      · have hnt : isSeismicTransitionLayer k = false := Bool.eq_false_iff.mpr ht
        simp only [hk, ht, ↓reduceIte, (hNonTrans k hk hnt).2]
        simp
    · simp only [hk, false_and, ↓reduceIte]
      simp
  have hASPP' : ∀ k u v, ‖ASPP' k u - ASPP' k v‖ ≤ LASPP' k * ‖u - v‖ := fun k u v ↦ by
    dsimp [ASPP', LASPP']
    split_ifs with hk
    · exact hASPP k u v hk
    · simp
  have hlip := resnetEncoderFold_lipschitz P' C' ASPP' LP' LC' LASPP' hLP' hP' hC' hASPP' 9 S₁ S₂
  rw [← hfold S₁, ← hfold S₂] at hlip
  have hprod :
      (∏ k ∈ Finset.range 9, LP' k * (LC' k + LASPP' k)) =
      (1 + LASPP 0) * (1 + LASPP 1) * (LP 2 * (LC 2 + LASPP 2)) *
      (1 + LASPP 3) * (1 + LASPP 4) * (LP 5 * (LC 5 + LASPP 5)) *
      (1 + LASPP 6) * (1 + LASPP 7) * (LP 8 * (LC 8 + LASPP 8)) := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    simp only [LP', LC', LASPP', isSeismicTransitionLayer]
    norm_num [decide_eq_true_eq]
  rwa [hprod] at hlip

/-- Single 3-layer seismic ResNet level (`level ∈ {0, 1, 2}`): runs two non-transition
identity-`(P, C)` blocks inside `ℝ^{inSpatial * seismicResNetChannels (3 * level)}` via
`resnetEncoderFold`, followed by a transition block `heteroResNetBlockStep PTr CTr ASPPTr` where
`CTr` and `ASPPTr` double the channel count to `seismicResNetChannels (3 * (level + 1))` and
`PTr` pools spatially from `inSpatial` to `outSpatial`. -/
def seismicLevelEncoder (inSpatial outSpatial level : ℕ)
    (asppInner : ℕ →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))))
    (PTr :
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * (level + 1)))) →
      EuclideanSpace ℝ (Fin (outSpatial * seismicResNetChannels (3 * (level + 1)))))
    (CTr ASPPTr :
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * (level + 1)))))
    (S : EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level)))) :
    EuclideanSpace ℝ (Fin (outSpatial * seismicResNetChannels (3 * (level + 1)))) :=
  heteroResNetBlockStep PTr CTr ASPPTr
    (resnetEncoderFold (fun _ ↦ id) (fun _ ↦ id) asppInner 2 S)

/-- Lipschitz propagation across one 3-layer `seismicLevelEncoder` block. -/
theorem seismicLevelEncoder_lipschitz (inSpatial outSpatial level : ℕ)
    (asppInner : ℕ →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))))
    (PTr :
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * (level + 1)))) →
      EuclideanSpace ℝ (Fin (outSpatial * seismicResNetChannels (3 * (level + 1)))))
    (CTr ASPPTr :
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * (level + 1)))))
    {L0 L1 LPTr LCTr LASPPTr : ℝ}
    (h0 : ∀ u v, ‖asppInner 0 u - asppInner 0 v‖ ≤ L0 * ‖u - v‖)
    (h1 : ∀ u v, ‖asppInner 1 u - asppInner 1 v‖ ≤ L1 * ‖u - v‖)
    (hLP : 0 ≤ LPTr)
    (hP : ∀ u v, ‖PTr u - PTr v‖ ≤ LPTr * ‖u - v‖)
    (hC : ∀ u v, ‖CTr u - CTr v‖ ≤ LCTr * ‖u - v‖)
    (hASPP : ∀ u v, ‖ASPPTr u - ASPPTr v‖ ≤ LASPPTr * ‖u - v‖)
    (S₁ S₂ : EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level)))) :
    ‖seismicLevelEncoder inSpatial outSpatial level asppInner PTr CTr ASPPTr S₁ -
        seismicLevelEncoder inSpatial outSpatial level asppInner PTr CTr ASPPTr S₂‖ ≤
      (LPTr * (LCTr + LASPPTr)) * ((1 + L0) * (1 + L1)) * ‖S₁ - S₂‖ := by
  by_cases hS : S₁ = S₂
  · subst hS; simp
  have hpos : 0 < ‖S₁ - S₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hS)
  let aspp' : ℕ →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) →
      EuclideanSpace ℝ (Fin (inSpatial * seismicResNetChannels (3 * level))) :=
    fun k ↦ if k = 0 then asppInner 0 else if k = 1 then asppInner 1 else fun _ ↦ 0
  let L' : ℕ → ℝ := fun k ↦ if k = 0 then L0 else if k = 1 then L1 else 0
  have hASPP' : ∀ k u v, ‖aspp' k u - aspp' k v‖ ≤ L' k * ‖u - v‖ := fun k u v ↦ by
    dsimp [aspp', L']
    split_ifs with hk0 hk1
    · exact h0 u v
    · exact h1 u v
    · simp
  have hfold_eq : ∀ S,
      resnetEncoderFold (fun _ ↦ id) (fun _ ↦ id) asppInner 2 S =
        resnetEncoderFold (fun _ ↦ id) (fun _ ↦ id) aspp' 2 S := fun S ↦ by
    simp [resnetEncoderFold_succ, resnetEncoderFold_zero, resnetBlockStep_apply, aspp']
  have hfold_lip := resnetEncoderFold_lipschitz (fun _ ↦ id) (fun _ ↦ id) aspp'
    (fun _ ↦ 1) (fun _ ↦ 1) L' (fun _ ↦ zero_le_one) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    hASPP' 2 S₁ S₂
  rw [← hfold_eq S₁, ← hfold_eq S₂] at hfold_lip
  have hprod : (∏ k ∈ Finset.range 2, (1 : ℝ) * (1 + L' k)) = (1 + L0) * (1 + L1) := by
    simp [Finset.prod_range_succ, L']
  rw [hprod] at hfold_lip
  have hCsum : 0 ≤ (LCTr + LASPPTr) * ‖S₁ - S₂‖ := by
    have h0' : 0 ≤ ‖CTr S₁ - CTr S₂‖ + ‖ASPPTr S₁ - ASPPTr S₂‖ := by positivity
    have h1' : ‖CTr S₁ - CTr S₂‖ + ‖ASPPTr S₁ - ASPPTr S₂‖ ≤ (LCTr + LASPPTr) * ‖S₁ - S₂‖ := by
      calc ‖CTr S₁ - CTr S₂‖ + ‖ASPPTr S₁ - ASPPTr S₂‖
          ≤ LCTr * ‖S₁ - S₂‖ + LASPPTr * ‖S₁ - S₂‖ := add_le_add (hC S₁ S₂) (hASPP S₁ S₂)
        _ = (LCTr + LASPPTr) * ‖S₁ - S₂‖ := by ring
    exact h0'.trans h1'
  have hTrNonneg : 0 ≤ LPTr * (LCTr + LASPPTr) :=
    mul_nonneg hLP (nonneg_of_mul_nonneg_left hCsum hpos)
  calc ‖seismicLevelEncoder inSpatial outSpatial level asppInner PTr CTr ASPPTr S₁ -
          seismicLevelEncoder inSpatial outSpatial level asppInner PTr CTr ASPPTr S₂‖
      ≤ LPTr * (LCTr + LASPPTr) *
          ‖resnetEncoderFold (fun _ ↦ id) (fun _ ↦ id) asppInner 2 S₁ -
            resnetEncoderFold (fun _ ↦ id) (fun _ ↦ id) asppInner 2 S₂‖ :=
        heteroResNetBlockStep_lipschitz hLP hP hC hASPP _ _
    _ ≤ LPTr * (LCTr + LASPPTr) * ((1 + L0) * (1 + L1) * ‖S₁ - S₂‖) :=
        mul_le_mul_of_nonneg_left hfold_lip hTrNonneg
    _ = LPTr * (LCTr + LASPPTr) * ((1 + L0) * (1 + L1)) * ‖S₁ - S₂‖ := by ring

/-- Full 3-level, 9-layer seismic ResNet encoder (`Section 4.2`):
composes three `seismicLevelEncoder` blocks with channel widths
`64 → 128 → 256 → 512` (`seismicResNetChannels (3 * level)`) and spatial dimensions
`s₀ → s₁ → s₂ → s₃` (in the paper, spatial resolution halves at each transition layer
`k + 1 ∈ {3, 6, 9}`). -/
def seismicThreeLevelEncoder (s₀ s₁ s₂ s₃ : ℕ)
    (aspp0 : ℕ →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)) →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)))
    (P0Tr :
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)))
    (C0Tr ASPP0Tr :
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)) →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 3)))
    (aspp1 : ℕ →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)))
    (P1Tr :
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)))
    (C1Tr ASPP1Tr :
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 6)))
    (aspp2 : ℕ →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)))
    (P2Tr :
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 9)) →
      EuclideanSpace ℝ (Fin (s₃ * seismicResNetChannels 9)))
    (C2Tr ASPP2Tr :
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 9)))
    (S : EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0))) :
    EuclideanSpace ℝ (Fin (s₃ * seismicResNetChannels 9)) :=
  let h1 := seismicLevelEncoder s₀ s₁ 0 aspp0 P0Tr C0Tr ASPP0Tr S
  let h2 := seismicLevelEncoder s₁ s₂ 1 aspp1 P1Tr C1Tr ASPP1Tr h1
  seismicLevelEncoder s₂ s₃ 2 aspp2 P2Tr C2Tr ASPP2Tr h2

/-- Multi-level Lipschitz propagation for `seismicThreeLevelEncoder` with positive spatial grid
sizes `[NeZero s₁] [NeZero s₂]`. -/
theorem seismicThreeLevelEncoder_lipschitz (s₀ s₁ s₂ s₃ : ℕ) [NeZero s₁] [NeZero s₂]
    (aspp0 : ℕ →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)) →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)))
    (P0Tr :
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)))
    (C0Tr ASPP0Tr :
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0)) →
      EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 3)))
    (aspp1 : ℕ →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)))
    (P1Tr :
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)))
    (C1Tr ASPP1Tr :
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) →
      EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 6)))
    (aspp2 : ℕ →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)))
    (P2Tr :
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 9)) →
      EuclideanSpace ℝ (Fin (s₃ * seismicResNetChannels 9)))
    (C2Tr ASPP2Tr :
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) →
      EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 9)))
    {L0 L1 LP0 LC0 LA0 L3 L4 LP1 LC1 LA1 L6 L7 LP2 LC2 LA2 : ℝ}
    (h0 : ∀ u v, ‖aspp0 0 u - aspp0 0 v‖ ≤ L0 * ‖u - v‖)
    (h1 : ∀ u v, ‖aspp0 1 u - aspp0 1 v‖ ≤ L1 * ‖u - v‖)
    (hLP0 : 0 ≤ LP0)
    (hP0 : ∀ u v, ‖P0Tr u - P0Tr v‖ ≤ LP0 * ‖u - v‖)
    (hC0 : ∀ u v, ‖C0Tr u - C0Tr v‖ ≤ LC0 * ‖u - v‖)
    (hA0 : ∀ u v, ‖ASPP0Tr u - ASPP0Tr v‖ ≤ LA0 * ‖u - v‖)
    (h3 : ∀ u v, ‖aspp1 0 u - aspp1 0 v‖ ≤ L3 * ‖u - v‖)
    (h4 : ∀ u v, ‖aspp1 1 u - aspp1 1 v‖ ≤ L4 * ‖u - v‖)
    (hLP1 : 0 ≤ LP1)
    (hP1 : ∀ u v, ‖P1Tr u - P1Tr v‖ ≤ LP1 * ‖u - v‖)
    (hC1 : ∀ u v, ‖C1Tr u - C1Tr v‖ ≤ LC1 * ‖u - v‖)
    (hA1 : ∀ u v, ‖ASPP1Tr u - ASPP1Tr v‖ ≤ LA1 * ‖u - v‖)
    (h6 : ∀ u v, ‖aspp2 0 u - aspp2 0 v‖ ≤ L6 * ‖u - v‖)
    (h7 : ∀ u v, ‖aspp2 1 u - aspp2 1 v‖ ≤ L7 * ‖u - v‖)
    (hLP2 : 0 ≤ LP2)
    (hP2 : ∀ u v, ‖P2Tr u - P2Tr v‖ ≤ LP2 * ‖u - v‖)
    (hC2 : ∀ u v, ‖C2Tr u - C2Tr v‖ ≤ LC2 * ‖u - v‖)
    (hA2 : ∀ u v, ‖ASPP2Tr u - ASPP2Tr v‖ ≤ LA2 * ‖u - v‖)
    (S₁ S₂ : EuclideanSpace ℝ (Fin (s₀ * seismicResNetChannels 0))) :
    ‖seismicThreeLevelEncoder s₀ s₁ s₂ s₃ aspp0 P0Tr C0Tr ASPP0Tr aspp1 P1Tr C1Tr ASPP1Tr
          aspp2 P2Tr C2Tr ASPP2Tr S₁ -
        seismicThreeLevelEncoder s₀ s₁ s₂ s₃ aspp0 P0Tr C0Tr ASPP0Tr aspp1 P1Tr C1Tr ASPP1Tr
          aspp2 P2Tr C2Tr ASPP2Tr S₂‖ ≤
      ((LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7))) *
        ((LP1 * (LC1 + LA1)) * ((1 + L3) * (1 + L4))) *
        ((LP0 * (LC0 + LA0)) * ((1 + L0) * (1 + L1))) * ‖S₁ - S₂‖ := by
  by_cases hS : S₁ = S₂
  · subst hS; simp
  let F0 := seismicLevelEncoder s₀ s₁ 0 aspp0 P0Tr C0Tr ASPP0Tr
  let F1 := seismicLevelEncoder s₁ s₂ 1 aspp1 P1Tr C1Tr ASPP1Tr
  let F2 := seismicLevelEncoder s₂ s₃ 2 aspp2 P2Tr C2Tr ASPP2Tr
  have hl0 := seismicLevelEncoder_lipschitz s₀ s₁ 0 aspp0 P0Tr C0Tr ASPP0Tr
    h0 h1 hLP0 hP0 hC0 hA0 S₁ S₂
  have hl1 := seismicLevelEncoder_lipschitz s₁ s₂ 1 aspp1 P1Tr C1Tr ASPP1Tr
    h3 h4 hLP1 hP1 hC1 hA1 (F0 S₁) (F0 S₂)
  have hl2 := seismicLevelEncoder_lipschitz s₂ s₃ 2 aspp2 P2Tr C2Tr ASPP2Tr
    h6 h7 hLP2 hP2 hC2 hA2 (F1 (F0 S₁)) (F1 (F0 S₂))
  have hm1 : 0 ≤ (LP1 * (LC1 + LA1)) * ((1 + L3) * (1 + L4)) := by
    have hpos1 : 0 < s₁ * seismicResNetChannels 3 :=
      Nat.mul_pos (NeZero.pos s₁) (by simp [seismicResNetChannels])
    let e1 : EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) :=
      EuclideanSpace.single ⟨0, hpos1⟩ 1
    have he1 : e1 ≠ 0 := fun h ↦ by
      have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin (s₁ * seismicResNetChannels 3)) ↦
        v ⟨0, hpos1⟩) h
      simp [e1] at h0'
    have hlip := seismicLevelEncoder_lipschitz s₁ s₂ 1 aspp1 P1Tr C1Tr ASPP1Tr
      h3 h4 hLP1 hP1 hC1 hA1 e1 0
    have he1pos : 0 < ‖e1 - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he1)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlip) he1pos
  have hm2 : 0 ≤ (LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7)) := by
    have hpos2 : 0 < s₂ * seismicResNetChannels 6 :=
      Nat.mul_pos (NeZero.pos s₂) (by simp [seismicResNetChannels])
    let e2 : EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) :=
      EuclideanSpace.single ⟨0, hpos2⟩ 1
    have he2 : e2 ≠ 0 := fun h ↦ by
      have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin (s₂ * seismicResNetChannels 6)) ↦
        v ⟨0, hpos2⟩) h
      simp [e2] at h0'
    have hlip := seismicLevelEncoder_lipschitz s₂ s₃ 2 aspp2 P2Tr C2Tr ASPP2Tr
      h6 h7 hLP2 hP2 hC2 hA2 e2 0
    have he2pos : 0 < ‖e2 - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he2)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlip) he2pos
  change ‖F2 (F1 (F0 S₁)) - F2 (F1 (F0 S₂))‖ ≤ _
  calc ‖F2 (F1 (F0 S₁)) - F2 (F1 (F0 S₂))‖
      ≤ (LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7)) * ‖F1 (F0 S₁) - F1 (F0 S₂)‖ := hl2
    _ ≤ (LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7)) *
          ((LP1 * (LC1 + LA1)) * ((1 + L3) * (1 + L4)) * ‖F0 S₁ - F0 S₂‖) :=
        mul_le_mul_of_nonneg_left hl1 hm2
    _ ≤ (LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7)) *
          ((LP1 * (LC1 + LA1)) * ((1 + L3) * (1 + L4)) *
            ((LP0 * (LC0 + LA0)) * ((1 + L0) * (1 + L1)) * ‖S₁ - S₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl0 hm1) hm2
    _ = ((LP2 * (LC2 + LA2)) * ((1 + L6) * (1 + L7))) *
          ((LP1 * (LC1 + LA1)) * ((1 + L3) * (1 + L4))) *
          ((LP0 * (LC0 + LA0)) * ((1 + L0) * (1 + L1))) * ‖S₁ - S₂‖ := by ring

/-- Diagonal Gaussian covariance matrix `\mathrm{diag}(\boldsymbol{\sigma})` for Variational
Paired Autoencoders (`\mathbf{z} \sim \mathcal{N}(\boldsymbol{\mu}, \mathrm{diag}(\sigma))`,
Section 4.2). -/
def vpaeDiagCov {d : ℕ} (σ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal σ

/-- Positive semidefiniteness of `vpaeDiagCov σ` when `0 ≤ σ i` for all `i`. -/
theorem posSemidef_vpaeDiagCov {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    (vpaeDiagCov σ).PosSemidef := by
  rw [vpaeDiagCov, posSemidef_diagonal_iff]
  exact hσ

/-- Positive definiteness of `vpaeDiagCov σ` when `0 < σ i` for all `i`. -/
theorem posDef_vpaeDiagCov {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) :
    (vpaeDiagCov σ).PosDef := by
  rw [vpaeDiagCov, posDef_diagonal_iff]
  exact hσ

/-- VPAE Gaussian latent reparameterization `z_i = \mu_i + \sqrt{\sigma_i} \xi_i` with
nonnegative variance parameters `σ : Fin d → ℝ≥0`. -/
noncomputable def vpaeReparam {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0) (ξ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ μ i + Real.sqrt (σ i : ℝ) * ξ i

theorem vpaeReparam_def {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0) (ξ : Fin d → ℝ) :
    vpaeReparam μ σ ξ = fun i ↦ μ i + Real.sqrt (σ i : ℝ) * ξ i :=
  rfl

@[simp, grind =]
theorem vpaeReparam_apply {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0) (ξ : Fin d → ℝ) (i : Fin d) :
    vpaeReparam μ σ ξ i = μ i + Real.sqrt (σ i : ℝ) * ξ i :=
  rfl

/-- Random-vector VPAE reparameterization `Z(ω) = μ + diag(√σ) ξ(ω)` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vpaeReparamRV {Ω : Type*} {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (vpaeReparam μ σ (ξ ω).ofLp)

private lemma vpaeReparamRV_eq_add_diag {Ω : Type*} {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    vpaeReparamRV μ σ ξ ω =
      toLp 2 μ + (Matrix.diagonal (fun i : Fin d ↦ Real.sqrt (σ i : ℝ))).toEuclideanLin (ξ ω) := by
  ext i
  simp [vpaeReparamRV, vpaeReparam_apply, toLpLin_apply, mulVec_diagonal]

/-- Square-integrability of `vpaeReparamRV μ σ ξ` from square-integrability of `ξ` on a finite
measure space. -/
theorem memLp_vpaeReparamRV {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω} [IsFiniteMeasure μm]
    {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : MemLp ξ 2 μm) :
    MemLp (vpaeReparamRV μ σ ξ) 2 μm := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i : Fin d ↦ Real.sqrt (σ i : ℝ))
  have hlin : (fun ω ↦ toLp 2 μ + D.toEuclideanLin (ξ ω)) = vpaeReparamRV μ σ ξ :=
    funext fun ω ↦ (vpaeReparamRV_eq_add_diag μ σ ξ ω).symm
  rw [← hlin]
  exact (memLp_const (toLp 2 μ)).add (D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hξ)

/-- **Mean of VPAE Gaussian reparameterization**: if `ξ` is square-integrable with `𝔼[ξ] = 0` on
a probability space, then `𝔼[vpaeReparamRV μ σ ξ] = toLp 2 μ`. -/
theorem integral_vpaeReparamRV {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : MemLp ξ 2 μm) (hξ0 : ∫ ω, ξ ω ∂μm = 0) :
    ∫ ω, vpaeReparamRV μ σ ξ ω ∂μm = toLp 2 μ := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (σ i : ℝ)
  have hpt : (fun ω ↦ vpaeReparamRV μ σ ξ ω) = fun ω ↦ toLp 2 μ + D.toEuclideanLin (ξ ω) :=
    funext fun ω ↦ vpaeReparamRV_eq_add_diag μ σ ξ ω
  have hDInt : Integrable (fun ω ↦ D.toEuclideanLin (ξ ω)) μm :=
    (D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hξ).integrable one_le_two
  have hDmean : ∫ ω, D.toEuclideanLin (ξ ω) ∂μm = 0 := by
    change ∫ ω, D.toEuclideanLin.toContinuousLinearMap (ξ ω) ∂μm = 0
    rw [D.toEuclideanLin.toContinuousLinearMap.integral_comp_comm (hξ.integrable one_le_two), hξ0]
    simp
  rw [hpt, integral_add (integrable_const _) hDInt, integral_const, probReal_univ, one_smul,
    hDmean, add_zero]

/-- **Covariance matrix of VPAE Gaussian reparameterization**: if `ξ` satisfies
`secondMomentMatrix μm ξ = 1`, then the centered second-moment matrix of `vpaeReparamRV μ σ ξ`
equals `vpaeDiagCov (fun i ↦ (σ i : ℝ))`. -/
theorem secondMomentMatrix_vpaeReparamRV_sub {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hCovξ : secondMomentMatrix μm ξ = 1) :
    secondMomentMatrix μm (fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ) =
      vpaeDiagCov (fun i ↦ (σ i : ℝ)) := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (σ i : ℝ)
  have hpt : (fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ) = fun ω ↦ D.toEuclideanLin (ξ ω) := by
    funext ω; rw [vpaeReparamRV_eq_add_diag]; simp [D]
  rw [hpt]
  ext i j
  simp only [secondMomentMatrix_apply, vpaeDiagCov, Matrix.diagonal_apply, D, toLpLin_apply,
    mulVec_diagonal]
  have hmul :
      (∫ ω, (Real.sqrt (σ i : ℝ) * ξ ω i) * (Real.sqrt (σ j : ℝ) * ξ ω j) ∂μm) =
        Real.sqrt (σ i : ℝ) * Real.sqrt (σ j : ℝ) * ∫ ω, ξ ω i * ξ ω j ∂μm := by
    rw [show (fun ω ↦ (Real.sqrt (σ i : ℝ) * ξ ω i) * (Real.sqrt (σ j : ℝ) * ξ ω j)) =
        fun ω ↦ (Real.sqrt (σ i : ℝ) * Real.sqrt (σ j : ℝ)) * (ξ ω i * ξ ω j) from
      funext fun ω ↦ by ring]
    exact integral_const_mul _ _
  rw [hmul]
  have hij : (∫ ω, ξ ω i * ξ ω j ∂μm) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simpa [secondMomentMatrix_apply] using congrFun (congrFun hCovξ i) j
  rw [hij]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte]
    exact Real.mul_self_sqrt (σ i).2
  · simp [h]

/-- **Pushforward covariance law for VPAE reparameterization (`TauCeti.covMatrix`)**: if `ξ` is
centered (`∫ ω, ξ ω ∂μm = 0`) with identity second-moment matrix on a probability space, then
`TauCeti.covMatrix (μm.map (vpaeReparamRV μ σ ξ)) = vpaeDiagCov (fun i ↦ (σ i : ℝ))`. -/
theorem covMatrix_map_vpaeReparamRV {Ω : Type*} [MeasurableSpace Ω] {μm : Measure Ω}
    [IsProbabilityMeasure μm] {d : ℕ} (μ : Fin d → ℝ) (σ : Fin d → ℝ≥0)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : MemLp ξ 2 μm) (hξ0 : ∫ ω, ξ ω ∂μm = 0)
    (hCovξ : secondMomentMatrix μm ξ = 1) :
    TauCeti.covMatrix (μm.map (vpaeReparamRV μ σ ξ)) = vpaeDiagCov (fun i ↦ (σ i : ℝ)) := by
  have hZ : MemLp (vpaeReparamRV μ σ ξ) 2 μm := memLp_vpaeReparamRV μ σ hξ
  have hmean : ∫ ω, vpaeReparamRV μ σ ξ ω ∂μm = toLp 2 μ :=
    integral_vpaeReparamRV μ σ hξ hξ0
  have hcentered :
      secondMomentMatrix μm (fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ) =
        TauCeti.covMatrix (μm.map (vpaeReparamRV μ σ ξ)) := by
    have hc := secondMomentMatrix_eq_covMatrix_add_outer
      (X := fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ) (hZ.sub (memLp_const (toLp 2 μ)))
    have hmean0 : ∫ ω, (vpaeReparamRV μ σ ξ ω - toLp 2 μ) ∂μm = 0 := by
      rw [integral_sub (hZ.integrable one_le_two) (integrable_const _), hmean, integral_const,
        probReal_univ, one_smul, sub_self]
    rw [hmean0] at hc
    simp only [ofLp_zero, Matrix.vecMulVec_zero, add_zero] at hc
    have hcov_map :
        TauCeti.covMatrix (μm.map (fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ)) =
          TauCeti.covMatrix (μm.map (vpaeReparamRV μ σ ξ)) := by
      rw [← crossCovMatrix_self_eq_covMatrix_map
          (X := fun ω ↦ vpaeReparamRV μ σ ξ ω - toLp 2 μ)
          (hZ.sub (memLp_const (toLp 2 μ))).aestronglyMeasurable.aemeasurable,
        ← crossCovMatrix_self_eq_covMatrix_map hZ.aestronglyMeasurable.aemeasurable]
      ext i j
      simp only [crossCovMatrix_apply]
      have hi : (fun ω ↦ (vpaeReparamRV μ σ ξ ω - toLp 2 μ) i) =
          fun ω ↦ vpaeReparamRV μ σ ξ ω i - μ i := funext fun ω ↦ by simp
      have hj : (fun ω ↦ (vpaeReparamRV μ σ ξ ω - toLp 2 μ) j) =
          fun ω ↦ vpaeReparamRV μ σ ξ ω j - μ j := funext fun ω ↦ by simp
      have hZi : Integrable (fun ω ↦ (vpaeReparamRV μ σ ξ ω).ofLp i) μm := by
        have hmem := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ
        simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hmem.integrable one_le_two
      have hZj : Integrable (fun ω ↦ (vpaeReparamRV μ σ ξ ω).ofLp j) μm := by
        have hmem := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hZ
        simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hmem.integrable one_le_two
      rw [hi, hj]
      exact (covariance_sub_const_right (X := fun ω ↦ (vpaeReparamRV μ σ ξ ω).ofLp i - μ i)
        hZj (μ j)).trans (covariance_sub_const_left hZi (μ i))
    rwa [hcov_map] at hc
  rw [← hcentered, secondMomentMatrix_vpaeReparamRV_sub μ σ hCovξ]

end ResNetAndVPAE

/-! ### 2. Model-Based LSI and `NeuralNetwork.ANN` Instantiation -/

section ModelBasedLSIAndANN

/-- Variational Model-Based Latent Space Inference (M-LSI):
`\hat{z}_x \in \arg\min_{z_x} ‖(P \circ A \circ d_x)(z_x) - y_{\rm sub}‖`
with QoI reconstruction `\hat{x} = d_x(\hat{z}_x)`. -/
def IsModelBasedLSIMin {X Y Ysub ZX : Type*} [NormedAddCommGroup Ysub]
    (A : X → Y) (P : Y → Ysub) (dx : ZX → X) (ySub : Ysub) (zHat : ZX) : Prop :=
  ∀ zx : ZX, ‖P (A (dx zHat)) - ySub‖ ≤ ‖P (A (dx zx)) - ySub‖

theorem isModelBasedLSIMin_iff {X Y Ysub ZX : Type*} [NormedAddCommGroup Ysub]
    (A : X → Y) (P : Y → Ysub) (dx : ZX → X) (ySub : Ysub) (zHat : ZX) :
    IsModelBasedLSIMin A P dx ySub zHat ↔
      ∀ zx : ZX, ‖P (A (dx zHat)) - ySub‖ ≤ ‖P (A (dx zx)) - ySub‖ :=
  Iff.rfl

/-- Minimizing the norm in `\label{eq:mslsi}` is equivalent to minimizing the squared norm. -/
theorem isModelBasedLSIMin_iff_sq {X Y Ysub ZX : Type*} [NormedAddCommGroup Ysub]
    (A : X → Y) (P : Y → Ysub) (dx : ZX → X) (ySub : Ysub) (zHat : ZX) :
    IsModelBasedLSIMin A P dx ySub zHat ↔
      ∀ zx : ZX, ‖P (A (dx zHat)) - ySub‖ ^ 2 ≤ ‖P (A (dx zx)) - ySub‖ ^ 2 :=
  forall_congr' fun _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- **Projected residual stability bound for Model-Based LSI.**
If `P` is `L_P`-Lipschitz (`0 ≤ L_P`), `A` is `L_A`-Lipschitz (`0 ≤ L_A`), `y = A x + ε`,
`‖(d_x ∘ e_x)(x) - x‖ ≤ ε_x`, and `zHat` solves M-LSI (`IsModelBasedLSIMin A P dx (P y) zHat`),
then `‖P(A(d_x(zHat))) - P(y)‖ ≤ L_P * (L_A * ε_x + ‖ε‖)`. -/
theorem modelBasedLSI_proj_res_bound {X Y Ysub ZX : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Ysub]
    (A : X → Y) (P : Y → Ysub) (ex : X → ZX) (dx : ZX → X)
    {LP LA εx : ℝ} (hLP : 0 ≤ LP) (hP : ∀ w₁ w₂ : Y, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂ : X, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    (hAutoX : ∀ t : X, ‖(dx ∘ ex) t - t‖ ≤ εx)
    {x : X} {y ε : Y} (hy : y = A x + ε)
    {zHat : ZX} (hzHat : IsModelBasedLSIMin A P dx (P y) zHat) :
    ‖P (A (dx zHat)) - P y‖ ≤ LP * (LA * εx + ‖ε‖) := by
  have hdiff : A ((dx ∘ ex) x) - y = (A ((dx ∘ ex) x) - A x) - ε := by
    rw [hy]
    abel
  calc ‖P (A (dx zHat)) - P y‖
      ≤ ‖P (A (dx (ex x))) - P y‖ := hzHat (ex x)
    _ ≤ LP * ‖A ((dx ∘ ex) x) - y‖ := hP (A ((dx ∘ ex) x)) y
    _ = LP * ‖(A ((dx ∘ ex) x) - A x) - ε‖ := by rw [hdiff]
    _ ≤ LP * (‖A ((dx ∘ ex) x) - A x‖ + ‖ε‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hLP
    _ ≤ LP * (LA * ‖(dx ∘ ex) x - x‖ + ‖ε‖) := by
        gcongr
        exact hA _ _
    _ ≤ LP * (LA * εx + ‖ε‖) := by
        gcongr
        exact hAutoX x

/-- Construct a `PairedAutoencoder` from six feedforward `NeuralNetwork.ANN` architectures
with scalar activation `act : ℝ → ℝ` on Euclidean spaces `ℝ^{nx}, ℝ^{ny}, ℝ^{lx}, ℝ^{ly}`. -/
def annPairedAutoencoder {nx ny lx ly : ℕ} (act : ℝ → ℝ)
    (φEx φDx φEy φDy φMTo φMFrom : ANN)
    (hExIn : φEx.inDim = nx) (hExOut : φEx.outDim = lx)
    (hDxIn : φDx.inDim = lx) (hDxOut : φDx.outDim = nx)
    (hEyIn : φEy.inDim = ny) (hEyOut : φEy.outDim = ly)
    (hDyIn : φDy.inDim = ly) (hDyOut : φDy.outDim = ny)
    (hToIn : φMTo.inDim = lx) (hToOut : φMTo.outDim = ly)
    (hFromIn : φMFrom.inDim = ly) (hFromOut : φMFrom.outDim = lx) :
    PairedAutoencoder
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin ny))
      (EuclideanSpace ℝ (Fin lx)) (EuclideanSpace ℝ (Fin ly)) where
  ex v := WithLp.toLp 2 (φEx.realizeAt act hExIn hExOut v.ofLp)
  dx v := WithLp.toLp 2 (φDx.realizeAt act hDxIn hDxOut v.ofLp)
  ey v := WithLp.toLp 2 (φEy.realizeAt act hEyIn hEyOut v.ofLp)
  dy v := WithLp.toLp 2 (φDy.realizeAt act hDyIn hDyOut v.ofLp)
  mTo v := WithLp.toLp 2 (φMTo.realizeAt act hToIn hToOut v.ofLp)
  mFrom v := WithLp.toLp 2 (φMFrom.realizeAt act hFromIn hFromOut v.ofLp)

private lemma continuous_realizeAtEuclid (φ : ANN) {act : ℝ → ℝ} (hact : Continuous act)
    {m n : ℕ} (hin : φ.inDim = m) (hout : φ.outDim = n) :
    Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦
      (WithLp.toLp 2 (φ.realizeAt act hin hout v.ofLp) : EuclideanSpace ℝ (Fin n))) :=
  (PiLp.continuous_toLp 2 _).comp
    ((φ.continuous_realizeAt hact hin hout).comp (PiLp.continuous_ofLp 2 _))

/-- Continuity of the end-to-end inverse surrogate `pairInverse = d_x ∘ m^← ∘ e_y` and forward
surrogate `pairForward = d_y ∘ m^→ ∘ e_x` for any `ANN`-realized paired autoencoder with continuous
activation `act` (such as `NeuralNetwork.relu`). -/
theorem continuous_annPairedAutoencoder_surrogates {nx ny lx ly : ℕ}
    {act : ℝ → ℝ} (hact : Continuous act)
    (φEx φDx φEy φDy φMTo φMFrom : ANN)
    (hExIn : φEx.inDim = nx) (hExOut : φEx.outDim = lx)
    (hDxIn : φDx.inDim = lx) (hDxOut : φDx.outDim = nx)
    (hEyIn : φEy.inDim = ny) (hEyOut : φEy.outDim = ly)
    (hDyIn : φDy.inDim = ly) (hDyOut : φDy.outDim = ny)
    (hToIn : φMTo.inDim = lx) (hToOut : φMTo.outDim = ly)
    (hFromIn : φMFrom.inDim = ly) (hFromOut : φMFrom.outDim = lx) :
    let ae := annPairedAutoencoder act φEx φDx φEy φDy φMTo φMFrom
      hExIn hExOut hDxIn hDxOut hEyIn hEyOut hDyIn hDyOut hToIn hToOut hFromIn hFromOut
    Continuous ae.pairInverse ∧ Continuous ae.pairForward := by
  intro ae
  refine ⟨?_, ?_⟩
  · exact (continuous_realizeAtEuclid φDx hact hDxIn hDxOut).comp
      ((continuous_realizeAtEuclid φMFrom hact hFromIn hFromOut).comp
        (continuous_realizeAtEuclid φEy hact hEyIn hEyOut))
  · exact (continuous_realizeAtEuclid φDy hact hDyIn hDyOut).comp
      ((continuous_realizeAtEuclid φMTo hact hToIn hToOut).comp
        (continuous_realizeAtEuclid φEx hact hExIn hExOut))

private lemma realizeAt_idRelu₁
    {hin : ANN.idRelu₁.inDim = 1} {hout : ANN.idRelu₁.outDim = 1} (u : Fin 1 → ℝ) :
    ANN.idRelu₁.realizeAt relu hin hout u = u := by
  ext i
  simp [ANN.realizeAt_apply]

private lemma realizeAt_affineANN_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    {hin : (ANN.affineANN W 0).inDim = n} {hout : (ANN.affineANN W 0).outDim = m}
    (v : Fin n → ℝ) :
    (ANN.affineANN W 0).realizeAt relu hin hout v = W *ᵥ v := by
  ext i
  simp [ANN.realizeAt_apply]

private lemma realizeAt_ex (W : Matrix (Fin 1) (Fin 2) ℝ)
    {hin : (ANN.idRelu₁.comp (ANN.affineANN W 0) rfl).inDim = 2}
    {hout : (ANN.idRelu₁.comp (ANN.affineANN W 0) rfl).outDim = 1}
    (v : Fin 2 → ℝ) :
    (ANN.idRelu₁.comp (ANN.affineANN W 0) rfl).realizeAt relu hin hout v = W *ᵥ v :=
  (ANN.realizeAt_comp ANN.idRelu₁ (ANN.affineANN W 0) rfl relu
    hin (ANN.outDim_affineANN W 0) ANN.inDim_idRelu₁ hout v).trans
    ((realizeAt_idRelu₁ _).trans (realizeAt_affineANN_zero W v))

private lemma realizeAt_dx (W : Matrix (Fin 2) (Fin 1) ℝ)
    {hin : ((ANN.affineANN W 0).comp ANN.idRelu₁ rfl).inDim = 1}
    {hout : ((ANN.affineANN W 0).comp ANN.idRelu₁ rfl).outDim = 2}
    (v : Fin 1 → ℝ) :
    ((ANN.affineANN W 0).comp ANN.idRelu₁ rfl).realizeAt relu hin hout v = W *ᵥ v :=
  (ANN.realizeAt_comp (ANN.affineANN W 0) ANN.idRelu₁ rfl relu
    hin ANN.outDim_idRelu₁ (ANN.inDim_affineANN W 0) hout v).trans
    ((realizeAt_affineANN_zero W _).trans (congrArg (W *ᵥ ·) (realizeAt_idRelu₁ v)))

/-- **Concrete ReLU `ANN` paired autoencoder witness.**
Constructs six positive-dimension feedforward `NeuralNetwork.ANN` networks with `relu`
activation (`ℝ² → ℝ¹` encoders and `ℝ¹ → ℝ²` decoders) realizing a continuous paired autoencoder
with zero reconstruction and zero cross-domain surrogate error on `x = (3, 0)` and `y = (6, 0)`. -/
theorem exists_relu_ann_pairedAutoencoder :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (x y : EuclideanSpace ℝ (Fin 2)),
      Continuous ae.pairInverse ∧ Continuous ae.pairForward ∧
      x ≠ 0 ∧ y ≠ 0 ∧
      pairSampleLoss ae x y = 0 := by
  let LEx : AffineLayer 2 1 := ⟨Matrix.of ![![1, 0]], 0⟩
  let LDx : AffineLayer 1 2 := ⟨Matrix.of ![![1], ![0]], 0⟩
  let LEy : AffineLayer 2 1 := ⟨Matrix.of ![![1, 0]], 0⟩
  let LDy : AffineLayer 1 2 := ⟨Matrix.of ![![1], ![0]], 0⟩
  let LMTo : AffineLayer 1 1 := ⟨Matrix.of ![![2]], 0⟩
  let LMFrom : AffineLayer 1 1 := ⟨Matrix.of ![![2⁻¹]], 0⟩
  let φEx := ANN.idRelu₁.comp (ANN.affineANN LEx.weight LEx.bias) rfl
  let φDx := (ANN.affineANN LDx.weight LDx.bias).comp ANN.idRelu₁ rfl
  let φEy := ANN.idRelu₁.comp (ANN.affineANN LEy.weight LEy.bias) rfl
  let φDy := (ANN.affineANN LDy.weight LDy.bias).comp ANN.idRelu₁ rfl
  let φMTo := ANN.affineANN LMTo.weight LMTo.bias
  let φMFrom := ANN.affineANN LMFrom.weight LMFrom.bias
  let ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    annPairedAutoencoder relu φEx φDx φEy φDy φMTo φMFrom
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
  obtain ⟨hInvCont, hFwdCont⟩ := continuous_annPairedAutoencoder_surrogates continuous_relu
    φEx φDx φEy φDy φMTo φMFrom rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
  have hy0 : y ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [y] at h0
  have hex (hin : φEx.inDim = 2) (hout : φEx.outDim = 1) (v : Fin 2 → ℝ) :
      φEx.realizeAt relu hin hout v = LEx.weight *ᵥ v :=
    realizeAt_ex LEx.weight v
  have hdx (hin : φDx.inDim = 1) (hout : φDx.outDim = 2) (v : Fin 1 → ℝ) :
      φDx.realizeAt relu hin hout v = LDx.weight *ᵥ v :=
    realizeAt_dx LDx.weight v
  have hey (hin : φEy.inDim = 2) (hout : φEy.outDim = 1) (v : Fin 2 → ℝ) :
      φEy.realizeAt relu hin hout v = LEy.weight *ᵥ v :=
    realizeAt_ex LEy.weight v
  have hdy (hin : φDy.inDim = 1) (hout : φDy.outDim = 2) (v : Fin 1 → ℝ) :
      φDy.realizeAt relu hin hout v = LDy.weight *ᵥ v :=
    realizeAt_dx LDy.weight v
  have hmto (hin : φMTo.inDim = 1) (hout : φMTo.outDim = 1) (v : Fin 1 → ℝ) :
      φMTo.realizeAt relu hin hout v = LMTo.weight *ᵥ v :=
    realizeAt_affineANN_zero LMTo.weight v
  have hmf (hin : φMFrom.inDim = 1) (hout : φMFrom.outDim = 1) (v : Fin 1 → ℝ) :
      φMFrom.realizeAt relu hin hout v = LMFrom.weight *ᵥ v :=
    realizeAt_affineANN_zero LMFrom.weight v
  have hax : ae.ax x = x := by
    refine WithLp.ofLp_injective 2 ((hdx rfl rfl _).trans
      ((congrArg (LDx.weight *ᵥ ·) (hex rfl rfl _)).trans ?_))
    ext i
    fin_cases i <;> simp [LEx, LDx, x, Matrix.mulVec, dotProduct]
  have hay : ae.ay y = y := by
    refine WithLp.ofLp_injective 2 ((hdy rfl rfl _).trans
      ((congrArg (LDy.weight *ᵥ ·) (hey rfl rfl _)).trans ?_))
    ext i
    fin_cases i <;> simp [LEy, LDy, y, Matrix.mulVec, dotProduct]
  have hinv : ae.pairInverse y = x := by
    refine WithLp.ofLp_injective 2 ((hdx rfl rfl _).trans
      ((congrArg (LDx.weight *ᵥ ·)
        ((hmf rfl rfl _).trans (congrArg (LMFrom.weight *ᵥ ·) (hey rfl rfl _)))).trans ?_))
    ext i
    fin_cases i
    · simp [LEy, LMFrom, LDx, y, x, Matrix.mulVec, dotProduct]
      norm_num
    · simp [LEy, LMFrom, LDx, y, x, Matrix.mulVec, dotProduct]
  have hfwd : ae.pairForward x = y := by
    refine WithLp.ofLp_injective 2 ((hdy rfl rfl _).trans
      ((congrArg (LDy.weight *ᵥ ·)
        ((hmto rfl rfl _).trans (congrArg (LMTo.weight *ᵥ ·) (hex rfl rfl _)))).trans ?_))
    ext i
    fin_cases i
    · simp [LEx, LMTo, LDy, x, y, Matrix.mulVec, dotProduct]
      norm_num
    · simp [LEx, LMTo, LDy, x, y, Matrix.mulVec, dotProduct]
  have hloss : pairSampleLoss ae x y = 0 :=
    (pairSampleLoss_eq_zero_iff ae x y).mpr ⟨hax, hay, hinv, hfwd⟩
  exact ⟨ae, x, y, hInvCont, hFwdCont, hx0, hy0, hloss⟩

end ModelBasedLSIAndANN

end Papers.arxiv_2601_11397
