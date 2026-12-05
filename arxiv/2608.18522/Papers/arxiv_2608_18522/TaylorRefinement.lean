module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2608_18522.ChannelModel
public import Papers.arxiv_2608_18522.Defs
public import Papers.arxiv_2608_18522.Identifiability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# GCNO Architecture Parameters, Taylor Approximation Bounds, and Unsupervised Training

Formalization of the GCNO layerwise parameter accounting, bounded half-cell Taylor direction
refinement, unrefined grid projection error, first-order Taylor approximation remainder bounds,
smooth softmax candidate selection, and unsupervised training objective from `arXiv:2608.18522v1`
under standard Lean axioms:

1. **Architecture Pairing & Parameter Accounting**: real-complex channel pairing
   `pairComplexChannels` / `unpairComplexChannels`, `complexChannelPairingEquiv`, layerwise counts,
   exact breakdown `gcnoTotalParams = 95253`, dimension independence in `(N_r, N_t)`, and strict
   comparisons `gcnoTotalParams_lt_baselines` against all eight neural feedback baselines.
2. **Bounded Taylor Offsets & First-Order Atoms**: `asuGridSpacing`, `boundedOffset`,
   `refinedGridCoords`, `taylorAtom`, `taylorGridAtom`, `exactDeploymentAtom`, and directional
   derivative identity `hasDerivAt_exactDeploymentAtom_line`.
3. **Unrefined Grid Error & Quadratic Taylor Remainder Bounds**: closed-form `gridProjectionError`
   ($\epsilon_{\mathrm{grid}} = 1 - |\kappa_{N_r}(\delta_r)|^2 |\kappa_{N_t}(\delta_t)|^2$),
   orthogonal decomposition `frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom`, optimality
   `isMinOn_gridProjectionError` and uniqueness `existsUnique_isMinOn_gridProjectionError`, plus
   explicit and `IsBigO` Taylor bounds `channelScale_exactDeploymentAtom_sub_taylorAtom_le`
   and `frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom_le`.
4. **Soft Candidate Selection & Training Objective**: `softmaxWeights`, `softCandidateCenter` with
   interval bounds, `softPathCount`, `realSigmoid`, `scoreMapPenalty`, `offsetPenalty`,
   `duplicateAtomPenalty`, `channelNMSE`, `gcnoSampleLoss`, and `gcnoTrainingLoss`.

## Main declarations

- `complexChannelPairingEquiv`, `gcnoParamBreakdown_eq`, `gcnoTotalParams_eq`,
  `gcnoArchParamCount_asu`, `gcnoTotalParams_lt_baselines`.
- `asuGridSpacing`, `boundedOffset`, `refinedGridCoords`, `taylorAtom`, `exactDeploymentAtom`,
  `hasDerivAt_exactDeploymentAtom_line`.
- `gridProjectionError`, `frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom`,
  `isMinOn_gridProjectionError`, `existsUnique_isMinOn_gridProjectionError`,
  `channelScale_exactDeploymentAtom_sub_taylorAtom_le`,
  `frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom_le`,
  `isBigO_channelScale_exactDeploymentAtom_sub_taylorAtom`,
  `isBigO_frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom`.
- `softmaxWeights`, `softCandidateCenter`, `softPathCount`, `scoreMapPenalty`, `offsetPenalty`,
  `duplicateAtomPenalty`, `channelNMSE`, `gcnoSampleLoss`, `gcnoTrainingLoss`.

## Source correspondence

Formalizes Sections 3.3–3.4 and Appendices B.4–B.6, C.1 of `arXiv:2608.18522v1`:
- `Sections/Methodology.tex` (Sections 3.3–3.4, lines 148–260): `refinedGridCoords`, `taylorAtom`,
  `taylorGridAtom`, `exactDeploymentAtom`, `softPathCount`, `channelNMSE`, `gcnoTrainingLoss`.
- `Sections/Appendix_B.tex` (Appendices B.4–B.6, lines 568–615, 762–1053, Table 5
  `\label{tab:app_parameter_count}`): `gridProjectionError`, `isMinOn_gridProjectionError`,
  `channelScale_exactDeploymentAtom_sub_taylorAtom_le`, `pairComplexChannels`, `gcnoTotalParams`,
  `boundedOffset`, `softmaxWeights`, `softCandidateCenter`, `gcnoSampleLoss`.
- `Sections/Appendix_C.tex` (Table 6, lines 45–85): `gcnoTotalParams_lt_baselines`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_18522

/-! ### 1. Complex-Real Channel Pairing and Layerwise Parameter Accounting -/

/-- Pairs `2 * C` real spatial feature maps into `C` complex spatial feature maps by taking the
first `C` channels as real parts and the remaining `C` channels as imaginary parts. -/
def pairComplexChannels {M N : Type*} {C : ℕ}
    (X : Fin (2 * C) → Matrix M N ℝ) : Fin C → Matrix M N ℂ :=
  fun c i j ↦ ⟨X ⟨c.1, by omega⟩ i j, X ⟨C + c.1, by omega⟩ i j⟩

/-- Definitional equation for `pairComplexChannels`. -/
theorem pairComplexChannels_def {M N : Type*} {C : ℕ} (X : Fin (2 * C) → Matrix M N ℝ) :
    pairComplexChannels X =
      fun (c : Fin C) i j ↦ ⟨X ⟨c.1, by omega⟩ i j, X ⟨C + c.1, by omega⟩ i j⟩ := by rfl

@[simp, grind =]
theorem pairComplexChannels_apply {M N : Type*} {C : ℕ}
    (X : Fin (2 * C) → Matrix M N ℝ) (c : Fin C) (i : M) (j : N) :
    pairComplexChannels X c i j = ⟨X ⟨c.1, by omega⟩ i j, X ⟨C + c.1, by omega⟩ i j⟩ := by rfl

/-- Unpairs `C` complex spatial feature maps into `2 * C` real spatial feature maps, stacking the
real parts followed by the imaginary parts. -/
def unpairComplexChannels {M N : Type*} {C : ℕ}
    (Z : Fin C → Matrix M N ℂ) : Fin (2 * C) → Matrix M N ℝ :=
  fun p i j ↦ if hp : p.1 < C then (Z ⟨p.1, hp⟩ i j).re else (Z ⟨p.1 - C, by omega⟩ i j).im

/-- Definitional equation for `unpairComplexChannels`. -/
theorem unpairComplexChannels_def {M N : Type*} {C : ℕ} (Z : Fin C → Matrix M N ℂ) :
    unpairComplexChannels Z = fun (p : Fin (2 * C)) i j ↦
      if hp : p.1 < C then (Z ⟨p.1, hp⟩ i j).re else (Z ⟨p.1 - C, by omega⟩ i j).im := by rfl

@[simp, grind =]
theorem unpairComplexChannels_apply_lt {M N : Type*} {C : ℕ}
    (Z : Fin C → Matrix M N ℂ) (c : Fin C) (i : M) (j : N) :
    unpairComplexChannels Z ⟨c.1, by omega⟩ i j = (Z c i j).re := by
  rw [unpairComplexChannels_def]; simp only [c.2, ↓reduceDIte]

@[simp, grind =]
theorem unpairComplexChannels_apply_ge {M N : Type*} {C : ℕ}
    (Z : Fin C → Matrix M N ℂ) (c : Fin C) (i : M) (j : N) :
    unpairComplexChannels Z ⟨C + c.1, by omega⟩ i j = (Z c i j).im := by
  rw [unpairComplexChannels_def]; dsimp only
  split_ifs with hp
  · exact absurd hp (by omega)
  · exact congrArg (fun k ↦ (Z k i j).im) (Fin.ext (by dsimp only; omega))

/-- Pairing after unpairing recovers the original `C` complex feature maps identically. -/
@[simp]
theorem pairComplexChannels_unpairComplexChannels {M N : Type*} {C : ℕ}
    (Z : Fin C → Matrix M N ℂ) :
    pairComplexChannels (unpairComplexChannels Z) = Z := by
  ext c i j; apply Complex.ext
  · simp [pairComplexChannels_apply, unpairComplexChannels_apply_lt]
  · simp [pairComplexChannels_apply, unpairComplexChannels_apply_ge]

/-- Unpairing after pairing recovers the original `2 * C` real feature maps identically. -/
@[simp]
theorem unpairComplexChannels_pairComplexChannels {M N : Type*} {C : ℕ}
    (X : Fin (2 * C) → Matrix M N ℝ) :
    unpairComplexChannels (pairComplexChannels X) = X := by
  ext p i j
  by_cases hp : p.1 < C
  · have hlt := unpairComplexChannels_apply_lt (pairComplexChannels X) ⟨p.1, hp⟩ i j
    rw [show (⟨p.1, by omega⟩ : Fin (2 * C)) = p from Fin.ext rfl] at hlt
    rw [hlt, pairComplexChannels_apply]
  · have hge := unpairComplexChannels_apply_ge (pairComplexChannels X) ⟨p.1 - C, by omega⟩ i j
    have hp_eq : (⟨C + (p.1 - C), by omega⟩ : Fin (2 * C)) = p := Fin.ext (by dsimp only; omega)
    rw [hp_eq] at hge; rw [hge, pairComplexChannels_apply, hp_eq]

/-- Real linear equivalence between `2 * C` real feature maps and `C` complex feature maps. -/
def complexChannelPairingEquiv (M N : Type*) (C : ℕ) :
    (Fin (2 * C) → Matrix M N ℝ) ≃ₗ[ℝ] (Fin C → Matrix M N ℂ) where
  toFun := pairComplexChannels
  invFun := unpairComplexChannels
  left_inv := unpairComplexChannels_pairComplexChannels
  right_inv := pairComplexChannels_unpairComplexChannels
  map_add' X Y := by ext c i j; apply Complex.ext <;> simp [pairComplexChannels_apply]
  map_smul' r X := by ext c i j; apply Complex.ext <;> simp [pairComplexChannels_apply]

@[simp, grind =]
theorem complexChannelPairingEquiv_apply {M N : Type*} {C : ℕ}
    (X : Fin (2 * C) → Matrix M N ℝ) :
    complexChannelPairingEquiv M N C X = pairComplexChannels X := by rfl

@[simp, grind =]
theorem complexChannelPairingEquiv_symm_apply {M N : Type*} {C : ℕ}
    (Z : Fin C → Matrix M N ℂ) :
    (complexChannelPairingEquiv M N C).symm Z = unpairComplexChannels Z := by rfl

/-- Real scalar parameter count of a 2D convolution layer (`k × k`, `C_in → C_out`). -/
def conv2dParamCount (k C_in C_out : ℕ) (hasBias : Bool) : ℕ :=
  k * k * C_in * C_out + if hasBias then C_out else 0

/-- Definitional equation for `conv2dParamCount`. -/
theorem conv2dParamCount_def (k C_in C_out : ℕ) (hasBias : Bool) :
    conv2dParamCount k C_in C_out hasBias =
      k * k * C_in * C_out + if hasBias then C_out else 0 := by rfl

/-- Real scalar parameter count of a depthwise 2D convolution layer (`k × k`, `C` channels). -/
def dwConv2dParamCount (k C : ℕ) (hasBias : Bool) : ℕ :=
  k * k * C + if hasBias then C else 0

/-- Definitional equation for `dwConv2dParamCount`. -/
theorem dwConv2dParamCount_def (k C : ℕ) (hasBias : Bool) :
    dwConv2dParamCount k C hasBias = k * k * C + if hasBias then C else 0 := by rfl

/-- Real scalar parameter count in a bilateral Chebyshev spectral filtering core (`Q` degree). -/
def chebyshevCoreParamCount (C_in C_out Q : ℕ) : ℕ :=
  2 * C_in * C_out * (Q + 1) * (Q + 1)

/-- Definitional equation for `chebyshevCoreParamCount`. -/
theorem chebyshevCoreParamCount_def (C_in C_out Q : ℕ) :
    chebyshevCoreParamCount C_in C_out Q = 2 * C_in * C_out * (Q + 1) * (Q + 1) := by rfl

/-- Real parameter count of the `ℝ`-vector space of complex Chebyshev coefficient tensors
`Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ`, independent of array dimensions. -/
theorem finrank_chebyshevCoreTensor (C_in C_out Q : ℕ) :
    Module.finrank ℝ (Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ) =
      chebyshevCoreParamCount C_in C_out Q := by
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, chebyshevCoreParamCount_def]
  ring

/-- Real scalar parameters in one LocalGate local spatial refinement path on `C` complex maps. -/
def localGateLocalPathParamCount (C : ℕ) : ℕ :=
  dwConv2dParamCount 3 (2 * C) true + conv2dParamCount 1 (2 * C) (2 * C) true + 1

/-- Definitional equation for `localGateLocalPathParamCount`. -/
theorem localGateLocalPathParamCount_def (C : ℕ) :
    localGateLocalPathParamCount C =
      dwConv2dParamCount 3 (2 * C) true + conv2dParamCount 1 (2 * C) (2 * C) true + 1 := by rfl

/-- Real scalar parameters in one LocalGate channel-attention path (`C → C_mid → C` MLP). -/
def localGateChannelPathParamCount (C C_mid : ℕ) : ℕ :=
  (C * C_mid + C_mid) + (C_mid * C + C) + 1

/-- Definitional equation for `localGateChannelPathParamCount`. -/
theorem localGateChannelPathParamCount_def (C C_mid : ℕ) :
    localGateChannelPathParamCount C C_mid = (C * C_mid + C_mid) + (C_mid * C + C) + 1 := by rfl

/-- Number of real head input feature channels formed from `C` complex maps (`3 * C + 1`). -/
def headFeatureCount (C : ℕ) : ℕ := 3 * C + 1

/-- Definitional equation for `headFeatureCount`. -/
theorem headFeatureCount_def (C : ℕ) : headFeatureCount C = 3 * C + 1 := by rfl

/-- Real scalar parameters in the support and offset head (`C_in → C_mid → C_mid → C_out`). -/
def supportHeadParamCount (C_in C_mid C_out : ℕ) : ℕ :=
  conv2dParamCount 1 C_in C_mid true + dwConv2dParamCount 3 C_mid true +
    conv2dParamCount 1 C_mid C_out true

/-- Definitional equation for `supportHeadParamCount`. -/
theorem supportHeadParamCount_def (C_in C_mid C_out : ℕ) :
    supportHeadParamCount C_in C_mid C_out =
      conv2dParamCount 1 C_in C_mid true + dwConv2dParamCount 3 C_mid true +
        conv2dParamCount 1 C_mid C_out true := by rfl

/-- Trainable real scalar parameters in the GCNO channel stem (`2 → 96 → 48`). -/
def gcnoChannelStemParams : ℕ := conv2dParamCount 1 2 96 true + conv2dParamCount 1 96 48 true
/-- Trainable real scalar parameters in the GCNO evidence stem (`2 → 96 → 48`). -/
def gcnoEvidenceStemParams : ℕ := conv2dParamCount 1 2 96 true + conv2dParamCount 1 96 48 true
/-- Trainable real scalar parameters in the GCNO fusion stem (`98 → 96 → 48`). -/
def gcnoFusionStemParams : ℕ := conv2dParamCount 1 98 96 true + conv2dParamCount 1 96 48 true
/-- Trainable real scalar parameters in a single bilateral GCNO spectral layer (`24 → 24, Q=3`). -/
def gcnoLayerChebParams : ℕ := chebyshevCoreParamCount 24 24 3
/-- Trainable real scalar parameters across the three LocalGate local residual paths. -/
def gcnoThreeLocalPathsParams : ℕ := 3 * localGateLocalPathParamCount 24
/-- Trainable real scalar parameters across the three LocalGate channel attention gates. -/
def gcnoThreeChannelGatesParams : ℕ := 3 * localGateChannelPathParamCount 24 12
/-- Trainable real scalar parameters in the support and Taylor-offset head (`73 → 64 → 64 → 3`). -/
def gcnoHeadParams : ℕ := supportHeadParamCount 73 64 3

/-- Total trainable real scalar parameters in the reference GCNO architecture. -/
def gcnoTotalParams : ℕ :=
  gcnoChannelStemParams + gcnoEvidenceStemParams + gcnoFusionStemParams + 3 * gcnoLayerChebParams +
    gcnoThreeLocalPathsParams + gcnoThreeChannelGatesParams + gcnoHeadParams

/-- Definitional equation for `gcnoTotalParams`. -/
theorem gcnoTotalParams_def :
    gcnoTotalParams =
      gcnoChannelStemParams + gcnoEvidenceStemParams + gcnoFusionStemParams +
        3 * gcnoLayerChebParams + gcnoThreeLocalPathsParams + gcnoThreeChannelGatesParams +
        gcnoHeadParams := by rfl

/-- Exact layerwise and total parameter counts matching the reference GCNO breakdown. -/
theorem gcnoParamBreakdown_eq :
    gcnoChannelStemParams = 4944 ∧ gcnoEvidenceStemParams = 4944 ∧
      gcnoFusionStemParams = 14160 ∧ gcnoLayerChebParams = 18432 ∧
      gcnoThreeLocalPathsParams = 8499 ∧ gcnoThreeChannelGatesParams = 1839 ∧
      gcnoHeadParams = 5571 ∧ gcnoTotalParams = 95253 := by
  norm_num [gcnoTotalParams, gcnoChannelStemParams, gcnoEvidenceStemParams, gcnoFusionStemParams,
    gcnoLayerChebParams, gcnoThreeLocalPathsParams, gcnoThreeChannelGatesParams, gcnoHeadParams,
    conv2dParamCount, dwConv2dParamCount, chebyshevCoreParamCount, localGateLocalPathParamCount,
    localGateChannelPathParamCount, supportHeadParamCount]

/-- Exact total parameter count `gcnoTotalParams = 95253`. -/
theorem gcnoTotalParams_eq : gcnoTotalParams = 95253 := by
  exact gcnoParamBreakdown_eq.2.2.2.2.2.2.2

/-- Parametric total trainable parameter count of the GCNO architecture as a function solely of
channel widths `(C_stem, C_state, C_gate, C_head)`, Chebyshev order `Q`, and layer depth `L`,
independent of antenna counts `(N_r, N_t)` and direction-grid dimensions `(R_r, R_t)`. -/
def gcnoArchParamCount (C_stem C_state C_gate C_head Q L : ℕ) : ℕ :=
  2 * (conv2dParamCount 1 2 C_stem true + conv2dParamCount 1 C_stem (2 * C_state) true) +
    (conv2dParamCount 1 (4 * C_state + 2) C_stem true +
      conv2dParamCount 1 C_stem (2 * C_state) true) +
    L * chebyshevCoreParamCount C_state C_state Q + L * localGateLocalPathParamCount C_state +
    L * localGateChannelPathParamCount C_state C_gate +
    supportHeadParamCount (headFeatureCount C_state) C_head 3

/-- Definitional equation for `gcnoArchParamCount`. -/
theorem gcnoArchParamCount_def (C_stem C_state C_gate C_head Q L : ℕ) :
    gcnoArchParamCount C_stem C_state C_gate C_head Q L =
      2 * (conv2dParamCount 1 2 C_stem true + conv2dParamCount 1 C_stem (2 * C_state) true) +
        (conv2dParamCount 1 (4 * C_state + 2) C_stem true +
          conv2dParamCount 1 C_stem (2 * C_state) true) +
        L * chebyshevCoreParamCount C_state C_state Q +
        L * localGateLocalPathParamCount C_state +
        L * localGateChannelPathParamCount C_state C_gate +
        supportHeadParamCount (headFeatureCount C_state) C_head 3 := by rfl

/-- Specializing `gcnoArchParamCount` to `(96, 24, 12, 64, 3, 3)` yields `gcnoTotalParams`. -/
theorem gcnoArchParamCount_asu : gcnoArchParamCount 96 24 12 64 3 3 = gcnoTotalParams := by
  norm_num [gcnoArchParamCount, headFeatureCount, gcnoTotalParams, gcnoChannelStemParams,
    gcnoEvidenceStemParams, gcnoFusionStemParams, gcnoLayerChebParams, gcnoThreeLocalPathsParams,
    gcnoThreeChannelGatesParams, gcnoHeadParams, conv2dParamCount, dwConv2dParamCount,
    chebyshevCoreParamCount, localGateLocalPathParamCount, localGateChannelPathParamCount,
    supportHeadParamCount]

/-- Trainable parameter count of the CsiNet baseline (`302,956`). -/
def csiNetParams : ℕ := 302956
/-- Trainable parameter count of the CRNet baseline (`450,150`). -/
def crNetParams : ℕ := 450150
/-- Trainable parameter count of the CLNet baseline (`449,270`). -/
def clNetParams : ℕ := 449270
/-- Trainable parameter count of the TransNet baseline (`1,026,224`). -/
def transNetParams : ℕ := 1026224
/-- Trainable parameter count of the MNet baseline (`445,200`). -/
def mNetParams : ℕ := 445200
/-- Trainable parameter count of the CSITransformer baseline (`563,520`). -/
def csiTransformerParams : ℕ := 563520
/-- Trainable parameter count of the StarCANet baseline (`459,688`). -/
def starCANetParams : ℕ := 459688
/-- Trainable parameter count of the SwinCFNet baseline (`10,956,544`). -/
def swinCFNetParams : ℕ := 10956544

/-- `gcnoTotalParams` (`95,253`) is strictly smaller than every one of the eight evaluated neural
feedback baselines (and under `100,000`, while SwinCFNet exceeds `10,000,000`). -/
theorem gcnoTotalParams_lt_baselines :
    gcnoTotalParams < csiNetParams ∧ gcnoTotalParams < crNetParams ∧
      gcnoTotalParams < clNetParams ∧ gcnoTotalParams < transNetParams ∧
      gcnoTotalParams < mNetParams ∧ gcnoTotalParams < csiTransformerParams ∧
      gcnoTotalParams < starCANetParams ∧ gcnoTotalParams < swinCFNetParams ∧
      gcnoTotalParams < 100000 ∧ 10000000 < swinCFNetParams := by
  rw [gcnoTotalParams_eq]
  norm_num [csiNetParams, crNetParams, clNetParams, transNetParams, mNetParams,
    csiTransformerParams, starCANetParams, swinCFNetParams]

/-! ### 2. Bounded Taylor Offset Maps and First-Order Atoms -/

/-- Uniform step size between adjacent grid points of `uniformGridAxis R uMax` when `2 ≤ R`. -/
theorem uniformGridAxis_succ_sub {R : ℕ} (hR : 2 ≤ R) (uMax : ℝ)
    (i : ℕ) (hi : i + 1 < R) :
    uniformGridAxis R uMax ⟨i + 1, hi⟩ - uniformGridAxis R uMax ⟨i, Nat.lt_of_succ_lt hi⟩ =
      2 * uMax / ((R : ℝ) - 1) := by
  rw [uniformGridAxis_of_two_le hR, uniformGridAxis_of_two_le hR]; push_cast; ring

/-- Reference ASU direction-grid spacing `δ_u = 2 * sin(75°) / 27`. -/
noncomputable def asuGridSpacing : ℝ := 2 * asuMaxCoord / 27

/-- Definitional equation for `asuGridSpacing`. -/
theorem asuGridSpacing_def : asuGridSpacing = 2 * asuMaxCoord / 27 := by rfl

/-- Strict positivity of `asuGridSpacing`. -/
theorem asuGridSpacing_pos : 0 < asuGridSpacing := by
  rw [asuGridSpacing_def, asuMaxCoord_def]
  have hsin : 0 < Real.sin (75 * Real.pi / 180) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  positivity

/-- Bounded half-cell Taylor offset map `Δu = (δ_u / 2) * tanh(z)`. -/
noncomputable def boundedOffset (δ_u z : ℝ) : ℝ := (δ_u / 2) * Real.tanh z

/-- Definitional equation for `boundedOffset`. -/
theorem boundedOffset_def (δ_u z : ℝ) : boundedOffset δ_u z = (δ_u / 2) * Real.tanh z := by rfl

@[simp]
theorem boundedOffset_zero_left (z : ℝ) : boundedOffset 0 z = 0 := by simp [boundedOffset_def]

@[simp]
theorem boundedOffset_zero_right (δ_u : ℝ) : boundedOffset δ_u 0 = 0 := by simp [boundedOffset_def]

/-- Strict half-cell bound `|boundedOffset δ_u z| < δ_u / 2` whenever `0 < δ_u`. -/
theorem abs_boundedOffset_lt {δ_u : ℝ} (hδ : 0 < δ_u) (z : ℝ) :
    |boundedOffset δ_u z| < δ_u / 2 := by
  rw [boundedOffset_def, abs_mul, abs_of_pos (half_pos hδ)]
  have htanh : |Real.tanh z| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh z, Real.tanh_lt_one z⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left htanh (half_pos hδ)

/-- Closed half-cell bound `|boundedOffset δ_u z| ≤ δ_u / 2` whenever `0 ≤ δ_u`. -/
theorem abs_boundedOffset_le {δ_u : ℝ} (hδ : 0 ≤ δ_u) (z : ℝ) :
    |boundedOffset δ_u z| ≤ δ_u / 2 := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · simp
  · exact (abs_boundedOffset_lt hpos z).le

/-- Membership of `boundedOffset δ_u z` in `[-(δ_u / 2), δ_u / 2]` for `0 ≤ δ_u`. -/
theorem boundedOffset_mem_Icc {δ_u : ℝ} (hδ : 0 ≤ δ_u) (z : ℝ) :
    boundedOffset δ_u z ∈ Set.Icc (-(δ_u / 2)) (δ_u / 2) := by
  exact abs_le.mp (abs_boundedOffset_le hδ z)

/-- Refined continuous spatial coordinates `(u^r_i + ΔU^r_{ij}, u^t_j + ΔU^t_{ij})` associated
with grid cell `(i, j)`. -/
def refinedGridCoords {R_r R_t : ℕ} (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) : ℝ × ℝ :=
  (grid.rxGrid i + ΔU_r i j, grid.txGrid j + ΔU_t i j)

/-- Definitional equation for `refinedGridCoords`. -/
theorem refinedGridCoords_def {R_r R_t : ℕ} (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) :
    refinedGridCoords grid ΔU_r ΔU_t i j =
      (grid.rxGrid i + ΔU_r i j, grid.txGrid j + ΔU_t i j) := by rfl

@[simp, grind =]
theorem refinedGridCoords_fst {R_r R_t : ℕ} (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) :
    (refinedGridCoords grid ΔU_r ΔU_t i j).1 = grid.rxGrid i + ΔU_r i j := by rfl

@[simp, grind =]
theorem refinedGridCoords_snd {R_r R_t : ℕ} (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) :
    (refinedGridCoords grid ΔU_r ΔU_t i j).2 = grid.txGrid j + ΔU_t i j := by rfl

@[simp]
theorem refinedGridCoords_zero {R_r R_t : ℕ} (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    refinedGridCoords grid 0 0 i j = (grid.rxGrid i, grid.txGrid j) := by
  simp [refinedGridCoords_def]

/-- First-order Taylor steering atom
`B^{(1)}_{ij}(δ_r, δ_t) = D_{ij} + δ_r • D^r_{ij} + δ_t • D^t_{ij}` anchored at grid cell
`(i, j)` with continuous coordinate offsets `(δ_r, δ_t)`. -/
noncomputable def taylorAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  dictAtom N_r N_t R_r R_t grid i j +
    (δ_r : ℂ) • dictAtomDerivR N_r N_t R_r R_t grid i j +
    (δ_t : ℂ) • dictAtomDerivT N_r N_t R_r R_t grid i j

/-- Definitional equation for `taylorAtom`. -/
theorem taylorAtom_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    taylorAtom N_r N_t R_r R_t grid i j δ_r δ_t =
      dictAtom N_r N_t R_r R_t grid i j +
        (δ_r : ℂ) • dictAtomDerivR N_r N_t R_r R_t grid i j +
        (δ_t : ℂ) • dictAtomDerivT N_r N_t R_r R_t grid i j := by rfl

@[simp, grind =]
theorem taylorAtom_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) (m : Fin N_r) (n : Fin N_t) :
    taylorAtom N_r N_t R_r R_t grid i j δ_r δ_t m n =
      dictAtom N_r N_t R_r R_t grid i j m n +
        (δ_r : ℂ) * dictAtomDerivR N_r N_t R_r R_t grid i j m n +
        (δ_t : ℂ) * dictAtomDerivT N_r N_t R_r R_t grid i j m n := by rfl

/-- At zero offsets `(0, 0)`, `taylorAtom` reduces identically to `dictAtom`. -/
@[simp]
theorem taylorAtom_zero (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    taylorAtom N_r N_t R_r R_t grid i j 0 0 = dictAtom N_r N_t R_r R_t grid i j := by
  simp [taylorAtom_def]

/-- Grid-indexed first-order Taylor training atom
`B_{ij} = D_{ij} + ΔU^r_{ij} • D^r_{ij} + ΔU^t_{ij} • D^t_{ij}` from offset maps `(ΔU_r, ΔU_t)`. -/
noncomputable def taylorGridAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) :
    Matrix (Fin N_r) (Fin N_t) ℂ :=
  taylorAtom N_r N_t R_r R_t grid i j (ΔU_r i j) (ΔU_t i j)

/-- Definitional equation for `taylorGridAtom`. -/
theorem taylorGridAtom_def (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t) :
    taylorGridAtom N_r N_t R_r R_t grid ΔU_r ΔU_t i j =
      taylorAtom N_r N_t R_r R_t grid i j (ΔU_r i j) (ΔU_t i j) := by rfl

@[simp, grind =]
theorem taylorGridAtom_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) (i : Fin R_r) (j : Fin R_t)
    (m : Fin N_r) (n : Fin N_t) :
    taylorGridAtom N_r N_t R_r R_t grid ΔU_r ΔU_t i j m n =
      dictAtom N_r N_t R_r R_t grid i j m n +
        (ΔU_r i j : ℂ) * dictAtomDerivR N_r N_t R_r R_t grid i j m n +
        (ΔU_t i j : ℂ) * dictAtomDerivT N_r N_t R_r R_t grid i j m n := by rfl

/-- At zero offset maps, `taylorGridAtom` reduces identically to `dictAtom`. -/
@[simp]
theorem taylorGridAtom_zero (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    taylorGridAtom N_r N_t R_r R_t grid 0 0 i j = dictAtom N_r N_t R_r R_t grid i j := by
  simp [taylorGridAtom_def]

/-- Exact continuous steering atom `A(u_r, u_t) = a_{N_r}(u_r) a_{N_t}(u_t)^H` evaluated outside
gradient flow during deployment. -/
noncomputable def exactDeploymentAtom (N_r N_t : ℕ) (u_r u_t : ℝ) :
    Matrix (Fin N_r) (Fin N_t) ℂ :=
  pathAtom N_r N_t u_r u_t

/-- Definitional equation for `exactDeploymentAtom`. -/
theorem exactDeploymentAtom_def (N_r N_t : ℕ) (u_r u_t : ℝ) :
    exactDeploymentAtom N_r N_t u_r u_t = pathAtom N_r N_t u_r u_t := by rfl

@[simp, grind =]
theorem exactDeploymentAtom_apply (N_r N_t : ℕ) (u_r u_t : ℝ) (m : Fin N_r) (n : Fin N_t) :
    exactDeploymentAtom N_r N_t u_r u_t m n =
      steeringVector N_r u_r m * star (steeringVector N_t u_t n) := by
  rw [exactDeploymentAtom_def, pathAtom_apply]

/-- Evaluated at a grid pair `(u^r_i, u^t_j)`, `exactDeploymentAtom` equals `dictAtom`. -/
@[simp]
theorem exactDeploymentAtom_on_grid (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) :
    exactDeploymentAtom N_r N_t (grid.rxGrid i) (grid.txGrid j) =
      dictAtom N_r N_t R_r R_t grid i j := by
  rw [exactDeploymentAtom_def, ← dictAtom_def]

/-- Every exact deployment atom has unit squared Frobenius norm for `N_r, N_t ≥ 1`. -/
theorem frobeniusNormSq_exactDeploymentAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (u_r u_t : ℝ) :
    frobeniusNormSq (exactDeploymentAtom N_r N_t u_r u_t) = 1 := by
  rw [exactDeploymentAtom_def]; exact frobeniusNormSq_pathAtom hr ht u_r u_t

/-- Every exact deployment atom has unit Frobenius `channelScale` for `N_r, N_t ≥ 1`. -/
theorem channelScale_exactDeploymentAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (u_r u_t : ℝ) :
    channelScale (exactDeploymentAtom N_r N_t u_r u_t) = 1 := by
  rw [exactDeploymentAtom_def]; exact channelScale_pathAtom hr ht u_r u_t

/-- First-order directional derivative identity justifying `taylorAtom`: along any ray
`t ↦ (u^r_i + t * δ_r, u^t_j + t * δ_t)`, the derivative at `t = 0` of `exactDeploymentAtom` is
`δ_r • dictAtomDerivR + δ_t • dictAtomDerivT`. -/
theorem hasDerivAt_exactDeploymentAtom_line (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ)
    (m : Fin N_r) (n : Fin N_t) :
    HasDerivAt
      (fun t : ℝ ↦
        exactDeploymentAtom N_r N_t (grid.rxGrid i + t * δ_r) (grid.txGrid j + t * δ_t) m n)
      ((δ_r : ℂ) * dictAtomDerivR N_r N_t R_r R_t grid i j m n +
        (δ_t : ℂ) * dictAtomDerivT N_r N_t R_r R_t grid i j m n) 0 := by
  have har0 : HasDerivAt (fun x : ℝ ↦ steeringVector N_r x m)
      (steeringVectorDeriv N_r (grid.rxGrid i) m) (grid.rxGrid i + 0 * δ_r) := by
    simpa only [zero_mul, add_zero] using hasDerivAt_steeringVector N_r (grid.rxGrid i) m
  have hat0 : HasDerivAt (fun y : ℝ ↦ star (steeringVector N_t y n))
      (star (steeringVectorDeriv N_t (grid.txGrid j) n)) (grid.txGrid j + 0 * δ_t) := by
    simpa only [zero_mul, add_zero] using hasDerivAt_star_steeringVector N_t (grid.txGrid j) n
  have hr : HasDerivAt (fun t : ℝ ↦ steeringVector N_r (grid.rxGrid i + t * δ_r) m)
      ((δ_r : ℂ) * steeringVectorDeriv N_r (grid.rxGrid i) m) 0 := by
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using
      har0.scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const δ_r).const_add (grid.rxGrid i))
  have ht : HasDerivAt (fun t : ℝ ↦ star (steeringVector N_t (grid.txGrid j + t * δ_t) n))
      ((δ_t : ℂ) * star (steeringVectorDeriv N_t (grid.txGrid j) n)) 0 := by
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using
      hat0.scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const δ_t).const_add (grid.txGrid j))
  have hfn :
      (fun t : ℝ ↦
        exactDeploymentAtom N_r N_t (grid.rxGrid i + t * δ_r) (grid.txGrid j + t * δ_t) m n) =
      (fun t : ℝ ↦
        steeringVector N_r (grid.rxGrid i + t * δ_r) m *
          star (steeringVector N_t (grid.txGrid j + t * δ_t) n)) := by
    funext t
    exact exactDeploymentAtom_apply N_r N_t (grid.rxGrid i + t * δ_r)
      (grid.txGrid j + t * δ_t) m n
  rw [hfn]
  convert hr.mul ht using 1
  simp only [zero_mul, add_zero, dictAtomDerivR_apply, dictAtomDerivT_apply]; ring

/-! ### 3. Unrefined Grid Projection Error and Quadratic Taylor Remainder Bounds -/

/-- Normalized squared projection error `1 - κ_{N_r}(δ_r)^2 κ_{N_t}(δ_t)^2` of the best complex
scalar multiple of an unrefined grid atom relative to an off-grid continuous steering atom. -/
noncomputable def gridProjectionError (N_r N_t : ℕ) (δ_r δ_t : ℝ) : ℝ :=
  1 - dirichletKernel N_r δ_r ^ 2 * dirichletKernel N_t δ_t ^ 2

/-- Definitional equation for `gridProjectionError`. -/
theorem gridProjectionError_def (N_r N_t : ℕ) (δ_r δ_t : ℝ) :
    gridProjectionError N_r N_t δ_r δ_t =
      1 - dirichletKernel N_r δ_r ^ 2 * dirichletKernel N_t δ_t ^ 2 := by rfl

/-- At zero spatial offset `(0, 0)`, `gridProjectionError` vanishes for `N_r, N_t ≥ 1`. -/
@[simp]
theorem gridProjectionError_zero {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) :
    gridProjectionError N_r N_t 0 0 = 0 := by
  rw [gridProjectionError_def, dirichletKernel_zero hr, dirichletKernel_zero ht]; ring

/-- Nonnegativity `0 ≤ gridProjectionError N_r N_t δ_r δ_t` for `N_r, N_t ≥ 1`. -/
theorem gridProjectionError_nonneg {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (δ_r δ_t : ℝ) :
    0 ≤ gridProjectionError N_r N_t δ_r δ_t := by
  rw [gridProjectionError_def, sub_nonneg]
  have h1 : dirichletKernel N_r δ_r ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_dirichletKernel_le_one hr δ_r, abs_nonneg (dirichletKernel N_r δ_r)]
  have h2 : dirichletKernel N_t δ_t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_dirichletKernel_le_one ht δ_t, abs_nonneg (dirichletKernel N_t δ_t)]
  nlinarith [sq_nonneg (dirichletKernel N_r δ_r), sq_nonneg (dirichletKernel N_t δ_t)]

/-- Upper bound `gridProjectionError N_r N_t δ_r δ_t ≤ 1` for all `N_r, N_t` and offsets. -/
theorem gridProjectionError_le_one (N_r N_t : ℕ) (δ_r δ_t : ℝ) :
    gridProjectionError N_r N_t δ_r δ_t ≤ 1 := by
  rw [gridProjectionError_def]
  linarith [mul_nonneg (sq_nonneg (dirichletKernel N_r δ_r)) (sq_nonneg (dirichletKernel N_t δ_t))]

/-- Closed unit-interval enclosure `gridProjectionError N_r N_t δ_r δ_t ∈ [0, 1]` for
`N_r, N_t ≥ 1`. -/
theorem gridProjectionError_mem_Icc {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (δ_r δ_t : ℝ) :
    gridProjectionError N_r N_t δ_r δ_t ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨gridProjectionError_nonneg hr ht δ_r δ_t, gridProjectionError_le_one N_r N_t δ_r δ_t⟩

private lemma normSq_sub_eq (z w : ℂ) :
    Complex.normSq (z - w) = Complex.normSq z + Complex.normSq w - 2 * (star w * z).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Inner product between an anchor grid atom `D_{ij}` and the shifted exact steering atom
`A(u^r_i + δ_r, u^t_j + δ_t)` equals `κ_{N_r}(δ_r) κ_{N_t}(δ_t)` for `N_r, N_t ≥ 1`. -/
theorem frobeniusInner_dictAtom_exactDeploymentAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    frobeniusInner (dictAtom N_r N_t R_r R_t grid i j)
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t)) =
      (dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ) := by
  rw [exactDeploymentAtom_def, frobeniusInner_dictAtom_pathAtom,
    receiveFootprint_eq_dirichletKernel hr, transmitFootprint_eq_dirichletKernel ht,
    add_sub_cancel_left, add_sub_cancel_left, Complex.star_def, Complex.conj_ofReal]

/-- Exact orthogonal decomposition of the squared Frobenius approximation error between the
off-grid exact steering atom `A(u^r_i + δ_r, u^t_j + δ_t)` and any scalar multiple `α • D_{ij}` of
the anchor grid atom. -/
theorem frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom {N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) (α : ℂ) :
    frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          α • dictAtom N_r N_t R_r R_t grid i j) =
      gridProjectionError N_r N_t δ_r δ_t +
        Complex.normSq (α - (dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ)) := by
  let A := exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t)
  let D := dictAtom N_r N_t R_r R_t grid i j
  have hA : frobeniusNormSq A = 1 :=
    frobeniusNormSq_exactDeploymentAtom hr ht (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t)
  have hD : frobeniusNormSq (α • D) = Complex.normSq α := by
    rw [frobeniusNormSq_smul, frobeniusNormSq_dictAtom hr ht, mul_one]
  have hinner : frobeniusInner D A =
      (dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ) :=
    frobeniusInner_dictAtom_exactDeploymentAtom hr ht R_r R_t grid i j δ_r δ_t
  have hexpand : frobeniusNormSq (A - α • D) =
      frobeniusNormSq A + frobeniusNormSq (α • D) - 2 * (star α * frobeniusInner D A).re := by
    rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, frobeniusInner_eq_sum]
    simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, normSq_sub_eq,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [star_mul', mul_assoc]
  rw [hexpand, hA, hD, hinner, gridProjectionError_def]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Evaluating `α • D_{ij}` at `α = κ_{N_r}(δ_r) κ_{N_t}(δ_t)` achieves `gridProjectionError`. -/
theorem frobeniusNormSq_exactDeploymentAtom_sub_opt_smul_dictAtom {N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          ((dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ)) •
            dictAtom N_r N_t R_r R_t grid i j) =
      gridProjectionError N_r N_t δ_r δ_t := by
  rw [frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom hr ht, sub_self, map_zero, add_zero]

/-- Lower bound showing `gridProjectionError N_r N_t δ_r δ_t` bounds from below the squared
Frobenius error of every complex scalar multiple `α • D_{ij}` of the anchor grid atom. -/
theorem gridProjectionError_le_frobeniusNormSq {N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) (α : ℂ) :
    gridProjectionError N_r N_t δ_r δ_t ≤
      frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          α • dictAtom N_r N_t R_r R_t grid i j) := by
  rw [frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom hr ht]
  have h0 :=
    Complex.normSq_nonneg (α - (dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ))
  linarith

/-- Global optimality: `α = κ_{N_r}(δ_r) κ_{N_t}(δ_t)` minimizes the squared Frobenius residual
`‖A(u^r_i + δ_r, u^t_j + δ_t) - α • D_{ij}‖_F^2` over all `α : ℂ`. -/
theorem isMinOn_gridProjectionError {N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    IsMinOn
      (fun α : ℂ ↦
        frobeniusNormSq
          (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
            α • dictAtom N_r N_t R_r R_t grid i j))
      Set.univ
      ((dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ)) := by
  intro α _; dsimp only
  rw [frobeniusNormSq_exactDeploymentAtom_sub_opt_smul_dictAtom hr ht]
  exact gridProjectionError_le_frobeniusNormSq hr ht R_r R_t grid i j δ_r δ_t α

/-- Unique attainment of `gridProjectionError`: a scalar gain `α : ℂ` achieves minimum squared
Frobenius error if and only if `α = κ_{N_r}(δ_r) κ_{N_t}(δ_t)`. -/
theorem existsUnique_isMinOn_gridProjectionError {N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t) (R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    ∃! α : ℂ,
      IsMinOn
        (fun β : ℂ ↦
          frobeniusNormSq
            (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
              β • dictAtom N_r N_t R_r R_t grid i j))
        Set.univ α := by
  let α₀ : ℂ := (dirichletKernel N_r δ_r : ℂ) * (dirichletKernel N_t δ_t : ℂ)
  refine ⟨α₀, isMinOn_gridProjectionError hr ht R_r R_t grid i j δ_r δ_t, fun α hmin ↦ ?_⟩
  have hle :
      frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          α • dictAtom N_r N_t R_r R_t grid i j) ≤
      frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          α₀ • dictAtom N_r N_t R_r R_t grid i j) := hmin (Set.mem_univ α₀)
  rw [frobeniusNormSq_exactDeploymentAtom_sub_smul_dictAtom hr ht,
    frobeniusNormSq_exactDeploymentAtom_sub_opt_smul_dictAtom hr ht] at hle
  exact sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _)))

private lemma hasDerivAt_exp_I_mul_scale (θ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)))
      ((Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ))) t := by
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hlin : HasDerivAt (fun s : ℝ ↦ (Complex.I * (θ : ℂ)) * (s : ℂ))
      (Complex.I * (θ : ℂ)) t := by
    simpa only [mul_one] using hofReal.const_mul (Complex.I * (θ : ℂ))
  have hfun : (fun s : ℝ ↦ Complex.exp ((Complex.I * (θ : ℂ)) * (s : ℂ))) =
      fun s : ℝ ↦ Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)) := by
    ext s; congr 1; push_cast; ring
  have hval : Complex.exp ((Complex.I * (θ : ℂ)) * (t : ℂ)) * (Complex.I * (θ : ℂ)) =
      (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) := by
    rw [mul_comm]; congr 2; push_cast; ring
  have hexp := hlin.cexp
  rwa [hfun, hval] at hexp

/-- First-order unit-circle chord bound `‖exp(j θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
theorem norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ))
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ))‖ ≤ |θ| := by
    intro t _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)))
    (s := Set.Icc (0 : ℝ) 1) (fun t _ ↦ (hasDerivAt_exp_I_mul_scale θ t).hasDerivWithinAt)
    hbound (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f] using hmvt

/-- Second-order unit-circle Taylor remainder bound `‖exp(j θ) - (1 + j θ)‖ ≤ θ ^ 2` for `θ : ℝ`. -/
theorem norm_exp_I_mul_sub_one_add_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ θ ^ 2 := by
  let g : ℝ → ℂ :=
    fun t ↦ Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - (1 + Complex.I * ((t * θ : ℝ) : ℂ))
  let g' : ℝ → ℂ :=
    fun t ↦ (Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - 1)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t _
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (Complex.I * (θ : ℂ)) * (s : ℂ))
        (Complex.I * (θ : ℂ)) t := by
      simpa only [zero_add, mul_one] using
        (hofReal.const_mul (Complex.I * (θ : ℂ))).const_add (1 : ℂ)
    have hlin' : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + Complex.I * ((s * θ : ℝ) : ℂ))
        (Complex.I * (θ : ℂ)) t := by
      convert hlin using 1; ext s; push_cast; ring
    convert ((hasDerivAt_exp_I_mul_scale θ t).sub hlin').hasDerivWithinAt using 1
    dsimp only [g']; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ θ ^ 2 := by
    intro t ht; dsimp only [g']
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_exp_I_mul_sub_one_le (t * θ)
    rw [abs_mul, abs_of_nonneg ht.1] at h1
    calc |θ| * ‖Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - 1‖
        ≤ |θ| * (t * |θ|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)
      _ = t * |θ| ^ 2 := by ring
      _ ≤ 1 * |θ| ^ 2 := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg |θ|)
      _ = θ ^ 2 := by rw [one_mul, sq_abs]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

private lemma abs_centered_index_le_half (N : ℕ) (m : Fin N) :
    |(m : ℝ) - ((N : ℝ) - 1) / 2| ≤ (N : ℝ) / 2 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m.1
  have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  rw [abs_le]; constructor <;> linarith

private lemma sq_steeringFreq_le (N : ℕ) (m : Fin N) :
    (Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2)) ^ 2 ≤ (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 := by
  have habs : |Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2)| ≤ Real.pi * ((N : ℝ) / 2) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (abs_centered_index_le_half N m) Real.pi_pos.le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq; linarith

private lemma sum_inv_le_one (N : ℕ) : ∑ _m : Fin N, (N : ℝ)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).le

private lemma sum_le_of_forall_le_inv_mul {N : ℕ} {f : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m : Fin N, f m ≤ (N : ℝ)⁻¹ * C) : ∑ m : Fin N, f m ≤ C := by
  calc ∑ m : Fin N, f m ≤ ∑ _m : Fin N, (N : ℝ)⁻¹ * C := Finset.sum_le_sum fun m _ ↦ hf m
    _ = (∑ _m : Fin N, (N : ℝ)⁻¹) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (sum_inv_le_one N) hC
    _ = C := one_mul C

private lemma sum_normSq_steeringVector_le_one (N : ℕ) (u : ℝ) :
    ∑ m : Fin N, Complex.normSq (steeringVector N u m) ≤ 1 := by
  simp_rw [normSq_steeringVector_apply]; exact sum_inv_le_one N

private lemma steeringVector_add_eq (N : ℕ) (u δ : ℝ) (m : Fin N) :
    steeringVector N (u + δ) m =
      steeringVector N u m *
        Complex.exp
          (Complex.I * (((Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2) * δ : ℝ)) : ℂ)) := by
  symm; rw [steeringVector_apply, steeringVector_apply, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma sum_normSq_steeringVector_sub_le (N : ℕ) (u δ : ℝ) :
    ∑ m : Fin N, Complex.normSq (steeringVector N (u + δ) m - steeringVector N u m) ≤
      (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 := by
  refine sum_le_of_forall_le_inv_mul (by positivity) fun m ↦ ?_
  let ω : ℝ := Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2)
  have hfac : steeringVector N (u + δ) m - steeringVector N u m =
      steeringVector N u m * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - 1) := by
    rw [steeringVector_add_eq]; dsimp only [ω]; ring
  rw [hfac, Complex.normSq_mul, normSq_steeringVector_apply, Complex.normSq_eq_norm_sq]
  have h1 : ‖Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - 1‖ ^ 2 ≤ (ω * δ) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_I_mul_sub_one_le (ω * δ)) 2).trans_eq (sq_abs _)
  have h2 : (ω * δ) ^ 2 ≤ (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_steeringFreq_le N m) (sq_nonneg δ)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr (Nat.cast_nonneg N))

private lemma sum_normSq_smul_steeringVectorDeriv_le (N : ℕ) (u δ : ℝ) :
    ∑ m : Fin N, Complex.normSq ((δ : ℂ) * steeringVectorDeriv N u m) ≤
      (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 := by
  refine sum_le_of_forall_le_inv_mul (by positivity) fun m ↦ ?_
  let ω : ℝ := Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2)
  have hfac : (δ : ℂ) * steeringVectorDeriv N u m =
      steeringVector N u m * (Complex.I * ((ω * δ : ℝ) : ℂ)) := by
    rw [steeringVectorDeriv_apply]; dsimp only [ω]; push_cast; ring
  rw [hfac, Complex.normSq_mul, normSq_steeringVector_apply, Complex.normSq_mul,
    Complex.normSq_I, one_mul, Complex.normSq_ofReal]
  have h2 : (ω * δ) * (ω * δ) ≤ (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 := by
    calc (ω * δ) * (ω * δ) = ω ^ 2 * δ ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (sq_steeringFreq_le N m) (sq_nonneg δ)
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg N))

private lemma sum_normSq_steeringTaylorRemainder_le (N : ℕ) (u δ : ℝ) :
    ∑ m : Fin N,
        Complex.normSq
          (steeringVector N (u + δ) m - steeringVector N u m -
            (δ : ℂ) * steeringVectorDeriv N u m) ≤
      ((Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2) ^ 2 := by
  refine sum_le_of_forall_le_inv_mul (by positivity) fun m ↦ ?_
  let ω : ℝ := Real.pi * ((m : ℝ) - ((N : ℝ) - 1) / 2)
  have hfac :
      steeringVector N (u + δ) m - steeringVector N u m - (δ : ℂ) * steeringVectorDeriv N u m =
        steeringVector N u m *
          (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) -
            (1 + Complex.I * ((ω * δ : ℝ) : ℂ))) := by
    rw [steeringVector_add_eq, steeringVectorDeriv_apply]; dsimp only [ω]; push_cast; ring
  rw [hfac, Complex.normSq_mul, normSq_steeringVector_apply, Complex.normSq_eq_norm_sq]
  have h1 :
      ‖Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ))‖ ≤
        (Real.pi ^ 2 / 4) * (N : ℝ) ^ 2 * δ ^ 2 := by
    refine (norm_exp_I_mul_sub_one_add_le (ω * δ)).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_steeringFreq_le N m) (sq_nonneg δ)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Subadditivity (triangle inequality) of the Frobenius `channelScale` norm. -/
theorem channelScale_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    channelScale (A + B) ≤ channelScale A + channelScale B := by
  have hcs : ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ ≤ channelScale A * channelScale B := by
    have hlhs : ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ =
        Real.sqrt ((∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) ^ 2) :=
      (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
    rw [hlhs, channelScale_def, channelScale_def, ← Real.sqrt_mul (frobeniusNormSq_nonneg A),
      ← Fintype.sum_prod_type (fun p : m × n ↦ ‖A p.1 p.2‖ * ‖B p.1 p.2‖)]
    refine Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : m × n ↦ ‖A p.1 p.2‖) (fun p : m × n ↦ ‖B p.1 p.2‖)).trans_eq ?_)
    simp only [← Complex.normSq_eq_norm_sq, Fintype.sum_prod_type, ← frobeniusNormSq_def]
  have hpt : frobeniusNormSq (A + B) ≤
      frobeniusNormSq A + 2 * (∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖) + frobeniusNormSq B := by
    simp only [frobeniusNormSq_def, Matrix.add_apply, Complex.normSq_eq_norm_sq,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2]
  have hsum : frobeniusNormSq (A + B) ≤ (channelScale A + channelScale B) ^ 2 := by
    nlinarith [channelScale_sq A, channelScale_sq B]
  rw [channelScale_def, ← Real.sqrt_sq (add_nonneg (channelScale_nonneg A) (channelScale_nonneg B))]
  exact Real.sqrt_le_sqrt hsum

private lemma channelScale_vecMulVec_star_eq {N_r N_t : ℕ} (u : Fin N_r → ℂ) (v : Fin N_t → ℂ) :
    channelScale (Matrix.vecMulVec u (star v)) =
      Real.sqrt (∑ m : Fin N_r, Complex.normSq (u m)) *
        Real.sqrt (∑ n : Fin N_t, Complex.normSq (v n)) := by
  rw [channelScale_def, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)]
  congr 1; rw [frobeniusNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.vecMulVec_apply, Pi.star_apply, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj]

private noncomputable def steeringTaylorRem (N : ℕ) (u δ : ℝ) : Fin N → ℂ :=
  fun m ↦ steeringVector N (u + δ) m - steeringVector N u m - (δ : ℂ) * steeringVectorDeriv N u m

private noncomputable def steeringDiff (N : ℕ) (u δ : ℝ) : Fin N → ℂ :=
  fun m ↦ steeringVector N (u + δ) m - steeringVector N u m

private noncomputable def steeringLin (N : ℕ) (u δ : ℝ) : Fin N → ℂ :=
  fun m ↦ (δ : ℂ) * steeringVectorDeriv N u m

private lemma exactDeploymentAtom_sub_taylorAtom_eq (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
        taylorAtom N_r N_t R_r R_t grid i j δ_r δ_t =
      Matrix.vecMulVec (steeringTaylorRem N_r (grid.rxGrid i) δ_r)
          (star (steeringVector N_t (grid.txGrid j + δ_t))) +
        Matrix.vecMulVec (steeringVector N_r (grid.rxGrid i))
          (star (steeringTaylorRem N_t (grid.txGrid j) δ_t)) +
        Matrix.vecMulVec (steeringLin N_r (grid.rxGrid i) δ_r)
          (star (steeringDiff N_t (grid.txGrid j) δ_t)) := by
  ext m n
  simp only [Matrix.sub_apply, Matrix.add_apply, exactDeploymentAtom_apply, taylorAtom_apply,
    dictAtom_apply, dictAtomDerivR_apply, dictAtomDerivT_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  simp only [steeringTaylorRem, steeringLin, steeringDiff, star_sub, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  ring

private lemma channelScale_taylorTerm1_le (N_r N_t : ℕ) (u_r u_t δ_r M : ℝ)
    (hMr : (N_r : ℝ) ≤ M) :
    channelScale
        (Matrix.vecMulVec (steeringTaylorRem N_r u_r δ_r) (star (steeringVector N_t u_t))) ≤
      (Real.pi ^ 2 / 4) * M ^ 2 * δ_r ^ 2 := by
  rw [channelScale_vecMulVec_star_eq]
  have h1 : Real.sqrt (∑ m : Fin N_r, Complex.normSq (steeringTaylorRem N_r u_r δ_r m)) ≤
      (Real.pi ^ 2 / 4) * (N_r : ℝ) ^ 2 * δ_r ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.pi ^ 2 / 4) * (N_r : ℝ) ^ 2 * δ_r ^ 2)]
    exact Real.sqrt_le_sqrt (sum_normSq_steeringTaylorRemainder_le N_r u_r δ_r)
  have h2 : Real.sqrt (∑ n : Fin N_t, Complex.normSq (steeringVector N_t u_t n)) ≤ 1 :=
    Real.sqrt_le_one.mpr (sum_normSq_steeringVector_le_one N_t u_t)
  have hMr2 : (N_r : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N_r) hMr 2
  have hpi : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans
    ((mul_one _).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMr2 hpi) (sq_nonneg _)))

private lemma channelScale_taylorTerm2_le (N_r N_t : ℕ) (u_r u_t δ_t M : ℝ)
    (hMt : (N_t : ℝ) ≤ M) :
    channelScale
        (Matrix.vecMulVec (steeringVector N_r u_r) (star (steeringTaylorRem N_t u_t δ_t))) ≤
      (Real.pi ^ 2 / 4) * M ^ 2 * δ_t ^ 2 := by
  rw [channelScale_vecMulVec_star_eq]
  have h1 : Real.sqrt (∑ m : Fin N_r, Complex.normSq (steeringVector N_r u_r m)) ≤ 1 :=
    Real.sqrt_le_one.mpr (sum_normSq_steeringVector_le_one N_r u_r)
  have h2 : Real.sqrt (∑ n : Fin N_t, Complex.normSq (steeringTaylorRem N_t u_t δ_t n)) ≤
      (Real.pi ^ 2 / 4) * (N_t : ℝ) ^ 2 * δ_t ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.pi ^ 2 / 4) * (N_t : ℝ) ^ 2 * δ_t ^ 2)]
    exact Real.sqrt_le_sqrt (sum_normSq_steeringTaylorRemainder_le N_t u_t δ_t)
  have hMt2 : (N_t : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N_t) hMt 2
  have hpi : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one).trans
    ((one_mul _).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt2 hpi) (sq_nonneg _)))

private lemma channelScale_taylorTerm3_le (N_r N_t : ℕ) (u_r u_t δ_r δ_t M : ℝ)
    (hMr : (N_r : ℝ) ≤ M) (hMt : (N_t : ℝ) ≤ M) :
    channelScale
        (Matrix.vecMulVec (steeringLin N_r u_r δ_r) (star (steeringDiff N_t u_t δ_t))) ≤
      (Real.pi ^ 2 / 4) * M ^ 2 * |δ_r * δ_t| := by
  rw [channelScale_vecMulVec_star_eq]
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg N_r) hMr
  have hpi : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  have hMr2 : (N_r : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N_r) hMr 2
  have hMt2 : (N_t : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N_t) hMt 2
  have h1 : Real.sqrt (∑ m : Fin N_r, Complex.normSq (steeringLin N_r u_r δ_r m)) ≤
      (Real.pi / 2) * M * |δ_r| := by
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) hM0) (abs_nonneg _))]
    refine Real.sqrt_le_sqrt ((sum_normSq_smul_steeringVectorDeriv_le N_r u_r δ_r).trans ?_)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMr2 hpi) (sq_nonneg _)).trans_eq ?_
    rw [← sq_abs δ_r]; ring
  have h2 : Real.sqrt (∑ n : Fin N_t, Complex.normSq (steeringDiff N_t u_t δ_t n)) ≤
      (Real.pi / 2) * M * |δ_t| := by
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) hM0) (abs_nonneg _))]
    refine Real.sqrt_le_sqrt ((sum_normSq_steeringVector_sub_le N_t u_t δ_t).trans ?_)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMt2 hpi) (sq_nonneg _)).trans_eq ?_
    rw [← sq_abs δ_t]; ring
  refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) hM0) (abs_nonneg _))).trans_eq ?_
  rw [abs_mul]; ring

private lemma channelScale_add3_le {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℂ) :
    channelScale (A + B + C) ≤ channelScale A + channelScale B + channelScale C := by
  linarith [channelScale_add_le (A + B) C, channelScale_add_le A B]

/-- Explicit non-asymptotic Frobenius norm bound for the first-order Taylor steering atom:
`‖A(u^r_i + δ_r, u^t_j + δ_t) - B^{(1)}_{ij}(δ_r, δ_t)‖_F ≤ (π^2 / 4) max(N_r, N_t)^2
(δ_r^2 + δ_t^2 + |δ_r δ_t|)`. -/
theorem channelScale_exactDeploymentAtom_sub_taylorAtom_le (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    channelScale
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          taylorAtom N_r N_t R_r R_t grid i j δ_r δ_t) ≤
      (Real.pi ^ 2 / 4) * (max N_r N_t : ℝ) ^ 2 * (δ_r ^ 2 + δ_t ^ 2 + |δ_r * δ_t|) := by
  rw [exactDeploymentAtom_sub_taylorAtom_eq]
  have hMr : (N_r : ℝ) ≤ (max N_r N_t : ℝ) := by exact_mod_cast le_max_left N_r N_t
  have hMt : (N_t : ℝ) ≤ (max N_r N_t : ℝ) := by exact_mod_cast le_max_right N_r N_t
  have hT₁ := channelScale_taylorTerm1_le N_r N_t (grid.rxGrid i) (grid.txGrid j + δ_t) δ_r
    (max N_r N_t : ℝ) hMr
  have hT₂ := channelScale_taylorTerm2_le N_r N_t (grid.rxGrid i) (grid.txGrid j) δ_t
    (max N_r N_t : ℝ) hMt
  have hT₃ := channelScale_taylorTerm3_le N_r N_t (grid.rxGrid i) (grid.txGrid j) δ_r δ_t
    (max N_r N_t : ℝ) hMr hMt
  refine (channelScale_add3_le
    (Matrix.vecMulVec (steeringTaylorRem N_r (grid.rxGrid i) δ_r)
      (star (steeringVector N_t (grid.txGrid j + δ_t))))
    (Matrix.vecMulVec (steeringVector N_r (grid.rxGrid i))
      (star (steeringTaylorRem N_t (grid.txGrid j) δ_t)))
    (Matrix.vecMulVec (steeringLin N_r (grid.rxGrid i) δ_r)
      (star (steeringDiff N_t (grid.txGrid j) δ_t)))).trans ?_
  refine (add_le_add (add_le_add hT₁ hT₂) hT₃).trans_eq ?_
  generalize (max N_r N_t : ℝ) = M
  ring

/-- Explicit non-asymptotic squared Frobenius norm bound (`ε_Taylor`) for the first-order Taylor
steering atom: `‖A(u^r_i + δ_r, u^t_j + δ_t) - B^{(1)}_{ij}(δ_r, δ_t)‖_F^2 ≤
((π^2 / 4) max(N_r, N_t)^2)^2 (δ_r^2 + δ_t^2 + |δ_r δ_t|)^2`. -/
theorem frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom_le (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) (δ_r δ_t : ℝ) :
    frobeniusNormSq
        (exactDeploymentAtom N_r N_t (grid.rxGrid i + δ_r) (grid.txGrid j + δ_t) -
          taylorAtom N_r N_t R_r R_t grid i j δ_r δ_t) ≤
      ((Real.pi ^ 2 / 4) * (max N_r N_t : ℝ) ^ 2) ^ 2 *
        (δ_r ^ 2 + δ_t ^ 2 + |δ_r * δ_t|) ^ 2 := by
  rw [← channelScale_sq, ← mul_pow]
  exact pow_le_pow_left₀ (channelScale_nonneg _)
    (channelScale_exactDeploymentAtom_sub_taylorAtom_le N_r N_t R_r R_t grid i j δ_r δ_t) 2

/-- Asymptotic `O(δ_r^2 + δ_t^2 + |δ_r δ_t|)` bound as `(δ_r, δ_t) → (0, 0)` for the Frobenius
norm discrepancy between `exactDeploymentAtom` and `taylorAtom`. -/
theorem isBigO_channelScale_exactDeploymentAtom_sub_taylorAtom (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) :
    Asymptotics.IsBigO (nhds (0, 0))
      (fun p : ℝ × ℝ ↦
        channelScale
          (exactDeploymentAtom N_r N_t (grid.rxGrid i + p.1) (grid.txGrid j + p.2) -
            taylorAtom N_r N_t R_r R_t grid i j p.1 p.2))
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 + |p.1 * p.2|) := by
  refine Asymptotics.IsBigO.of_bound ((Real.pi ^ 2 / 4) * (max N_r N_t : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hrhs : 0 ≤ p.1 ^ 2 + p.2 ^ 2 + |p.1 * p.2| := by positivity
  rw [Real.norm_of_nonneg (channelScale_nonneg _), Real.norm_of_nonneg hrhs]
  exact channelScale_exactDeploymentAtom_sub_taylorAtom_le N_r N_t R_r R_t grid i j p.1 p.2

/-- Asymptotic `O((δ_r^2 + δ_t^2 + |δ_r δ_t|)^2)` bound as `(δ_r, δ_t) → (0, 0)` for the squared
Frobenius approximation error (`ε_Taylor`) between `exactDeploymentAtom` and `taylorAtom`. -/
theorem isBigO_frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom (N_r N_t R_r R_t : ℕ)
    (grid : DirectionGrid R_r R_t) (i : Fin R_r) (j : Fin R_t) :
    Asymptotics.IsBigO (nhds (0, 0))
      (fun p : ℝ × ℝ ↦
        frobeniusNormSq
          (exactDeploymentAtom N_r N_t (grid.rxGrid i + p.1) (grid.txGrid j + p.2) -
            taylorAtom N_r N_t R_r R_t grid i j p.1 p.2))
      (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2 + |p.1 * p.2|) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (((Real.pi ^ 2 / 4) * (max N_r N_t : ℝ) ^ 2) ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (frobeniusNormSq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact frobeniusNormSq_exactDeploymentAtom_sub_taylorAtom_le N_r N_t R_r R_t grid i j p.1 p.2

/-! ### 4. Soft Candidate Selection and Unsupervised Training Objective -/

/-- Temperature-scaled softmax distribution over a selector window `W : Finset α`. -/
noncomputable def softmaxWeights {α : Type*} (W : Finset α) (scores : α → ℝ)
    (τ : ℝ) (x : α) : ℝ :=
  Real.exp (scores x / τ) / ∑ y ∈ W, Real.exp (scores y / τ)

/-- Definitional equation for `softmaxWeights`. -/
theorem softmaxWeights_def {α : Type*} (W : Finset α) (scores : α → ℝ) (τ : ℝ) :
    softmaxWeights W scores τ =
      fun x ↦ Real.exp (scores x / τ) / ∑ y ∈ W, Real.exp (scores y / τ) := by rfl

@[simp, grind =]
theorem softmaxWeights_apply {α : Type*} (W : Finset α) (scores : α → ℝ) (τ : ℝ) (x : α) :
    softmaxWeights W scores τ x =
      Real.exp (scores x / τ) / ∑ y ∈ W, Real.exp (scores y / τ) := by rfl

/-- Strict positivity of `softmaxWeights` whenever the selector window `W` is nonempty. -/
theorem softmaxWeights_pos {α : Type*} {W : Finset α} (hW : W.Nonempty)
    (scores : α → ℝ) (τ : ℝ) (x : α) :
    0 < softmaxWeights W scores τ x := by
  rw [softmaxWeights_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hW)

/-- Nonnegativity of `softmaxWeights` for every window `W` and temperature `τ`. -/
theorem softmaxWeights_nonneg {α : Type*} (W : Finset α) (scores : α → ℝ) (τ : ℝ) (x : α) :
    0 ≤ softmaxWeights W scores τ x := by
  rw [softmaxWeights_apply]
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- Normalization identity `∑ x ∈ W, softmaxWeights W scores τ x = 1` for nonempty windows `W`. -/
theorem sum_softmaxWeights_eq_one {α : Type*} {W : Finset α} (hW : W.Nonempty)
    (scores : α → ℝ) (τ : ℝ) :
    ∑ x ∈ W, softmaxWeights W scores τ x = 1 := by
  simp_rw [softmaxWeights_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hW))

/-- Probability-weighted continuous candidate center
`μ_m = ∑_{(i, j) ∈ W} p_m(i, j) (u^r_i + ΔU^r_{ij}, u^t_j + ΔU^t_{ij})`. -/
noncomputable def softCandidateCenter {R_r R_t : ℕ} (W : Finset (Fin R_r × Fin R_t))
    (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) : ℝ × ℝ :=
  (∑ p ∈ W, softmaxWeights W scores τ p * (grid.rxGrid p.1 + ΔU_r p.1 p.2),
   ∑ p ∈ W, softmaxWeights W scores τ p * (grid.txGrid p.2 + ΔU_t p.1 p.2))

/-- Definitional equation for `softCandidateCenter`. -/
theorem softCandidateCenter_def {R_r R_t : ℕ} (W : Finset (Fin R_r × Fin R_t))
    (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) :
    softCandidateCenter W scores τ grid ΔU_r ΔU_t =
      (∑ p ∈ W, softmaxWeights W scores τ p * (grid.rxGrid p.1 + ΔU_r p.1 p.2),
       ∑ p ∈ W, softmaxWeights W scores τ p * (grid.txGrid p.2 + ΔU_t p.1 p.2)) := by rfl

@[simp, grind =]
theorem softCandidateCenter_fst {R_r R_t : ℕ} (W : Finset (Fin R_r × Fin R_t))
    (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).1 =
      ∑ p ∈ W, softmaxWeights W scores τ p * (grid.rxGrid p.1 + ΔU_r p.1 p.2) := by rfl

@[simp, grind =]
theorem softCandidateCenter_snd {R_r R_t : ℕ} (W : Finset (Fin R_r × Fin R_t))
    (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ) (grid : DirectionGrid R_r R_t)
    (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).2 =
      ∑ p ∈ W, softmaxWeights W scores τ p * (grid.txGrid p.2 + ΔU_t p.1 p.2) := by rfl

private lemma convex_sum_mem_Icc {α : Type*} {W : Finset α}
    {w f : α → ℝ} (hw0 : ∀ x ∈ W, 0 ≤ w x) (hw1 : ∑ x ∈ W, w x = 1)
    {a b : ℝ} (hf : ∀ x ∈ W, f x ∈ Set.Icc a b) :
    (∑ x ∈ W, w x * f x) ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · calc a = ∑ x ∈ W, w x * a := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ x ∈ W, w x * f x :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hf x hx).1 (hw0 x hx)
  · calc ∑ x ∈ W, w x * f x ≤ ∑ x ∈ W, w x * b :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hf x hx).2 (hw0 x hx)
      _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma convex_sum_mem_Ioo {α : Type*} {W : Finset α} (hW : W.Nonempty)
    {w f : α → ℝ} (hw0 : ∀ x ∈ W, 0 < w x) (hw1 : ∑ x ∈ W, w x = 1)
    {a b : ℝ} (hf : ∀ x ∈ W, f x ∈ Set.Ioo a b) :
    (∑ x ∈ W, w x * f x) ∈ Set.Ioo a b := by
  refine ⟨?_, ?_⟩
  · calc a = ∑ x ∈ W, w x * a := by rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ x ∈ W, w x * f x :=
          Finset.sum_lt_sum_of_nonempty hW fun x hx ↦ mul_lt_mul_of_pos_left (hf x hx).1 (hw0 x hx)
  · calc ∑ x ∈ W, w x * f x < ∑ x ∈ W, w x * b :=
          Finset.sum_lt_sum_of_nonempty hW fun x hx ↦ mul_lt_mul_of_pos_left (hf x hx).2 (hw0 x hx)
      _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Closed convex-combination interval bound for the receive coordinate of `softCandidateCenter`. -/
theorem softCandidateCenter_fst_mem_Icc {R_r R_t : ℕ} {W : Finset (Fin R_r × Fin R_t)}
    (hW : W.Nonempty) (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ)
    (grid : DirectionGrid R_r R_t) (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ)
    {a b : ℝ} (hmem : ∀ p ∈ W, grid.rxGrid p.1 + ΔU_r p.1 p.2 ∈ Set.Icc a b) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).1 ∈ Set.Icc a b := by
  rw [softCandidateCenter_fst]
  exact convex_sum_mem_Icc (fun p _ ↦ softmaxWeights_nonneg W scores τ p)
    (sum_softmaxWeights_eq_one hW scores τ) hmem

/-- Closed convex-combination interval bound for the transmit coordinate of
`softCandidateCenter`. -/
theorem softCandidateCenter_snd_mem_Icc {R_r R_t : ℕ} {W : Finset (Fin R_r × Fin R_t)}
    (hW : W.Nonempty) (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ)
    (grid : DirectionGrid R_r R_t) (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ)
    {a b : ℝ} (hmem : ∀ p ∈ W, grid.txGrid p.2 + ΔU_t p.1 p.2 ∈ Set.Icc a b) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).2 ∈ Set.Icc a b := by
  rw [softCandidateCenter_snd]
  exact convex_sum_mem_Icc (fun p _ ↦ softmaxWeights_nonneg W scores τ p)
    (sum_softmaxWeights_eq_one hW scores τ) hmem

/-- Open convex-combination interval bound for the receive coordinate of `softCandidateCenter`. -/
theorem softCandidateCenter_fst_mem_Ioo {R_r R_t : ℕ} {W : Finset (Fin R_r × Fin R_t)}
    (hW : W.Nonempty) (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ)
    (grid : DirectionGrid R_r R_t) (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ)
    {a b : ℝ} (hmem : ∀ p ∈ W, grid.rxGrid p.1 + ΔU_r p.1 p.2 ∈ Set.Ioo a b) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).1 ∈ Set.Ioo a b := by
  rw [softCandidateCenter_fst]
  exact convex_sum_mem_Ioo hW (fun p _ ↦ softmaxWeights_pos hW scores τ p)
    (sum_softmaxWeights_eq_one hW scores τ) hmem

/-- Open convex-combination interval bound for the transmit coordinate of `softCandidateCenter`. -/
theorem softCandidateCenter_snd_mem_Ioo {R_r R_t : ℕ} {W : Finset (Fin R_r × Fin R_t)}
    (hW : W.Nonempty) (scores : Fin R_r × Fin R_t → ℝ) (τ : ℝ)
    (grid : DirectionGrid R_r R_t) (ΔU_r ΔU_t : Fin R_r → Fin R_t → ℝ)
    {a b : ℝ} (hmem : ∀ p ∈ W, grid.txGrid p.2 + ΔU_t p.1 p.2 ∈ Set.Ioo a b) :
    (softCandidateCenter W scores τ grid ΔU_r ΔU_t).2 ∈ Set.Ioo a b := by
  rw [softCandidateCenter_snd]
  exact convex_sum_mem_Ioo hW (fun p _ ↦ softmaxWeights_pos hW scores τ p)
    (sum_softmaxWeights_eq_one hW scores τ) hmem

/-- Differentiable soft path-count estimate `K_soft = ∑ m, α_m`. -/
def softPathCount {M : ℕ} (α : Fin M → ℝ) : ℝ := ∑ m : Fin M, α m

/-- Definitional equation for `softPathCount`. -/
theorem softPathCount_def {M : ℕ} (α : Fin M → ℝ) : softPathCount α = ∑ m : Fin M, α m := by rfl

/-- Nonnegativity of `softPathCount` when all candidate activities satisfy `0 ≤ α m`. -/
theorem softPathCount_nonneg {M : ℕ} {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m) :
    0 ≤ softPathCount α := by
  rw [softPathCount_def]; exact Finset.sum_nonneg fun m _ ↦ hα m

/-- Upper bound `softPathCount α ≤ M` when all candidate activities satisfy `α m ≤ 1`. -/
theorem softPathCount_le {M : ℕ} {α : Fin M → ℝ} (hα : ∀ m, α m ≤ 1) :
    softPathCount α ≤ M := by
  rw [softPathCount_def]; exact (Finset.sum_le_sum fun m _ ↦ hα m).trans_eq (by simp)

/-- Closed interval bound `softPathCount α ∈ [0, M]` when `α m ∈ [0, 1]` for all `m`. -/
theorem softPathCount_mem_Icc {M : ℕ} {α : Fin M → ℝ}
    (hα : ∀ m, α m ∈ Set.Icc (0 : ℝ) 1) :
    softPathCount α ∈ Set.Icc (0 : ℝ) M := by
  exact ⟨softPathCount_nonneg fun m ↦ (hα m).1, softPathCount_le fun m ↦ (hα m).2⟩

/-- Real logistic sigmoid activation `σ(x) = (1 + exp(-x))⁻¹`. -/
noncomputable def realSigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- Definitional equation for `realSigmoid`. -/
theorem realSigmoid_def (x : ℝ) : realSigmoid x = (1 + Real.exp (-x))⁻¹ := by rfl

@[simp, grind =]
theorem realSigmoid_apply (x : ℝ) : realSigmoid x = (1 + Real.exp (-x))⁻¹ := by rfl

/-- Nonnegativity `0 ≤ realSigmoid x` for all `x : ℝ`. -/
theorem realSigmoid_nonneg (x : ℝ) : 0 ≤ realSigmoid x := by rw [realSigmoid_def]; positivity

/-- Upper bound `realSigmoid x ≤ 1` for all `x : ℝ`. -/
theorem realSigmoid_le_one (x : ℝ) : realSigmoid x ≤ 1 := by
  rw [realSigmoid_def]
  exact (inv_lt_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos (-x)]))).le

/-- Per-sample score-map regularization penalty `(R_r * R_t)⁻¹ ∑_{i, j} σ(S_{ij})`. -/
noncomputable def scoreMapPenalty {R_r R_t : ℕ} (S : Fin R_r → Fin R_t → ℝ) : ℝ :=
  (∑ i : Fin R_r, ∑ j : Fin R_t, realSigmoid (S i j)) / ((R_r : ℝ) * (R_t : ℝ))

/-- Definitional equation for `scoreMapPenalty`. -/
theorem scoreMapPenalty_def {R_r R_t : ℕ} (S : Fin R_r → Fin R_t → ℝ) :
    scoreMapPenalty S =
      (∑ i : Fin R_r, ∑ j : Fin R_t, realSigmoid (S i j)) / ((R_r : ℝ) * (R_t : ℝ)) := by rfl

/-- Nonnegativity `0 ≤ scoreMapPenalty S` for all grid sizes and score maps. -/
theorem scoreMapPenalty_nonneg {R_r R_t : ℕ} (S : Fin R_r → Fin R_t → ℝ) :
    0 ≤ scoreMapPenalty S := by
  rw [scoreMapPenalty_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ realSigmoid_nonneg (S i j))
    (by positivity)

/-- Upper bound `scoreMapPenalty S ≤ 1` for all grid sizes and score maps. -/
theorem scoreMapPenalty_le_one {R_r R_t : ℕ} (S : Fin R_r → Fin R_t → ℝ) :
    scoreMapPenalty S ≤ 1 := by
  rw [scoreMapPenalty_def]
  by_cases hR : (R_r : ℝ) * (R_t : ℝ) = 0
  · rw [hR, div_zero]; exact zero_le_one
  have hpos : 0 < (R_r : ℝ) * (R_t : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hR)
  refine div_le_one_of_le₀ ?_ hpos.le
  calc ∑ i : Fin R_r, ∑ j : Fin R_t, realSigmoid (S i j)
      ≤ ∑ _i : Fin R_r, ∑ _j : Fin R_t, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ realSigmoid_le_one (S i j)
    _ = (R_r : ℝ) * (R_t : ℝ) := by simp

/-- Closed interval bound `scoreMapPenalty S ∈ [0, 1]`. -/
theorem scoreMapPenalty_mem_Icc {R_r R_t : ℕ} (S : Fin R_r → Fin R_t → ℝ) :
    scoreMapPenalty S ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨scoreMapPenalty_nonneg S, scoreMapPenalty_le_one S⟩

/-- Per-sample normalized Taylor-offset penalty
`(2 * M)⁻¹ ∑ m, ((Δu_r m / (δ_u / 2))^2 + (Δu_t m / (δ_u / 2))^2)`. -/
noncomputable def offsetPenalty {M : ℕ} (δ_u : ℝ) (Δu_r Δu_t : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, ((Δu_r m / (δ_u / 2)) ^ 2 + (Δu_t m / (δ_u / 2)) ^ 2)) / (2 * (M : ℝ))

/-- Definitional equation for `offsetPenalty`. -/
theorem offsetPenalty_def {M : ℕ} (δ_u : ℝ) (Δu_r Δu_t : Fin M → ℝ) :
    offsetPenalty δ_u Δu_r Δu_t =
      (∑ m : Fin M, ((Δu_r m / (δ_u / 2)) ^ 2 + (Δu_t m / (δ_u / 2)) ^ 2)) / (2 * (M : ℝ)) := by
  rfl

/-- Nonnegativity `0 ≤ offsetPenalty δ_u Δu_r Δu_t`. -/
theorem offsetPenalty_nonneg {M : ℕ} (δ_u : ℝ) (Δu_r Δu_t : Fin M → ℝ) :
    0 ≤ offsetPenalty δ_u Δu_r Δu_t := by
  rw [offsetPenalty_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Per-sample activity-weighted pairwise coherence penalty between distinct soft candidate
atoms `B m₁` and `B m₂`. -/
noncomputable def duplicateAtomPenalty {N_r N_t M : ℕ} (α : Fin M → ℝ)
    (B : Fin M → Matrix (Fin N_r) (Fin N_t) ℂ) : ℝ :=
  ∑ m₁ : Fin M, ∑ m₂ : Fin M,
    if m₁ ≠ m₂ then α m₁ * α m₂ * Complex.normSq (frobeniusInner (B m₁) (B m₂)) else 0

/-- Definitional equation for `duplicateAtomPenalty`. -/
theorem duplicateAtomPenalty_def {N_r N_t M : ℕ} (α : Fin M → ℝ)
    (B : Fin M → Matrix (Fin N_r) (Fin N_t) ℂ) :
    duplicateAtomPenalty α B =
      ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        if m₁ ≠ m₂ then α m₁ * α m₂ * Complex.normSq (frobeniusInner (B m₁) (B m₂)) else 0 := by
  rfl

/-- Nonnegativity `0 ≤ duplicateAtomPenalty α B` when `0 ≤ α m` for all `m`. -/
theorem duplicateAtomPenalty_nonneg {N_r N_t M : ℕ} {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m)
    (B : Fin M → Matrix (Fin N_r) (Fin N_t) ℂ) :
    0 ≤ duplicateAtomPenalty α B := by
  rw [duplicateAtomPenalty_def]
  refine Finset.sum_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hα m₁) (hα m₂)) (Complex.normSq_nonneg _)
  · exact le_rfl

/-- Squared Frobenius norm of the zero matrix vanishes. -/
@[simp]
theorem frobeniusNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℂ) = 0 := by simp [frobeniusNormSq_def]

/-- Regularized normalized mean squared error
`NMSE(H, H_hat, ε) = ‖H - H_hat‖_F^2 / (‖H‖_F^2 + ε)`. -/
noncomputable def channelNMSE {N_r N_t : ℕ}
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : ℝ :=
  frobeniusNormSq (H - H_hat) / (frobeniusNormSq H + ε)

/-- Definitional equation for `channelNMSE`. -/
@[grind =]
theorem channelNMSE_def {N_r N_t : ℕ}
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    channelNMSE H H_hat ε = frobeniusNormSq (H - H_hat) / (frobeniusNormSq H + ε) := by rfl

/-- Nonnegativity `0 ≤ channelNMSE H H_hat ε` whenever `0 ≤ ε`. -/
theorem channelNMSE_nonneg {N_r N_t : ℕ}
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ channelNMSE H H_hat ε := by
  rw [channelNMSE_def]
  exact div_nonneg (frobeniusNormSq_nonneg _) (add_nonneg (frobeniusNormSq_nonneg _) hε)

/-- Exact zero identity `channelNMSE H H ε = 0` when `H_hat = H`. -/
@[simp]
theorem channelNMSE_self {N_r N_t : ℕ} (H : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    channelNMSE H H ε = 0 := by
  rw [channelNMSE_def, sub_self, frobeniusNormSq_zero, zero_div]

private lemma frobeniusNormSq_sub_le {N_r N_t : ℕ} (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ) :
    frobeniusNormSq (H - H_hat) ≤
      frobeniusNormSq H + 2 * channelScale H * channelScale H_hat + frobeniusNormSq H_hat := by
  have hneg : channelScale (-H_hat) = channelScale H_hat := by
    simp [channelScale_def, frobeniusNormSq_def]
  have htri := channelScale_add_le H (-H_hat)
  rw [← sub_eq_add_neg, hneg] at htri
  have hsq := pow_le_pow_left₀ (channelScale_nonneg _) htri 2
  rw [channelScale_sq] at hsq
  nlinarith [channelScale_sq H, channelScale_sq H_hat]

/-- General upper bound
`channelNMSE H H_hat ε < 1 + (2 * ‖H‖_F * ‖H_hat‖_F + ‖H_hat‖_F^2) / (‖H‖_F^2 + ε)`
for every `0 < ε`. -/
theorem channelNMSE_lt_one_add {N_r N_t : ℕ}
    (H H_hat : Matrix (Fin N_r) (Fin N_t) ℂ) {ε : ℝ} (hε : 0 < ε) :
    channelNMSE H H_hat ε <
      1 + (2 * channelScale H * channelScale H_hat + frobeniusNormSq H_hat) /
        (frobeniusNormSq H + ε) := by
  rw [channelNMSE_def]
  have hpos : 0 < frobeniusNormSq H + ε := add_pos_of_nonneg_of_pos (frobeniusNormSq_nonneg H) hε
  have hlt1 : frobeniusNormSq H / (frobeniusNormSq H + ε) < 1 :=
    (div_lt_one hpos).mpr (lt_add_of_pos_right (frobeniusNormSq H) hε)
  have hdiv : frobeniusNormSq (H - H_hat) / (frobeniusNormSq H + ε) ≤
      frobeniusNormSq H / (frobeniusNormSq H + ε) +
        (2 * channelScale H * channelScale H_hat + frobeniusNormSq H_hat) /
          (frobeniusNormSq H + ε) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      ((frobeniusNormSq_sub_le H H_hat).trans_eq (add_assoc _ _ _)) hpos.le
  linarith

/-- Single-sample contribution to the unsupervised GCNO training objective. -/
noncomputable def gcnoSampleLoss {N_r N_t R_r R_t M : ℕ}
    (H H_soft : Matrix (Fin N_r) (Fin N_t) ℂ) (α : Fin M → ℝ) (dupPenalty offPenalty : ℝ)
    (S : Fin R_r → Fin R_t → ℝ) (ε : ℝ) : ℝ :=
  Real.log (channelNMSE H H_soft ε + ε) + (4 / 100 : ℝ) * softPathCount α +
    (2 / 100 : ℝ) * dupPenalty + (1 / 10000 : ℝ) * offPenalty +
    (1 / 10000 : ℝ) * scoreMapPenalty S

/-- Definitional equation for `gcnoSampleLoss`. -/
theorem gcnoSampleLoss_def {N_r N_t R_r R_t M : ℕ}
    (H H_soft : Matrix (Fin N_r) (Fin N_t) ℂ) (α : Fin M → ℝ) (dupPenalty offPenalty : ℝ)
    (S : Fin R_r → Fin R_t → ℝ) (ε : ℝ) :
    gcnoSampleLoss H H_soft α dupPenalty offPenalty S ε =
      Real.log (channelNMSE H H_soft ε + ε) + (4 / 100 : ℝ) * softPathCount α +
        (2 / 100 : ℝ) * dupPenalty + (1 / 10000 : ℝ) * offPenalty +
        (1 / 10000 : ℝ) * scoreMapPenalty S := by rfl

/-- Lower bound `Real.log ε ≤ gcnoSampleLoss ...` whenever `0 < ε` and all activity and
regularization penalties are nonnegative. -/
theorem gcnoSampleLoss_ge {N_r N_t R_r R_t M : ℕ} (H H_soft : Matrix (Fin N_r) (Fin N_t) ℂ)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m) {dupPenalty offPenalty : ℝ} (hdup : 0 ≤ dupPenalty)
    (hoff : 0 ≤ offPenalty) (S : Fin R_r → Fin R_t → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.log ε ≤ gcnoSampleLoss H H_soft α dupPenalty offPenalty S ε := by
  rw [gcnoSampleLoss_def]
  have hlog : Real.log ε ≤ Real.log (channelNMSE H H_soft ε + ε) :=
    Real.log_le_log hε (le_add_of_nonneg_left (channelNMSE_nonneg H H_soft hε.le))
  have hrate : 0 ≤ (4 / 100 : ℝ) * softPathCount α :=
    mul_nonneg (by norm_num) (softPathCount_nonneg hα)
  have hscore : 0 ≤ (1 / 10000 : ℝ) * scoreMapPenalty S :=
    mul_nonneg (by norm_num) (scoreMapPenalty_nonneg S)
  linarith

/-- Complete one-stage unsupervised GCNO training objective averaged over a batch of `B`
channels:
`L = E_H[log(NMSE(H, H_soft) + ε)] + 0.04 L_rate + 0.02 L_dup + 1e-4 L_off + 1e-4 L_score`. -/
noncomputable def gcnoTrainingLoss {N_r N_t R_r R_t B M : ℕ}
    (H H_soft : Fin B → Matrix (Fin N_r) (Fin N_t) ℂ)
    (α : Fin B → Fin M → ℝ) (dupPenalty offPenalty : Fin B → ℝ)
    (S : Fin B → Fin R_r → Fin R_t → ℝ) (ε : ℝ) : ℝ :=
  ((B : ℝ)⁻¹ * ∑ b : Fin B, Real.log (channelNMSE (H b) (H_soft b) ε + ε)) +
    (4 / 100 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, softPathCount (α b)) +
    (2 / 100 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, dupPenalty b) +
    (1 / 10000 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, offPenalty b) +
    (1 / 10000 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, scoreMapPenalty (S b))

/-- Definitional equation for `gcnoTrainingLoss`. -/
theorem gcnoTrainingLoss_def {N_r N_t R_r R_t B M : ℕ}
    (H H_soft : Fin B → Matrix (Fin N_r) (Fin N_t) ℂ)
    (α : Fin B → Fin M → ℝ) (dupPenalty offPenalty : Fin B → ℝ)
    (S : Fin B → Fin R_r → Fin R_t → ℝ) (ε : ℝ) :
    gcnoTrainingLoss H H_soft α dupPenalty offPenalty S ε =
      ((B : ℝ)⁻¹ * ∑ b : Fin B, Real.log (channelNMSE (H b) (H_soft b) ε + ε)) +
        (4 / 100 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, softPathCount (α b)) +
        (2 / 100 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, dupPenalty b) +
        (1 / 10000 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, offPenalty b) +
        (1 / 10000 : ℝ) * ((B : ℝ)⁻¹ * ∑ b : Fin B, scoreMapPenalty (S b)) := by rfl

/-- Batch expectation identity showing `gcnoTrainingLoss` equals the empirical mean of
`gcnoSampleLoss` across the `B` training channels. -/
theorem gcnoTrainingLoss_eq_mean_sampleLoss {N_r N_t R_r R_t B M : ℕ}
    (H H_soft : Fin B → Matrix (Fin N_r) (Fin N_t) ℂ)
    (α : Fin B → Fin M → ℝ) (dupPenalty offPenalty : Fin B → ℝ)
    (S : Fin B → Fin R_r → Fin R_t → ℝ) (ε : ℝ) :
    gcnoTrainingLoss H H_soft α dupPenalty offPenalty S ε =
      (B : ℝ)⁻¹ * ∑ b : Fin B,
        gcnoSampleLoss (H b) (H_soft b) (α b) (dupPenalty b) (offPenalty b) (S b) ε := by
  simp only [gcnoTrainingLoss_def, gcnoSampleLoss_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Batch lower bound `Real.log ε ≤ gcnoTrainingLoss ...` for any nonempty batch `1 ≤ B` and
stabilizer `0 < ε`. -/
theorem gcnoTrainingLoss_ge {N_r N_t R_r R_t B M : ℕ} (hB : 1 ≤ B)
    (H H_soft : Fin B → Matrix (Fin N_r) (Fin N_t) ℂ)
    {α : Fin B → Fin M → ℝ} (hα : ∀ b m, 0 ≤ α b m) {dupPenalty offPenalty : Fin B → ℝ}
    (hdup : ∀ b, 0 ≤ dupPenalty b) (hoff : ∀ b, 0 ≤ offPenalty b)
    (S : Fin B → Fin R_r → Fin R_t → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Real.log ε ≤ gcnoTrainingLoss H H_soft α dupPenalty offPenalty S ε := by
  rw [gcnoTrainingLoss_eq_mean_sampleLoss]
  have hsum : (∑ _b : Fin B, Real.log ε) ≤
      ∑ b : Fin B, gcnoSampleLoss (H b) (H_soft b) (α b) (dupPenalty b) (offPenalty b) (S b) ε :=
    Finset.sum_le_sum fun b _ ↦
      gcnoSampleLoss_ge (H b) (H_soft b) (hα b) (hdup b) (hoff b) (S b) hε
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  calc Real.log ε = (B : ℝ)⁻¹ * ((B : ℝ) * Real.log ε) := by
        rw [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
    _ = (B : ℝ)⁻¹ * ∑ _b : Fin B, Real.log ε := by simp
    _ ≤ (B : ℝ)⁻¹ * ∑ b : Fin B,
          gcnoSampleLoss (H b) (H_soft b) (α b) (dupPenalty b) (offPenalty b) (S b) ε :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hBpos.le)

end Papers.arxiv_2608_18522
