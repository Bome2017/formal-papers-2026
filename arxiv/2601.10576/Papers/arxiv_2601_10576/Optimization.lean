module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Siyu Miao, Shuhao Zeng,
   Fenghan Lin, Boya Di, "Achievable Degrees of Freedom Analysis and Optimization in Massive
   MIMO via Characteristic Mode Analysis", arXiv:2601.10576 (v1),
   https://arxiv.org/abs/2601.10576. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10576.DegreesOfFreedom
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Real.Sqrt

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Achievable DoF Maximization and CMA-GA Fitness Criterion

This module formalizes the mathematical definitions and analytical properties from Section IV
("Achievable DoF Maximization based on CMA Theory", Eqs. (33)–(37)) of `arXiv:2601.10576v1`,
including the Reconfigurable Holographic Surface (RHS) binary configuration space, the singular
values of the equivalent MIMO channel `H̃`, the SNR-thresholded effective Degrees of Freedom (DoF)
count, and the Characteristic Mode Analysis Genetic Algorithm (CMA-GA) singular-value dispersion
fitness function.

## Main declarations

- `rhsEquivalentChannel`: equivalent CMA MIMO channel matrix induced by transmit and receive RHS
  PIN-diode configurations via characteristic mode parameter mappings `f_T` and `f_R`
  (Eqs. (33)–(34d)).
- `IsBinaryRhsConfig`, `rhsJointConfig`, `isBinaryRhsConfig_rhsJointConfig_iff`: 1-bit binary
  PIN-diode configuration constraint `φ_i ∈ {0, 1}` and joint transceiver concatenation
  `φ = [φ_T; φ_R]` (Eqs. (34a)–(34b) and (35)).
- `channelSingularValues`: the `L_m = min L_T L_R` nonincreasing singular values
  `σ_0 ≥ σ_1 ≥ … ≥ σ_{L_m - 1} ≥ 0` of the equivalent channel `H̃ : Matrix (Fin L_R) (Fin L_T) ℂ`
  via `H̃.toEuclideanLin.singularValues`, with `card_pos_channelSingularValues_eq_achievableDoF`.
- `thresholdDoF`, `channelThresholdDoF`, `rhsThresholdDoF`: threshold-based effective DoF count
  `|{l | 0 < σ_l ∧ γ σ₀² ≤ σ_l²}|` (Eq. (36)), excluding zero-gain dead subchannels so that
  `channelThresholdDoF`, `rhsThresholdDoF` are bounded above unconditionally by `achievableDoF`,
  `channelDoF`, and `min(min L_T L_R, min n_T n_R)`, while agreeing with `|{l | γ σ₀² ≤ σ_l²}|`
  for every nonzero channel and positive threshold `γ > 0`.
- `meanSingularValue`, `cmaFitness`, `channelCmaFitness`, `rhsCmaFitness`: mean singular value
  `σ̄` and unnormalized CMA-GA fitness function `f_{CMA}(φ) = -√((1 / L_m) ∑_l (σ_l - σ̄)²)`
  (Eq. (37)), together with its positive 1-homogeneity (`cmaFitness_smul_of_nonneg`), conditional
  nonzero optimality (`rhsThresholdDoF_eq_min_of_rhsCmaFitness_eq_zero`), and counterexamples
  demonstrating its dead-channel global maximum (`cmaFitness_zeroChannel_counterexample`) and
  nonzero rank-1 vs. multi-stream inversion (`cmaFitness_nonzero_inversion_counterexample`).
- `normalizedCmaFitness`, `channelNormalizedCmaFitness`, `rhsNormalizedCmaFitness`:
  scale-invariant normalized dispersion fitness `-std(σ) / σ̄` (with `-√L_m` penalty on
  nonpositive-mean spectra), proving exact positive scale invariance, strict dominance of every
  nonzero channel over `H̃ = 0`, unconditional full-DoF attainment at zero dispersion, and order
  restoration on the rank-1 vs. multi-stream witness (`normalizedCmaFitness_resolves_inversion`).
- `nonvacuity_rhsOptimization`: concrete 2-port, 2-mode RHS transceiver system achieving
  `IsBinaryRhsConfig`, `rhsCmaFitness = 0`, `rhsNormalizedCmaFitness = 0`, and
  `rhsThresholdDoF = 2 = DoF_H = DoF_G`.

## Source correspondence

- Section IV-A & IV-B (`\label{sec::optimization}`, Eqs. (33)–(34d)): `rhsEquivalentChannel`,
  `IsBinaryRhsConfig`, `isBinaryRhsConfig_iff`, `isBinaryRhsConfig_zero`, `isBinaryRhsConfig_one`.
- Section IV-C1 (Eq. (35)): `rhsJointConfig`, `rhsJointConfig_def`, `rhsJointConfig_castAdd`,
  `rhsJointConfig_natAdd`, `isBinaryRhsConfig_rhsJointConfig_iff`.
- Section IV-C2 (Eqs. (36)–(37)):
  `channelSingularValues`, `channelSingularValues_nonneg`, `channelSingularValues_antitone`,
  `card_pos_channelSingularValues_eq_achievableDoF`, `thresholdDoF`, `channelThresholdDoF`,
  `rhsThresholdDoF`, `thresholdDoF_eq_card_filter_sq_of_pos`, `channelThresholdDoF_zero`,
  `channelThresholdDoF_le_achievableDoF`, `rhsThresholdDoF_le_achievableDoF`,
  `rhsThresholdDoF_le_channelDoF`, `rhsThresholdDoF_le_min`, `meanSingularValue`, `cmaFitness`,
  `channelCmaFitness`, `rhsCmaFitness`, `cmaFitness_smul_of_nonneg`, `cmaFitness_eq_zero_iff`,
  `thresholdDoF_eq_card_of_cmaFitness_eq_zero`, `rhsThresholdDoF_eq_min_of_rhsCmaFitness_eq_zero`,
  `cmaFitness_zeroChannel_counterexample`, `cmaFitness_nonzero_inversion_counterexample`,
  `normalizedCmaFitness`, `channelNormalizedCmaFitness`, `rhsNormalizedCmaFitness`,
  `normalizedCmaFitness_smul_of_pos`, `cmaFitness_le_iff_normalizedCmaFitness_le`,
  `normalizedCmaFitness_eq_zero_iff`, `channelNormalizedCmaFitness_zero_lt_of_ne_zero`,
  `rhsThresholdDoF_eq_min_of_rhsNormalizedCmaFitness_eq_zero`,
  `normalizedCmaFitness_resolves_inversion`, `nonvacuity_rhsOptimization`.

## Formalization Notes

- Display constraint (34b) (`\tag{\ref{equ::op2}b}`) prints
  `\bm{\phi}_R \in \{0,1\}^{L_T N_{L,R} \times 1}`, whereas the prose on line 537 and Eq. (35)
  specify `L_R N_{L,R}`; `IsBinaryRhsConfig` and `rhsJointConfig` use `M_R = L_R * N_{L,R}`.
- In Eq. (36), writing `\sigma_{DoF_H}^2 \ge \gamma \sigma_1^2` without
  `\sigma_l > 0` degenerates to `0 \ge 0` on the dead channel `\tilde{\mathbf{H}} = 0`;
  `thresholdDoF` includes `0 < sigma l` (equivalent to `\gamma \sigma_0^2 \le \sigma_l^2` whenever
  `\tilde{\mathbf{H}} \ne 0` and `\gamma > 0`, `thresholdDoF_eq_card_filter_sq_of_pos`) so that
  `channelThresholdDoF 0 gamma = 0` and all algebraic DoF upper bounds hold unconditionally.
- In Section IV-C2 (`\label{equ::fit}`, Eq. (37)), the unnormalized fitness
  `f_{CMA}(\phi) = -\mathrm{std}(\sigma)` is positively 1-homogeneous
  (`cmaFitness_smul_of_nonneg`), attains its global maximum `0` at `\tilde{\mathbf{H}} = 0` where
  `DoF_H = 0` (`cmaFitness_zeroChannel_counterexample`), and can rank a weak rank-1 nonzero
  channel strictly above a strong multi-stream channel
  (`cmaFitness_nonzero_inversion_counterexample`). Normalizing by the mean singular value
  (`normalizedCmaFitness`, or restricting comparisons to a fixed positive mean
  `cmaFitness_le_iff_normalizedCmaFitness_le`) restores scale invariance and strict preference for
  balanced nonzero spectra (`normalizedCmaFitness_resolves_inversion`).
-/

public section

namespace Papers.arxiv_2601_10576

open Matrix
open scoped ComplexOrder

/-! ### RHS binary configuration space and characteristic-mode channel parameterization -/

/-- Equivalent CMA MIMO channel matrix induced by transmit and receive RHS configurations
`phi_T` and `phi_R` via characteristic-mode parameter maps `f_T` and `f_R`
(Eqs. (33) and (34c)–(34d)). -/
noncomputable def rhsEquivalentChannel {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ) :
    Matrix (Fin L_R) (Fin L_T) ℂ :=
  let mT := f_T phi_T
  let mR := f_R phi_R
  cmaEquivalentChannel G mT.1 mT.2.1 mT.2.2 mR.1 mR.2.1 mR.2.2

/-- Definitional unfolding of `rhsEquivalentChannel`. -/
theorem rhsEquivalentChannel_def {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ) :
    rhsEquivalentChannel G f_T f_R phi_T phi_R =
      cmaEquivalentChannel G (f_T phi_T).1 (f_T phi_T).2.1 (f_T phi_T).2.2
        (f_R phi_R).1 (f_R phi_R).2.1 (f_R phi_R).2.2 := by
  rfl

/-- 1-bit binary PIN-diode configuration predicate `φ_i ∈ {0, 1}` for an RHS antenna with `M`
reconfigurable elements (Eqs. (34a)–(34b)). -/
def IsBinaryRhsConfig {M : ℕ} (phi : Fin M → ℤ) : Prop :=
  ∀ i : Fin M, phi i = 0 ∨ phi i = 1

/-- Definitional characterization of `IsBinaryRhsConfig`. -/
@[simp, grind =]
theorem isBinaryRhsConfig_iff {M : ℕ} (phi : Fin M → ℤ) :
    IsBinaryRhsConfig phi ↔ ∀ i : Fin M, phi i = 0 ∨ phi i = 1 :=
  Iff.rfl

/-- The all-off configuration `φ = 0` is a valid binary RHS configuration. -/
theorem isBinaryRhsConfig_zero (M : ℕ) :
    IsBinaryRhsConfig (0 : Fin M → ℤ) :=
  fun _ ↦ Or.inl rfl

/-- The all-on configuration `φ = 1` is a valid binary RHS configuration. -/
theorem isBinaryRhsConfig_one (M : ℕ) :
    IsBinaryRhsConfig (1 : Fin M → ℤ) :=
  fun _ ↦ Or.inr rfl

/-- Joint transceiver RHS configuration vector `φ = [φ_T; φ_R]` concatenating transmit and
receive PIN-diode state vectors (Eq. (35)). -/
def rhsJointConfig {M_T M_R : ℕ}
    (phi_T : Fin M_T → ℤ) (phi_R : Fin M_R → ℤ) : Fin (M_T + M_R) → ℤ :=
  Fin.append phi_T phi_R

/-- Definitional unfolding of `rhsJointConfig`. -/
theorem rhsJointConfig_def {M_T M_R : ℕ}
    (phi_T : Fin M_T → ℤ) (phi_R : Fin M_R → ℤ) :
    rhsJointConfig phi_T phi_R = Fin.append phi_T phi_R := by
  rfl

/-- Evaluation of `rhsJointConfig` on the transmit index block `Fin.castAdd M_R i`. -/
@[simp]
theorem rhsJointConfig_castAdd {M_T M_R : ℕ}
    (phi_T : Fin M_T → ℤ) (phi_R : Fin M_R → ℤ) (i : Fin M_T) :
    rhsJointConfig phi_T phi_R (Fin.castAdd M_R i) = phi_T i :=
  Fin.append_left phi_T phi_R i

/-- Evaluation of `rhsJointConfig` on the receive index block `Fin.natAdd M_T j`. -/
@[simp]
theorem rhsJointConfig_natAdd {M_T M_R : ℕ}
    (phi_T : Fin M_T → ℤ) (phi_R : Fin M_R → ℤ) (j : Fin M_R) :
    rhsJointConfig phi_T phi_R (Fin.natAdd M_T j) = phi_R j :=
  Fin.append_right phi_T phi_R j

/-- A joint transceiver configuration `φ = [φ_T; φ_R]` satisfies the binary PIN-diode constraint
iff both `φ_T` and `φ_R` satisfy the binary constraint (Eqs. (34a)–(34b) and (35)). -/
theorem isBinaryRhsConfig_rhsJointConfig_iff {M_T M_R : ℕ}
    (phi_T : Fin M_T → ℤ) (phi_R : Fin M_R → ℤ) :
    IsBinaryRhsConfig (rhsJointConfig phi_T phi_R) ↔
      IsBinaryRhsConfig phi_T ∧ IsBinaryRhsConfig phi_R := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa using h (Fin.castAdd M_R i)
    · simpa using h (Fin.natAdd M_T j)
  · rintro ⟨hT, hR⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hT i
    · simpa using hR j

/-! ### Singular values of the equivalent channel `H̃` -/

/-- Ordered singular values `σ_0 ≥ σ_1 ≥ … ≥ σ_{L_m - 1} ≥ 0` (`L_m = min L_T L_R`) of an
equivalent MIMO channel matrix `H̃ : Matrix (Fin L_R) (Fin L_T) ℂ` (Section IV-C2,
Eqs. (36)–(37)). -/
noncomputable def channelSingularValues {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) : Fin (min L_T L_R) → ℝ :=
  fun l ↦ H_tilde.toEuclideanLin.singularValues (l : ℕ)

/-- Definitional unfolding of `channelSingularValues`. -/
theorem channelSingularValues_def {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    channelSingularValues H_tilde =
      fun l : Fin (min L_T L_R) ↦ H_tilde.toEuclideanLin.singularValues (l : ℕ) := by
  rfl

/-- Every singular value of `H̃` is nonnegative. -/
theorem channelSingularValues_nonneg {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) (l : Fin (min L_T L_R)) :
    0 ≤ channelSingularValues H_tilde l :=
  H_tilde.toEuclideanLin.singularValues_nonneg (l : ℕ)

/-- The singular values of `H̃` are ordered in nonincreasing order `σ_0 ≥ σ_1 ≥ …`. -/
theorem channelSingularValues_antitone {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    Antitone (channelSingularValues H_tilde) :=
  fun _ _ h ↦ H_tilde.toEuclideanLin.singularValues_antitone h

/-- Positivity of `channelSingularValues H_tilde l` is equivalent to
`(l : ℕ) < achievableDoF H̃`. -/
theorem channelSingularValues_pos_iff_lt_achievableDoF {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) (l : Fin (min L_T L_R)) :
    0 < channelSingularValues H_tilde l ↔ (l : ℕ) < achievableDoF H_tilde := by
  rw [channelSingularValues_def, achievableDoF_eq_rank,
    LinearMap.singularValues_pos_iff_lt_finrank_range,
    Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- The number of strictly positive singular values among `channelSingularValues H̃` equals
`achievableDoF H̃`. -/
theorem card_pos_channelSingularValues_eq_achievableDoF {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    (Finset.univ.filter fun l : Fin (min L_T L_R) ↦
      0 < channelSingularValues H_tilde l).card = achievableDoF H_tilde := by
  have hrank_le : achievableDoF H_tilde ≤ min L_T L_R := by
    rw [achievableDoF_eq_rank]
    exact le_min (Matrix.rank_le_width H_tilde) (Matrix.rank_le_height H_tilde)
  have heq :
      (Finset.univ.filter fun l : Fin (min L_T L_R) ↦
        0 < channelSingularValues H_tilde l) =
        Finset.univ.filter fun l : Fin (min L_T L_R) ↦ (l : ℕ) < achievableDoF H_tilde := by
    ext l
    simp [channelSingularValues_pos_iff_lt_achievableDoF]
  rw [heq, Finset.card_filter]
  have hsum :
      (∑ l : Fin (min L_T L_R), if (l : ℕ) < achievableDoF H_tilde then 1 else 0) =
        (Finset.filter (fun k ↦ k < achievableDoF H_tilde) (Finset.range (min L_T L_R))).card := by
    rw [Finset.card_filter, Finset.sum_range]
  rw [hsum]
  have hsub :
      Finset.filter (fun k ↦ k < achievableDoF H_tilde) (Finset.range (min L_T L_R)) =
        Finset.range (achievableDoF H_tilde) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨lt_of_lt_of_le hk hrank_le, hk⟩⟩
  rw [hsub, Finset.card_range]

/-- When `0 < min L_T L_R`, the leading singular value `σ_0` is strictly positive iff `H̃ ≠ 0`. -/
theorem channelSingularValues_zero_pos_iff_ne_zero {L_T L_R : ℕ} (h : 0 < min L_T L_R)
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) :
    0 < channelSingularValues H_tilde ⟨0, h⟩ ↔ H_tilde ≠ 0 := by
  rw [channelSingularValues_pos_iff_lt_achievableDoF, achievableDoF_eq_rank]
  constructor
  · intro hr h0
    subst h0
    simp at hr
  · intro hne
    by_contra hr
    have hr0 : H_tilde.rank = 0 := Nat.eq_zero_of_not_pos hr
    have hlin0 : H_tilde.toEuclideanLin = 0 := by
      rw [← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero (R := ℂ),
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hr0]
    exact hne (Matrix.toEuclideanLin.injective (by simp [hlin0]))

/-! ### Threshold-based effective DoF criterion -/

/-- Threshold-based effective DoF count: the number of active subchannels `l : Fin L_m` with
`0 < σ_l` whose squared singular value satisfies `γ * σ₀² ≤ σ_l²` relative to the leading singular
value `σ₀` (Eq. (36)), returning `0` when `L_m = 0` or on the zero
spectrum. -/
noncomputable def thresholdDoF {L_m : ℕ} (sigma : Fin L_m → ℝ) (gamma : ℝ) : ℕ :=
  if h : 0 < L_m then
    (Finset.univ.filter fun l : Fin L_m ↦
      0 < sigma l ∧ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l) ^ 2).card
  else 0

/-- Threshold-based effective DoF of an equivalent MIMO channel matrix `H̃` at SNR threshold `γ`
(Eq. (36)). -/
noncomputable def channelThresholdDoF {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) (gamma : ℝ) : ℕ :=
  thresholdDoF (channelSingularValues H_tilde) gamma

/-- Threshold-based effective DoF induced by RHS configurations `(phi_T, phi_R)` at SNR threshold
`γ` (Eqs. (34) and (36)). -/
noncomputable def rhsThresholdDoF {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (gamma : ℝ) : ℕ :=
  channelThresholdDoF (rhsEquivalentChannel G f_T f_R phi_T phi_R) gamma

/-- When `L_m = 0`, `thresholdDoF` evaluates to `0`. -/
@[simp]
theorem thresholdDoF_zero (sigma : Fin 0 → ℝ) (gamma : ℝ) :
    thresholdDoF sigma gamma = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0)

/-- Explicit filter cardinality formula for `thresholdDoF` when `0 < L_m`. -/
theorem thresholdDoF_of_pos {L_m : ℕ} (h : 0 < L_m) (sigma : Fin L_m → ℝ) (gamma : ℝ) :
    thresholdDoF sigma gamma =
      (Finset.univ.filter fun l : Fin L_m ↦
        0 < sigma l ∧ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l) ^ 2).card := by
  simp [thresholdDoF, h]

/-- On any nonnegative spectrum with `0 < σ₀` and positive threshold `γ > 0`, `0 < σ_l` is
redundant and `thresholdDoF` equals the raw cardinality `|{l | γ σ₀² ≤ σ_l²}|` of Eq. (36). -/
theorem thresholdDoF_eq_card_filter_sq_of_pos {L_m : ℕ} (h : 0 < L_m)
    {sigma : Fin L_m → ℝ} (hnonneg : ∀ l : Fin L_m, 0 ≤ sigma l)
    (h0 : 0 < sigma ⟨0, h⟩) {gamma : ℝ} (hgamma : 0 < gamma) :
    thresholdDoF sigma gamma =
      (Finset.univ.filter fun l : Fin L_m ↦ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l) ^ 2).card := by
  rw [thresholdDoF_of_pos h]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hle
  have hpos_sq : 0 < (sigma l) ^ 2 := lt_of_lt_of_le (mul_pos hgamma (sq_pos_of_pos h0)) hle
  rcases lt_or_eq_of_le (hnonneg l) with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq] at hpos_sq
    norm_num at hpos_sq

/-- On the identically zero spectrum `0 : Fin L_m → ℝ`, `thresholdDoF` evaluates to `0` for every
threshold `γ`. -/
@[simp]
theorem thresholdDoF_zero_spectrum {L_m : ℕ} (gamma : ℝ) :
    thresholdDoF (0 : Fin L_m → ℝ) gamma = 0 := by
  by_cases h : 0 < L_m
  · rw [thresholdDoF_of_pos h]
    simp
  · rw [thresholdDoF, dite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- On the zero channel matrix `0 : Matrix (Fin L_R) (Fin L_T) ℂ`, `channelThresholdDoF` evaluates
to `0` for every threshold `γ`. -/
@[simp]
theorem channelThresholdDoF_zero {L_T L_R : ℕ} (gamma : ℝ) :
    channelThresholdDoF (0 : Matrix (Fin L_R) (Fin L_T) ℂ) gamma = 0 := by
  have hsv0 : channelSingularValues (0 : Matrix (Fin L_R) (Fin L_T) ℂ) = 0 := by
    ext l
    rw [channelSingularValues_def]
    simp
  rw [channelThresholdDoF, hsv0, thresholdDoF_zero_spectrum]

/-- The thresholded effective DoF never exceeds the total number of subchannels `L_m`. -/
theorem thresholdDoF_le {L_m : ℕ} (sigma : Fin L_m → ℝ) (gamma : ℝ) :
    thresholdDoF sigma gamma ≤ L_m := by
  by_cases h : 0 < L_m
  · rw [thresholdDoF_of_pos h]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin L_m)
  · rw [thresholdDoF, dite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Nat.zero_le L_m

/-- Unconditionally for any spectrum `sigma` and threshold `γ`, `thresholdDoF sigma gamma` is
bounded above by the number of strictly positive entries of `sigma`. -/
theorem thresholdDoF_le_card_pos {L_m : ℕ} (sigma : Fin L_m → ℝ) (gamma : ℝ) :
    thresholdDoF sigma gamma ≤ (Finset.univ.filter fun l : Fin L_m ↦ 0 < sigma l).card := by
  by_cases h : 0 < L_m
  · rw [thresholdDoF_of_pos h]
    refine Finset.card_le_card fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1⟩
  · rw [thresholdDoF, dite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Nat.zero_le _

/-- Unconditionally for every channel matrix `H̃` and threshold `γ`, the thresholded effective DoF
`channelThresholdDoF H̃ γ` never exceeds the algebraic achievable DoF `achievableDoF H̃`
(Eqs. (20) and (36)). -/
theorem channelThresholdDoF_le_achievableDoF {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) (gamma : ℝ) :
    channelThresholdDoF H_tilde gamma ≤ achievableDoF H_tilde :=
  (thresholdDoF_le_card_pos (channelSingularValues H_tilde) gamma).trans_eq
    (card_pos_channelSingularValues_eq_achievableDoF H_tilde)

/-- Unconditionally for every RHS equivalent channel and threshold `γ`, `rhsThresholdDoF` never
exceeds `achievableDoF` (Eqs. (20), (34), and (36)). -/
theorem rhsThresholdDoF_le_achievableDoF {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (gamma : ℝ) :
    rhsThresholdDoF G f_T f_R phi_T phi_R gamma ≤
      achievableDoF (rhsEquivalentChannel G f_T f_R phi_T phi_R) :=
  channelThresholdDoF_le_achievableDoF (rhsEquivalentChannel G f_T f_R phi_T phi_R) gamma

/-- Unconditional corollary combining `rhsThresholdDoF_le_achievableDoF` with Proposition 2: for
every RHS configuration and threshold `γ`, `rhsThresholdDoF` never exceeds the free-space channel
DoF `channelDoF G`. -/
theorem rhsThresholdDoF_le_channelDoF {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (gamma : ℝ) :
    rhsThresholdDoF G f_T f_R phi_T phi_R gamma ≤ channelDoF G := by
  refine (rhsThresholdDoF_le_achievableDoF G f_T f_R phi_T phi_R gamma).trans ?_
  rw [rhsEquivalentChannel_def]
  exact prop2_achievableDoF_le_channelDoF G
    (f_T phi_T).1 (f_T phi_T).2.1 (f_T phi_T).2.2
    (f_R phi_R).1 (f_R phi_R).2.1 (f_R phi_R).2.2

/-- Unconditional corollary combining `rhsThresholdDoF_le_achievableDoF` with Remark 1: for every
RHS configuration and threshold `γ`, `rhsThresholdDoF` never exceeds
`min(min L_T L_R, min n_T n_R)`. -/
theorem rhsThresholdDoF_le_min {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (gamma : ℝ) :
    rhsThresholdDoF G f_T f_R phi_T phi_R gamma ≤ min (min L_T L_R) (min n_T n_R) := by
  refine (rhsThresholdDoF_le_achievableDoF G f_T f_R phi_T phi_R gamma).trans ?_
  rw [rhsEquivalentChannel_def]
  exact remark1_achievableDoF_le_min G
    (f_T phi_T).1 (f_T phi_T).2.1 (f_T phi_T).2.2
    (f_R phi_R).1 (f_R phi_R).2.1 (f_R phi_R).2.2

/-- Under non-increasing singular value ordering (`Antitone sigma`), the active-subchannel
threshold predicate in `thresholdDoF` is downward-closed in the subchannel index `l`. -/
theorem thresholdDoF_of_antitone {L_m : ℕ} (h : 0 < L_m) {sigma : Fin L_m → ℝ}
    (hanti : Antitone sigma) (gamma : ℝ) {l₁ l₂ : Fin L_m} (hle : l₁ ≤ l₂)
    (hmem : 0 < sigma l₂ ∧ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l₂) ^ 2) :
    0 < sigma l₁ ∧ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l₁) ^ 2 :=
  ⟨lt_of_lt_of_le hmem.1 (hanti hle),
    hmem.2.trans (pow_le_pow_left₀ hmem.1.le (hanti hle) 2)⟩

/-! ### Mean singular value and CMA-GA fitness function -/

/-- Arithmetic mean `σ̄ = (1 / L_m) ∑_{l=1}^{L_m} σ_l` of the `L_m` singular values
(Eq. (37)). -/
noncomputable def meanSingularValue {L_m : ℕ} (sigma : Fin L_m → ℝ) : ℝ :=
  (∑ l : Fin L_m, sigma l) / (L_m : ℝ)

/-- Definitional unfolding of `meanSingularValue`. -/
theorem meanSingularValue_def {L_m : ℕ} (sigma : Fin L_m → ℝ) :
    meanSingularValue sigma = (∑ l : Fin L_m, sigma l) / (L_m : ℝ) := by
  rfl

/-- Linearity of `meanSingularValue` under scalar multiplication. -/
theorem meanSingularValue_smul {L_m : ℕ} (c : ℝ) (sigma : Fin L_m → ℝ) :
    meanSingularValue (c • sigma) = c * meanSingularValue sigma := by
  simp only [meanSingularValue_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- The mean singular value of a constant spectrum `l ↦ c` equals `c` whenever `0 < L_m`. -/
theorem meanSingularValue_const {L_m : ℕ} (h : 0 < L_m) (c : ℝ) :
    meanSingularValue (fun _ : Fin L_m ↦ c) = c := by
  have hL : (L_m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  simp [meanSingularValue_def, mul_div_cancel_left₀ c hL]

/-- CMA-GA fitness function `f_{CMA}(φ) = -√((1 / L_m) ∑_{l=1}^{L_m} (σ_l - σ̄)²)` defined as
the negated standard deviation of the equivalent channel's singular values
(Eq. (37)). -/
noncomputable def cmaFitness {L_m : ℕ} (sigma : Fin L_m → ℝ) : ℝ :=
  -Real.sqrt ((∑ l : Fin L_m, (sigma l - meanSingularValue sigma) ^ 2) / (L_m : ℝ))

/-- CMA-GA fitness score of an equivalent MIMO channel matrix `H̃`
(Eq. (37)). -/
noncomputable def channelCmaFitness {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) : ℝ :=
  cmaFitness (channelSingularValues H_tilde)

/-- CMA-GA fitness score `f_{CMA}(φ)` of a transceiver RHS configuration `(phi_T, phi_R)`
(Eqs. (34)–(35) and (37)). -/
noncomputable def rhsCmaFitness {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ) : ℝ :=
  channelCmaFitness (rhsEquivalentChannel G f_T f_R phi_T phi_R)

/-- Definitional unfolding of `cmaFitness`. -/
theorem cmaFitness_def {L_m : ℕ} (sigma : Fin L_m → ℝ) :
    cmaFitness sigma =
      -Real.sqrt ((∑ l : Fin L_m, (sigma l - meanSingularValue sigma) ^ 2) / (L_m : ℝ)) := by
  rfl

/-- Positive 1-homogeneity of the unnormalized fitness function `cmaFitness`: for any `c ≥ 0`,
scaling `sigma` by `c` scales `cmaFitness` by `c`. -/
theorem cmaFitness_smul_of_nonneg {L_m : ℕ} {c : ℝ} (hc : 0 ≤ c) (sigma : Fin L_m → ℝ) :
    cmaFitness (c • sigma) = c * cmaFitness sigma := by
  rw [cmaFitness_def, cmaFitness_def, meanSingularValue_smul]
  have hterm : ∀ l : Fin L_m,
      ((c • sigma) l - c * meanSingularValue sigma) ^ 2 =
        c ^ 2 * (sigma l - meanSingularValue sigma) ^ 2 := by
    intro l
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, mul_neg]

/-- The CMA-GA fitness score is always nonpositive (`f_{CMA} ≤ 0`). -/
theorem cmaFitness_nonpos {L_m : ℕ} (sigma : Fin L_m → ℝ) :
    cmaFitness sigma ≤ 0 :=
  neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- Any spectrum achieving `cmaFitness sigma₀ = 0` globally maximizes `cmaFitness`. -/
theorem cmaFitness_le_of_eq_zero {L_m : ℕ} (sigma sigma₀ : Fin L_m → ℝ)
    (h0 : cmaFitness sigma₀ = 0) :
    cmaFitness sigma ≤ cmaFitness sigma₀ := by
  rw [h0]
  exact cmaFitness_nonpos sigma

/-- For `0 < L_m`, `cmaFitness sigma = 0` if and only if every singular value equals the mean
singular value `meanSingularValue sigma` (Eq. (37)). -/
theorem cmaFitness_eq_zero_iff {L_m : ℕ} (h : 0 < L_m) (sigma : Fin L_m → ℝ) :
    cmaFitness sigma = 0 ↔ ∀ l : Fin L_m, sigma l = meanSingularValue sigma := by
  have hL_pos : (0 : ℝ) < (L_m : ℝ) := Nat.cast_pos.mpr h
  have hL_ne : (L_m : ℝ) ≠ 0 := hL_pos.ne'
  have hsum_nonneg : 0 ≤ ∑ l : Fin L_m, (sigma l - meanSingularValue sigma) ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hdiv_nonneg : 0 ≤ (∑ l : Fin L_m, (sigma l - meanSingularValue sigma) ^ 2) / (L_m : ℝ) :=
    div_nonneg hsum_nonneg hL_pos.le
  rw [cmaFitness_def, neg_eq_zero, Real.sqrt_eq_zero hdiv_nonneg, div_eq_zero_iff,
    or_iff_left hL_ne, Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- A constant singular value distribution `l ↦ c` achieves the optimal fitness score `0`. -/
theorem cmaFitness_eq_zero_of_const {L_m : ℕ} (sigma : Fin L_m → ℝ) (c : ℝ)
    (hconst : ∀ l : Fin L_m, sigma l = c) :
    cmaFitness sigma = 0 := by
  by_cases h : 0 < L_m
  · rw [cmaFitness_eq_zero_iff h]
    have hsigma : sigma = fun _ : Fin L_m ↦ c := funext hconst
    intro l
    rw [hconst l, hsigma, meanSingularValue_const h c]
  · obtain rfl := Nat.eq_zero_of_not_pos h
    simp [cmaFitness_def]

/-- Analytical link between Eqs. (36) and (37): when `0 < L_m`, a perfectly balanced singular
value distribution (`cmaFitness sigma = 0`) with strictly positive leading singular value
`0 < σ₀` achieves the maximum possible thresholded DoF `L_m` for every threshold `γ ≤ 1`. -/
theorem thresholdDoF_eq_card_of_cmaFitness_eq_zero {L_m : ℕ} (h : 0 < L_m)
    (sigma : Fin L_m → ℝ) (gamma : ℝ)
    (hfit : cmaFitness sigma = 0) (h0 : 0 < sigma ⟨0, h⟩) (hgamma : gamma ≤ 1) :
    thresholdDoF sigma gamma = L_m := by
  have hbal : ∀ l : Fin L_m, sigma l = meanSingularValue sigma :=
    (cmaFitness_eq_zero_iff h sigma).mp hfit
  have heq0 : ∀ l : Fin L_m, sigma l = sigma ⟨0, h⟩ := fun l ↦
    (hbal l).trans (hbal ⟨0, h⟩).symm
  rw [thresholdDoF_of_pos h]
  have hfilt :
      (Finset.univ.filter fun l : Fin L_m ↦
        0 < sigma l ∧ gamma * (sigma ⟨0, h⟩) ^ 2 ≤ (sigma l) ^ 2) = Finset.univ := by
    refine Finset.filter_eq_self.mpr fun l _ ↦ ?_
    rw [heq0 l]
    exact ⟨h0, by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hgamma (sq_pos_of_pos h0).le⟩
  rw [hfilt, Finset.card_fin]

/-- Channel-level analytical link between Eqs. (36) and (37): for any nonzero RHS equivalent
channel (`H̃ ≠ 0`) achieving optimal CMA-GA fitness `rhsCmaFitness = 0`, the thresholded
effective DoF attains its maximum possible value `min L_T L_R` for every threshold `γ ≤ 1`. -/
theorem rhsThresholdDoF_eq_min_of_rhsCmaFitness_eq_zero {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (hne : rhsEquivalentChannel G f_T f_R phi_T phi_R ≠ 0)
    (hfit : rhsCmaFitness G f_T f_R phi_T phi_R = 0)
    (gamma : ℝ) (hgamma : gamma ≤ 1) :
    rhsThresholdDoF G f_T f_R phi_T phi_R gamma = min L_T L_R := by
  have hL : 0 < min L_T L_R := by
    by_contra h0
    have hmin0 : min L_T L_R = 0 := Nat.eq_zero_of_not_pos h0
    rcases Nat.min_eq_zero_iff.mp hmin0 with rfl | rfl
    · exact hne (Subsingleton.elim _ _)
    · exact hne (Subsingleton.elim _ _)
  have h0 : 0 < channelSingularValues (rhsEquivalentChannel G f_T f_R phi_T phi_R) ⟨0, hL⟩ :=
    (channelSingularValues_zero_pos_iff_ne_zero hL _).mpr hne
  exact thresholdDoF_eq_card_of_cmaFitness_eq_zero hL _ gamma hfit h0 hgamma

/-! ### Counterexamples to unnormalized `cmaFitness` & scale-invariant normalized dispersion -/

private theorem channelSingularValues_diagonal {n : ℕ} (d : Fin n → ℝ)
    (hd_nonneg : ∀ i : Fin n, 0 ≤ d i) (hd_anti : Antitone d) :
    channelSingularValues (Matrix.diagonal (fun i : Fin n ↦ (d i : ℂ))) =
      fun l : Fin (min n n) ↦ d ⟨l.1, lt_of_lt_of_le l.2 (Nat.min_le_left n n)⟩ := by
  ext l
  rw [channelSingularValues_def]
  have hdiag :
      (Matrix.diagonal (fun i : Fin n ↦ (d i : ℂ))).toEuclideanLin =
        Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
          (Matrix.diagonal (fun i : Fin n ↦ (d i : ℂ))) := by
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]
  dsimp only
  rw [hdiag]
  let l' : Fin n := ⟨l.1, lt_of_lt_of_le l.2 (Nat.min_le_left n n)⟩
  have hnorm : ∀ i : Fin n, ‖(d i : ℂ)‖ = d i := fun i ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hd_nonneg i)]
  have hanti' : Antitone (fun i : Fin n ↦ ‖(d i : ℂ)‖) := by
    intro i j hij
    dsimp only
    rw [hnorm i, hnorm j]
    exact hd_anti hij
  exact (Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ)
    (fun i : Fin n ↦ (d i : ℂ)) (Equiv.refl (Fin n)) hanti' l').trans (hnorm l')

private theorem channelSingularValues_strong4 :
    channelSingularValues
      (Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))) =
        (![10, 9, 8, 1] : Fin 4 → ℝ) := by
  refine (channelSingularValues_diagonal (![10, 9, 8, 1] : Fin 4 → ℝ) ?_ ?_).trans rfl
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

private theorem channelSingularValues_weak4 :
    channelSingularValues
      (Matrix.diagonal (fun i : Fin 4 ↦ ((![1 / 10, 0, 0, 0] : Fin 4 → ℝ) i : ℂ))) =
        (![1 / 10, 0, 0, 0] : Fin 4 → ℝ) := by
  refine (channelSingularValues_diagonal (![1 / 10, 0, 0, 0] : Fin 4 → ℝ) ?_ ?_).trans rfl
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

private theorem cmaFitness_strong4 :
    cmaFitness (L_m := 4) (![10, 9, 8, 1] : Fin 4 → ℝ) = -Real.sqrt (25 / 2) := by
  rw [cmaFitness_def]
  have hmean : meanSingularValue (L_m := 4) (![10, 9, 8, 1] : Fin 4 → ℝ) = 7 := by
    rw [meanSingularValue_def, Fin.sum_univ_four]
    norm_num
  rw [hmean, Fin.sum_univ_four]
  congr 2
  norm_num

private theorem channelCmaFitness_strong4 :
    channelCmaFitness
      (Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))) =
        -Real.sqrt (25 / 2) := by
  let H_s : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))
  change cmaFitness (L_m := 4) (channelSingularValues H_s) = -Real.sqrt (25 / 2)
  rw [show channelSingularValues H_s = (![10, 9, 8, 1] : Fin 4 → ℝ) from
    channelSingularValues_strong4]
  exact cmaFitness_strong4

/-- Counterexample 1 to the unnormalized Eq. (37) monotonicity claim in Section IV-C2: on `4 × 4`
channels (`L_T = L_R = 4`, 3 dB threshold `γ = 1 / 2`), the dead
zero channel `H_zero = 0` achieves the global maximum `channelCmaFitness H_zero = 0`
(`∀ H, channelCmaFitness H ≤ channelCmaFitness H_zero`) despite having `achievableDoF H_zero = 0`
and `channelThresholdDoF H_zero (1 / 2) = 0`, strictly outscoring the full-rank multi-stream
channel `H_strong = diagonal ![10, 9, 8, 1]` (`achievableDoF = 4`, `channelThresholdDoF = 3`). -/
theorem cmaFitness_zeroChannel_counterexample :
    let H_zero : Matrix (Fin 4) (Fin 4) ℂ := 0
    let H_strong : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))
    channelCmaFitness H_zero = 0 ∧
      (∀ H : Matrix (Fin 4) (Fin 4) ℂ, channelCmaFitness H ≤ channelCmaFitness H_zero) ∧
      achievableDoF H_zero = 0 ∧
      channelThresholdDoF H_zero (1 / 2) = 0 ∧
      achievableDoF H_strong = 4 ∧
      channelThresholdDoF H_strong (1 / 2) = 3 ∧
      channelCmaFitness H_strong < channelCmaFitness H_zero := by
  intro H_zero H_strong
  have hsv_zero : channelSingularValues H_zero = 0 := by
    ext l
    rw [channelSingularValues_def]
    simp [H_zero]
  have hfit_zero : channelCmaFitness H_zero = 0 := by
    change cmaFitness (channelSingularValues H_zero) = 0
    rw [hsv_zero]
    exact cmaFitness_eq_zero_of_const 0 0 fun _ ↦ rfl
  have hmax_zero : ∀ H : Matrix (Fin 4) (Fin 4) ℂ,
      channelCmaFitness H ≤ channelCmaFitness H_zero := fun H ↦
    cmaFitness_le_of_eq_zero (channelSingularValues H) (channelSingularValues H_zero) hfit_zero
  have hdof_zero : achievableDoF H_zero = 0 := by
    rw [achievableDoF_eq_rank]
    simp [H_zero]
  have htdof_zero : channelThresholdDoF H_zero (1 / 2) = 0 :=
    channelThresholdDoF_zero (1 / 2)
  let d_strong : Fin 4 → ℝ := ![10, 9, 8, 1]
  have hsv_strong : channelSingularValues H_strong = d_strong := channelSingularValues_strong4
  have hdof_strong : achievableDoF H_strong = 4 := by
    rw [← card_pos_channelSingularValues_eq_achievableDoF]
    change (Finset.univ.filter fun l : Fin 4 ↦ 0 < channelSingularValues H_strong l).card = 4
    rw [hsv_strong]
    have hfilt : (Finset.univ.filter fun l : Fin 4 ↦ 0 < d_strong l) = Finset.univ := by
      refine Finset.filter_eq_self.mpr fun l _ ↦ ?_
      fin_cases l <;> norm_num [d_strong]
    rw [hfilt]
    rfl
  have htdof_strong : channelThresholdDoF H_strong (1 / 2) = 3 := by
    change thresholdDoF (L_m := 4) (channelSingularValues H_strong) (1 / 2) = 3
    rw [hsv_strong, thresholdDoF_of_pos (by decide : 0 < 4)]
    have hfilt :
        (Finset.univ.filter fun l : Fin 4 ↦
          0 < d_strong l ∧ (1 / 2 : ℝ) * (d_strong ⟨0, by decide⟩) ^ 2 ≤ (d_strong l) ^ 2) =
          ({0, 1, 2} : Finset (Fin 4)) := by
      ext l
      fin_cases l <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.isValue, d_strong] <;>
        norm_num
    rw [hfilt]
    decide
  have hlt : channelCmaFitness H_strong < channelCmaFitness H_zero := by
    rw [channelCmaFitness_strong4, hfit_zero, neg_lt_zero]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hfit_zero, hmax_zero, hdof_zero, htdof_zero, hdof_strong, htdof_strong, hlt⟩

/-- Counterexample 2 to the unnormalized Eq. (37) monotonicity claim in Section IV-C2: even among
nonzero `4 × 4` channels (`L_T = L_R = 4`, `γ = 1 / 2`), a tiny
rank-1 channel `H_weak = diagonal ![1 / 10, 0, 0, 0]` (`achievableDoF = 1`,
`channelThresholdDoF = 1`) achieves strictly higher `channelCmaFitness` than the full-rank
multi-stream channel `H_strong = diagonal ![10, 9, 8, 1]` (`achievableDoF = 4`,
`channelThresholdDoF = 3`). -/
theorem cmaFitness_nonzero_inversion_counterexample :
    let H_weak : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal (fun i : Fin 4 ↦ ((![1 / 10, 0, 0, 0] : Fin 4 → ℝ) i : ℂ))
    let H_strong : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))
    H_weak ≠ 0 ∧
      H_strong ≠ 0 ∧
      achievableDoF H_weak = 1 ∧
      achievableDoF H_strong = 4 ∧
      channelThresholdDoF H_weak (1 / 2) = 1 ∧
      channelThresholdDoF H_strong (1 / 2) = 3 ∧
      channelCmaFitness H_strong < channelCmaFitness H_weak := by
  intro H_weak H_strong
  obtain ⟨_, _, _, _, hdof_strong, htdof_strong, _⟩ := cmaFitness_zeroChannel_counterexample
  let d_weak : Fin 4 → ℝ := ![1 / 10, 0, 0, 0]
  have hne_weak : H_weak ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) h0
    simp [H_weak] at h00
  have hne_strong : H_strong ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) h0
    simp [H_strong] at h00
  have hsv_weak : channelSingularValues H_weak = d_weak := channelSingularValues_weak4
  have hdof_weak : achievableDoF H_weak = 1 := by
    rw [← card_pos_channelSingularValues_eq_achievableDoF]
    change (Finset.univ.filter fun l : Fin 4 ↦ 0 < channelSingularValues H_weak l).card = 1
    rw [hsv_weak]
    have hfilt : (Finset.univ.filter fun l : Fin 4 ↦ 0 < d_weak l) = ({0} : Finset (Fin 4)) := by
      ext l
      fin_cases l <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.isValue,
          d_weak] <;>
        norm_num
    rw [hfilt]
    decide
  have htdof_weak : channelThresholdDoF H_weak (1 / 2) = 1 := by
    change thresholdDoF (L_m := 4) (channelSingularValues H_weak) (1 / 2) = 1
    rw [hsv_weak, thresholdDoF_of_pos (by decide : 0 < 4)]
    have hfilt :
        (Finset.univ.filter fun l : Fin 4 ↦
          0 < d_weak l ∧ (1 / 2 : ℝ) * (d_weak ⟨0, by decide⟩) ^ 2 ≤ (d_weak l) ^ 2) =
          ({0} : Finset (Fin 4)) := by
      ext l
      fin_cases l <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.isValue,
          d_weak] <;>
        norm_num
    rw [hfilt]
    decide
  have hfit_weak : channelCmaFitness H_weak = -Real.sqrt (3 / 1600) := by
    change cmaFitness (L_m := 4) (channelSingularValues H_weak) = -Real.sqrt (3 / 1600)
    rw [hsv_weak, cmaFitness_def]
    have hmean : meanSingularValue (L_m := 4) d_weak = 1 / 40 := by
      rw [meanSingularValue_def, Fin.sum_univ_four]
      norm_num [d_weak]
    rw [hmean, Fin.sum_univ_four]
    congr 2
    norm_num [d_weak]
  have hlt : channelCmaFitness H_strong < channelCmaFitness H_weak := by
    rw [channelCmaFitness_strong4, hfit_weak, neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hne_weak, hne_strong, hdof_weak, hdof_strong, htdof_weak, htdof_strong, hlt⟩

/-- Scale-invariant normalized CMA-GA fitness (negated coefficient of variation
`cmaFitness sigma / meanSingularValue sigma` when `0 < meanSingularValue sigma`, and penalty
`-Real.sqrt L_m` on nonpositive-mean / zero spectra), remedying the positive 1-homogeneity and
dead-channel global maximum of Eq. (37). -/
noncomputable def normalizedCmaFitness {L_m : ℕ} (sigma : Fin L_m → ℝ) : ℝ :=
  if 0 < meanSingularValue sigma then
    cmaFitness sigma / meanSingularValue sigma
  else
    -Real.sqrt (L_m : ℝ)

/-- Scale-invariant normalized CMA-GA fitness of an equivalent MIMO channel matrix `H̃`. -/
noncomputable def channelNormalizedCmaFitness {L_T L_R : ℕ}
    (H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ) : ℝ :=
  normalizedCmaFitness (channelSingularValues H_tilde)

/-- Scale-invariant normalized CMA-GA fitness of a transceiver RHS configuration
`(phi_T, phi_R)`. -/
noncomputable def rhsNormalizedCmaFitness {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ) : ℝ :=
  channelNormalizedCmaFitness (rhsEquivalentChannel G f_T f_R phi_T phi_R)

/-- Definitional unfolding of `normalizedCmaFitness`. -/
theorem normalizedCmaFitness_def {L_m : ℕ} (sigma : Fin L_m → ℝ) :
    normalizedCmaFitness sigma =
      if 0 < meanSingularValue sigma then
        cmaFitness sigma / meanSingularValue sigma
      else
        -Real.sqrt (L_m : ℝ) := by
  rfl

/-- `normalizedCmaFitness` is nonpositive for every spectrum `sigma`. -/
theorem normalizedCmaFitness_nonpos {L_m : ℕ} (sigma : Fin L_m → ℝ) :
    normalizedCmaFitness sigma ≤ 0 := by
  rw [normalizedCmaFitness_def]
  split_ifs with hmean
  · exact div_nonpos_of_nonpos_of_nonneg (cmaFitness_nonpos sigma) hmean.le
  · exact neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- Exact positive scale invariance: for every `c > 0` and spectrum `sigma`,
`normalizedCmaFitness (c • sigma) = normalizedCmaFitness sigma`. -/
theorem normalizedCmaFitness_smul_of_pos {L_m : ℕ} {c : ℝ} (hc : 0 < c)
    (sigma : Fin L_m → ℝ) :
    normalizedCmaFitness (c • sigma) = normalizedCmaFitness sigma := by
  rw [normalizedCmaFitness_def, normalizedCmaFitness_def, meanSingularValue_smul,
    cmaFitness_smul_of_nonneg hc.le]
  by_cases hmean : 0 < meanSingularValue sigma
  · have hcmean : 0 < c * meanSingularValue sigma := mul_pos hc hmean
    simp only [hmean, hcmean, ↓reduceIte]
    exact mul_div_mul_left (cmaFitness sigma) (meanSingularValue sigma) hc.ne'
  · have hcmean : ¬ 0 < c * meanSingularValue sigma := fun h ↦
      hmean ((mul_pos_iff_of_pos_left hc).mp h)
    simp only [hmean, hcmean, ↓reduceIte]

/-- Fixed-mean order equivalence: on any constant positive-mean slice
`meanSingularValue sigma₁ = meanSingularValue sigma₂ > 0`, maximizing unnormalized `cmaFitness`
is equivalent to maximizing `normalizedCmaFitness`. -/
theorem cmaFitness_le_iff_normalizedCmaFitness_le {L_m : ℕ}
    {sigma₁ sigma₂ : Fin L_m → ℝ}
    (hpos : 0 < meanSingularValue sigma₁)
    (heq : meanSingularValue sigma₁ = meanSingularValue sigma₂) :
    cmaFitness sigma₁ ≤ cmaFitness sigma₂ ↔
      normalizedCmaFitness sigma₁ ≤ normalizedCmaFitness sigma₂ := by
  rw [normalizedCmaFitness_def, normalizedCmaFitness_def]
  simp only [← heq, hpos, ↓reduceIte, div_le_div_iff_of_pos_right hpos]

/-- For `0 < L_m`, `normalizedCmaFitness sigma = 0` if and only if `0 < meanSingularValue sigma`
and all entries of `sigma` equal `meanSingularValue sigma` (strictly excluding `sigma = 0`). -/
theorem normalizedCmaFitness_eq_zero_iff {L_m : ℕ} (h : 0 < L_m) (sigma : Fin L_m → ℝ) :
    normalizedCmaFitness sigma = 0 ↔
      0 < meanSingularValue sigma ∧ ∀ l : Fin L_m, sigma l = meanSingularValue sigma := by
  rw [normalizedCmaFitness_def]
  split_ifs with hmean
  · rw [div_eq_zero_iff, or_iff_left hmean.ne', cmaFitness_eq_zero_iff h]
    exact ⟨fun hall ↦ ⟨hmean, hall⟩, fun ⟨_, hall⟩ ↦ hall⟩
  · have hneg : -Real.sqrt (L_m : ℝ) ≠ 0 :=
      neg_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h)).ne'
    exact ⟨fun h0 ↦ absurd h0 hneg, fun ⟨hp, _⟩ ↦ absurd hp hmean⟩

/-- Every nonzero MIMO channel `H̃ ≠ 0` achieves strictly higher `channelNormalizedCmaFitness`
than the dead zero channel `0`. -/
theorem channelNormalizedCmaFitness_zero_lt_of_ne_zero {L_T L_R : ℕ}
    {H_tilde : Matrix (Fin L_R) (Fin L_T) ℂ} (hne : H_tilde ≠ 0) :
    channelNormalizedCmaFitness (0 : Matrix (Fin L_R) (Fin L_T) ℂ) <
      channelNormalizedCmaFitness H_tilde := by
  set L_m : ℕ := min L_T L_R
  have hL : 0 < L_m := by
    by_contra h0
    have hmin0 : min L_T L_R = 0 := Nat.eq_zero_of_not_pos h0
    rcases Nat.min_eq_zero_iff.mp hmin0 with rfl | rfl
    · exact hne (Subsingleton.elim _ _)
    · exact hne (Subsingleton.elim _ _)
  let sigma : Fin L_m → ℝ := channelSingularValues H_tilde
  have h0_pos : 0 < sigma ⟨0, hL⟩ := (channelSingularValues_zero_pos_iff_ne_zero hL H_tilde).mpr hne
  have hnonneg : ∀ l : Fin L_m, 0 ≤ sigma l := channelSingularValues_nonneg H_tilde
  have hL_pos : (0 : ℝ) < (L_m : ℝ) := Nat.cast_pos.mpr hL
  have hsum_pos : 0 < ∑ l : Fin L_m, sigma l :=
    Finset.sum_pos' (fun l _ ↦ hnonneg l) ⟨⟨0, hL⟩, Finset.mem_univ _, h0_pos⟩
  have hmean_pos : 0 < meanSingularValue sigma := by
    rw [meanSingularValue_def]
    exact div_pos hsum_pos hL_pos
  have hsv_zero : channelSingularValues (0 : Matrix (Fin L_R) (Fin L_T) ℂ) = 0 := by
    ext l
    rw [channelSingularValues_def]
    simp
  have hzero_val :
      channelNormalizedCmaFitness (0 : Matrix (Fin L_R) (Fin L_T) ℂ) =
        -Real.sqrt (L_m : ℝ) := by
    change normalizedCmaFitness (L_m := L_m) (channelSingularValues 0) = -Real.sqrt (L_m : ℝ)
    rw [hsv_zero, normalizedCmaFitness_def]
    have hm0 : meanSingularValue (0 : Fin L_m → ℝ) = 0 := by
      simp [meanSingularValue_def]
    rw [hm0]
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl 0)
    · rfl
  have hH_val :
      channelNormalizedCmaFitness H_tilde = cmaFitness sigma / meanSingularValue sigma := by
    change normalizedCmaFitness sigma = cmaFitness sigma / meanSingularValue sigma
    rw [normalizedCmaFitness_def]
    simp only [hmean_pos, ↓reduceIte]
  rw [hzero_val, hH_val, cmaFitness_def, neg_div, neg_lt_neg_iff,
    div_lt_iff₀ hmean_pos]
  set μ := meanSingularValue sigma
  have hsum_eq : (∑ l : Fin L_m, sigma l) = (L_m : ℝ) * μ := by
    dsimp only [μ]
    rw [meanSingularValue_def]
    exact (mul_div_cancel₀ _ hL_pos.ne').symm
  have hsq_le :
      (∑ l : Fin L_m, (sigma l) ^ 2) ≤ (L_m : ℝ) ^ 2 * μ ^ 2 := by
    calc (∑ l : Fin L_m, (sigma l) ^ 2)
        ≤ ∑ l : Fin L_m, ((L_m : ℝ) * μ) * sigma l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hle : sigma l ≤ ∑ k : Fin L_m, sigma k :=
            Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ l)
          rw [hsum_eq] at hle
          nlinarith [hnonneg l]
      _ = ((L_m : ℝ) * μ) * ∑ l : Fin L_m, sigma l :=
          (Finset.mul_sum _ _ _).symm
      _ = (L_m : ℝ) ^ 2 * μ ^ 2 := by
          rw [hsum_eq]
          ring
  have hexpand :
      (∑ l : Fin L_m, (sigma l - μ) ^ 2) =
        (∑ l : Fin L_m, (sigma l) ^ 2) - (L_m : ℝ) * μ ^ 2 := by
    have h1 : ∀ l : Fin L_m,
        (sigma l - μ) ^ 2 = (sigma l) ^ 2 - 2 * μ * sigma l + μ ^ 2 := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar_lt :
      (∑ l : Fin L_m, (sigma l - μ) ^ 2) / (L_m : ℝ) <
        (L_m : ℝ) * μ ^ 2 := by
    rw [div_lt_iff₀ hL_pos]
    have hpos_term : 0 < (L_m : ℝ) * μ ^ 2 := mul_pos hL_pos (sq_pos_of_pos hmean_pos)
    linarith
  calc Real.sqrt ((∑ l : Fin L_m, (sigma l - μ) ^ 2) / (L_m : ℝ))
      < Real.sqrt ((L_m : ℝ) * μ ^ 2) :=
        Real.sqrt_lt_sqrt
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hL_pos.le) hvar_lt
    _ = Real.sqrt (L_m : ℝ) * μ := by
        rw [Real.sqrt_mul hL_pos.le, Real.sqrt_sq hmean_pos.le]

/-- Unconditional optimality of `rhsNormalizedCmaFitness`: when `0 < min L_T L_R`, achieving
`rhsNormalizedCmaFitness = 0` automatically forces `rhsEquivalentChannel ≠ 0`, full algebraic DoF
`achievableDoF = min L_T L_R`, and full thresholded DoF `rhsThresholdDoF = min L_T L_R` for every
threshold `γ ≤ 1` (without requiring an external `H̃ ≠ 0` hypothesis). -/
theorem rhsThresholdDoF_eq_min_of_rhsNormalizedCmaFitness_eq_zero
    {N_T N_R n_T n_R L_T L_R N_LT N_LR : ℕ}
    (G : Matrix (Fin (3 * N_R)) (Fin (3 * N_T)) ℂ)
    (f_T : (Fin (L_T * N_LT) → ℤ) →
      Matrix (Fin (3 * N_T)) (Fin n_T) ℂ × (Fin n_T → ℝ) × Matrix (Fin n_T) (Fin L_T) ℂ)
    (f_R : (Fin (L_R * N_LR) → ℤ) →
      Matrix (Fin (3 * N_R)) (Fin n_R) ℂ × (Fin n_R → ℝ) × Matrix (Fin n_R) (Fin L_R) ℂ)
    (phi_T : Fin (L_T * N_LT) → ℤ)
    (phi_R : Fin (L_R * N_LR) → ℤ)
    (hL : 0 < min L_T L_R)
    (hfit : rhsNormalizedCmaFitness G f_T f_R phi_T phi_R = 0)
    (gamma : ℝ) (hgamma : gamma ≤ 1) :
    rhsEquivalentChannel G f_T f_R phi_T phi_R ≠ 0 ∧
      achievableDoF (rhsEquivalentChannel G f_T f_R phi_T phi_R) = min L_T L_R ∧
      rhsThresholdDoF G f_T f_R phi_T phi_R gamma = min L_T L_R := by
  set H_tilde := rhsEquivalentChannel G f_T f_R phi_T phi_R
  obtain ⟨hmean_pos, hall⟩ :=
    (normalizedCmaFitness_eq_zero_iff hL (channelSingularValues H_tilde)).mp hfit
  have h0_pos : 0 < channelSingularValues H_tilde ⟨0, hL⟩ := by
    rw [hall ⟨0, hL⟩]
    exact hmean_pos
  have hne : H_tilde ≠ 0 := (channelSingularValues_zero_pos_iff_ne_zero hL H_tilde).mp h0_pos
  have hcma0 : rhsCmaFitness G f_T f_R phi_T phi_R = 0 :=
    (cmaFitness_eq_zero_iff hL (channelSingularValues H_tilde)).mpr hall
  have htdof : rhsThresholdDoF G f_T f_R phi_T phi_R gamma = min L_T L_R :=
    rhsThresholdDoF_eq_min_of_rhsCmaFitness_eq_zero G f_T f_R phi_T phi_R hne hcma0 gamma hgamma
  have hadof : achievableDoF H_tilde = min L_T L_R := by
    refine le_antisymm ?_ ?_
    · rw [achievableDoF_eq_rank]
      exact le_min (Matrix.rank_le_width H_tilde) (Matrix.rank_le_height H_tilde)
    · have hle := rhsThresholdDoF_le_achievableDoF G f_T f_R phi_T phi_R gamma
      rwa [htdof] at hle
  exact ⟨hne, hadof, htdof⟩

/-- Resolution of the counterexample ordering by `channelNormalizedCmaFitness`: on the `4 × 4`
channels `H_zero = 0`, `H_weak = diagonal ![1 / 10, 0, 0, 0]`, and
`H_strong = diagonal ![10, 9, 8, 1]`, `channelNormalizedCmaFitness` strictly orders
`H_zero < H_weak < H_strong`, matching both `achievableDoF` (`0 < 1 < 4`) and
`channelThresholdDoF` at `γ = 1 / 2` (`0 < 1 < 3`). -/
theorem normalizedCmaFitness_resolves_inversion :
    let H_zero : Matrix (Fin 4) (Fin 4) ℂ := 0
    let H_weak : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal (fun i : Fin 4 ↦ ((![1 / 10, 0, 0, 0] : Fin 4 → ℝ) i : ℂ))
    let H_strong : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal (fun i : Fin 4 ↦ ((![10, 9, 8, 1] : Fin 4 → ℝ) i : ℂ))
    channelNormalizedCmaFitness H_zero < channelNormalizedCmaFitness H_weak ∧
      channelNormalizedCmaFitness H_weak < channelNormalizedCmaFitness H_strong := by
  intro H_zero H_weak H_strong
  obtain ⟨hne_weak, _, _, _, _, _, _⟩ := cmaFitness_nonzero_inversion_counterexample
  have h0_lt_weak : channelNormalizedCmaFitness H_zero < channelNormalizedCmaFitness H_weak :=
    channelNormalizedCmaFitness_zero_lt_of_ne_zero hne_weak
  let d_weak : Fin 4 → ℝ := ![1 / 10, 0, 0, 0]
  let d_strong : Fin 4 → ℝ := ![10, 9, 8, 1]
  have hsv_weak : channelSingularValues H_weak = d_weak := channelSingularValues_weak4
  have hsv_strong : channelSingularValues H_strong = d_strong := channelSingularValues_strong4
  have hmean_weak : meanSingularValue (L_m := 4) d_weak = 1 / 40 := by
    rw [meanSingularValue_def, Fin.sum_univ_four]
    norm_num [d_weak]
  have hmean_strong : meanSingularValue (L_m := 4) d_strong = 7 := by
    rw [meanSingularValue_def, Fin.sum_univ_four]
    norm_num [d_strong]
  have hn_weak : channelNormalizedCmaFitness H_weak = -Real.sqrt 3 := by
    change normalizedCmaFitness (L_m := 4) (channelSingularValues H_weak) = -Real.sqrt 3
    rw [hsv_weak, normalizedCmaFitness_def, hmean_weak]
    split_ifs with hlt
    · rw [cmaFitness_def, hmean_weak, Fin.sum_univ_four]
      have hvar :
          ((d_weak 0 - 1 / 40) ^ 2 + (d_weak 1 - 1 / 40) ^ 2 + (d_weak 2 - 1 / 40) ^ 2 +
            (d_weak 3 - 1 / 40) ^ 2) / ((4 : ℕ) : ℝ) = 3 * (1 / 40 : ℝ) ^ 2 := by
        norm_num [d_weak]
      rw [hvar, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), neg_div]
      ring
    · exfalso
      norm_num at hlt
  have hn_strong :
      channelNormalizedCmaFitness H_strong = -Real.sqrt (25 / 2) / 7 := by
    change normalizedCmaFitness (L_m := 4) (channelSingularValues H_strong) =
      -Real.sqrt (25 / 2) / 7
    rw [hsv_strong, normalizedCmaFitness_def, hmean_strong]
    split_ifs with hlt
    · exact congrArg (· / 7) cmaFitness_strong4
    · exfalso
      norm_num at hlt
  have hweak_lt_strong :
      channelNormalizedCmaFitness H_weak < channelNormalizedCmaFitness H_strong := by
    rw [hn_weak, hn_strong, neg_div, neg_lt_neg_iff, div_lt_iff₀ (by norm_num : (0 : ℝ) < 7)]
    have h7 : Real.sqrt (25 / 2) < Real.sqrt 3 * 7 := by
      calc Real.sqrt (25 / 2)
          < Real.sqrt (147 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = Real.sqrt (3 * 7 ^ 2) := by norm_num
        _ = Real.sqrt 3 * 7 := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact h7
  exact ⟨h0_lt_weak, hweak_lt_strong⟩

/-! ### Non-Vacuity: 2-Port, 2-Mode RHS Optimization Witness -/

/-- Explicit non-degenerate 2-port, 2-mode RHS system (`L_T = L_R = 2`, `N_{L,T} = N_{L,R} = 2`)
with binary PIN-diode configurations `phi_T = ![1, 0, 0, 1]` and `phi_R = ![1, 1, 0, 0]` producing
`rhsEquivalentChannel = 1`, for which `IsBinaryRhsConfig (rhsJointConfig phi_T phi_R)`,
`rhsCmaFitness = 0`, `rhsNormalizedCmaFitness = 0`, and `rhsThresholdDoF = 2` at the 3 dB
threshold `γ = 1 / 2`. -/
theorem nonvacuity_rhsOptimization :
    let J_T : Matrix (Fin (3 * 1)) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let E_R : Matrix (Fin (3 * 1)) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let G : Matrix (Fin (3 * 1)) (Fin (3 * 1)) ℂ := E_R * (1 : Matrix (Fin 2) (Fin 2) ℂ) * J_Tᵀ
    let f_T : (Fin (2 * 2) → ℤ) →
        Matrix (Fin (3 * 1)) (Fin 2) ℂ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℂ :=
      fun phi ↦ (J_T, ![0, 0], if phi 0 = 1 then 1 else Matrix.diagonal ![1, 0])
    let f_R : (Fin (2 * 2) → ℤ) →
        Matrix (Fin (3 * 1)) (Fin 2) ℂ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ (E_R, ![0, 0], 1)
    let phi_T : Fin (2 * 2) → ℤ := ![1, 0, 0, 1]
    let phi_R : Fin (2 * 2) → ℤ := ![1, 1, 0, 0]
    IsBinaryRhsConfig (rhsJointConfig phi_T phi_R) ∧
      rhsEquivalentChannel G f_T f_R phi_T phi_R = 1 ∧
      rhsCmaFitness G f_T f_R phi_T phi_R = 0 ∧
      rhsNormalizedCmaFitness G f_T f_R phi_T phi_R = 0 ∧
      rhsThresholdDoF G f_T f_R phi_T phi_R (1 / 2) = 2 := by
  intro J_T E_R G f_T f_R phi_T phi_R
  have hbin : IsBinaryRhsConfig (rhsJointConfig phi_T phi_R) := by
    rw [isBinaryRhsConfig_rhsJointConfig_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [phi_T]
    · fin_cases j <;> simp [phi_R]
  have hJ : IsTransposeOrthonormalModes J_T := by
    rw [isTransposeOrthonormalModes_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J_T, Matrix.mul_apply, Fin.sum_univ_three]
  have hE_inj : Function.Injective E_R.mulVec := by
    intro x y hxy
    ext i
    fin_cases i
    · have h0 := congrFun hxy 0
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun hxy 1
      simpa [E_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hE_pinv : E_R.pinv * E_R = 1 := pinv_mul_self_of_mulVec_injective hE_inj
  have hm0 : modalSignificanceVec (![0, 0] : Fin 2 → ℝ) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> simp [modalSignificance_def]
  have hchan : rhsEquivalentChannel G f_T f_R phi_T phi_R = 1 := by
    rw [rhsEquivalentChannel_def]
    have hphi0 : (f_T phi_T).2.2 = 1 := by simp [f_T, phi_T]
    change cmaEquivalentChannel G J_T ![0, 0] (f_T phi_T).2.2 E_R ![0, 0] 1 = 1
    rw [hphi0, prop1_cmaEquivalentChannel_eq ![0, 0] 1 ![0, 0] 1 rfl hE_pinv hJ]
    simp [hm0, Matrix.diagonal_one]
  have hsv :
      channelSingularValues (rhsEquivalentChannel G f_T f_R phi_T phi_R) = fun _ : Fin 2 ↦ 1 := by
    rw [hchan, ← Matrix.diagonal_one]
    exact (channelSingularValues_diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ le_rfl)).trans rfl
  have hfit : rhsCmaFitness G f_T f_R phi_T phi_R = 0 := by
    change cmaFitness (L_m := 2)
      (channelSingularValues (rhsEquivalentChannel G f_T f_R phi_T phi_R)) = 0
    exact cmaFitness_eq_zero_of_const _ 1 (fun l ↦ congrFun hsv l)
  have hnfit : rhsNormalizedCmaFitness G f_T f_R phi_T phi_R = 0 := by
    change normalizedCmaFitness (L_m := 2)
      (channelSingularValues (rhsEquivalentChannel G f_T f_R phi_T phi_R)) = 0
    rw [hsv, normalizedCmaFitness_eq_zero_iff (by decide : 0 < 2),
      meanSingularValue_const (by decide : 0 < 2) 1]
    exact ⟨zero_lt_one, fun _ ↦ rfl⟩
  have hdof : rhsThresholdDoF G f_T f_R phi_T phi_R (1 / 2) = 2 :=
    (rhsThresholdDoF_eq_min_of_rhsNormalizedCmaFitness_eq_zero G f_T f_R phi_T phi_R
      (by decide) hnfit (1 / 2) (by norm_num)).2.2
  exact ⟨hbin, hchan, hfit, hnfit, hdof⟩

end Papers.arxiv_2601_10576
