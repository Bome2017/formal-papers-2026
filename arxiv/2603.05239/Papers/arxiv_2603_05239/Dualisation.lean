module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v1),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2603_05239.BehavioralHankel

import Mathlib.Algebra.Order.Star.Real

/-!
# Extended Shift Realizations, QMI Noise Sets, and Consistent Model Set Dualisation

Formalizes the Section IV extended state-space shift representation (`eq:extended_system_matrix`,
`eq:system_uncertain`), quadratic matrix inequality (QMI) noise sets (`noise_assumption`),
consistent model sets, primal/dual noise blocks (`eq:inverse`, `eq:noise_set`), and the block
Schur-complement dualisation equivalence `ConsistentModelSet = DualQMISet` (Scherer–Weiland,
Lemma 4.9) for `arXiv:2603.05239v1`.

## Main declarations

- `ExtIdx`, `extShiftA0`, `extShiftB0`, `extOutputInject`, `arxToCtilde`, `arxToDtilde`,
  `extendedStateVec_succ_eq_extShift`, `extendedStateVec_succ_of_output_eq`,
  `arxToCtilde_mulVec_add`: extended shift matrices and ARX state-space embedding.
- `NoiseSet`, `ConsistentModelSet`, `primalNoiseBlock`, `dualNoiseBlock`, `PrimalQMISet`,
  `DualQMISet`: quadratic noise model and primal/dual consistent model sets.
- `primalNoiseBlock_isSymm`, `neg_topLeft_primalNoiseBlock_posDef`, `dualisation_posSemidef`,
  `consistentModelSet_subset_primalQMISet`, `primalQMISet_subset_dualQMISet`,
  `consistentModelSet_subset_dualQMISet`, `primalQMISet_eq_dualQMISet`,
  `consistentModelSet_eq_dualQMISet`: block Schur-complement dualisation and set equivalence.

## Source correspondence

Corresponds to Section IV (`\label{sec:noisetrajectories}`, Assumption 1
`\label{noise_assumption}`, and the dualisation step of Theorem 3 `\label{thm:Robust_LMIs}`) of
Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems
from Data*, `arXiv:2603.05239v1`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped BigOperators Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Extended State-Space Shift Matrices and ARX Embedding -/

section ExtendedShiftMatrices

/-- Index type `(Fin l × Fin m) ⊕ (Fin l × Fin m)` of the `2 m l`-dimensional extended state
vector `ξ_k = [u_{k-l}^T, ..., u_{k-1}^T, y_{k-l}^T, ..., y_{k-1}^T]^T`. -/
abbrev ExtIdx (m l : ℕ) : Type := (Fin l × Fin m) ⊕ (Fin l × Fin m)

/-- Known extended shift matrix `[Ã ; 0]` shifting `i ↦ i + 1` on both lagged input and lagged
output blocks (and zero on the final block row `i = l - 1` of each half). -/
def extShiftA0 (m l : ℕ) : Matrix (ExtIdx m l) (ExtIdx m l) ℝ :=
  Matrix.of fun r s ↦ match r, s with
    | Sum.inl (i, c), Sum.inl (j, d) => if i.1 + 1 = j.1 ∧ c = d then 1 else 0
    | Sum.inr (i, c), Sum.inr (j, d) => if i.1 + 1 = j.1 ∧ c = d then 1 else 0
    | _, _ => 0

/-- Definitional unfolding of `extShiftA0`. -/
theorem extShiftA0_def (m l : ℕ) : extShiftA0 m l = Matrix.of fun r s ↦ match r, s with
    | Sum.inl (i, c), Sum.inl (j, d) => if i.1 + 1 = j.1 ∧ c = d then 1 else 0
    | Sum.inr (i, c), Sum.inr (j, d) => if i.1 + 1 = j.1 ∧ c = d then 1 else 0
    | _, _ => 0 := by rw [extShiftA0]; rfl

/-- Known input injection matrix `[B̃ ; 0]` placing `I_m` at `Sum.inl (l - 1, ·)` when `0 < l`. -/
def extShiftB0 (m l : ℕ) : Matrix (ExtIdx m l) (Fin m) ℝ := Matrix.of fun r d ↦ match r with
  | Sum.inl (i, c) => if i.1 + 1 = l ∧ c = d then 1 else 0
  | Sum.inr _ => 0

/-- Definitional unfolding of `extShiftB0`. -/
theorem extShiftB0_def (m l : ℕ) : extShiftB0 m l = Matrix.of fun r d ↦ match r with
    | Sum.inl (i, c) => if i.1 + 1 = l ∧ c = d then 1 else 0
    | Sum.inr _ => 0 := by rw [extShiftB0]; rfl

/-- Output injection matrix `[0 ; I]` placing `I_m` at `Sum.inr (l - 1, ·)` when `0 < l`. -/
def extOutputInject (m l : ℕ) : Matrix (ExtIdx m l) (Fin m) ℝ := Matrix.of fun r d ↦ match r with
  | Sum.inl _ => 0
  | Sum.inr (i, c) => if i.1 + 1 = l ∧ c = d then 1 else 0

/-- Definitional unfolding of `extOutputInject`. -/
theorem extOutputInject_def (m l : ℕ) : extOutputInject m l = Matrix.of fun r d ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (i, c) => if i.1 + 1 = l ∧ c = d then 1 else 0 := by rw [extOutputInject]; rfl

/-- Extended output row matrix `C̃ = [B_1 ... B_l, -A_1 ... -A_l]` of an ARX model. -/
def arxToCtilde {m l : ℕ} (arx : ARXCoefficients m l) : Matrix (Fin m) (ExtIdx m l) ℝ :=
  Matrix.of fun r s ↦ match s with
    | Sum.inl (i, c) => arx.B_coeff i r c
    | Sum.inr (i, c) => -arx.A_coeff i r c

/-- Definitional unfolding of `arxToCtilde`. -/
theorem arxToCtilde_def {m l : ℕ} (arx : ARXCoefficients m l) :
    arxToCtilde arx = Matrix.of fun r s ↦ match s with
      | Sum.inl (i, c) => arx.B_coeff i r c
      | Sum.inr (i, c) => -arx.A_coeff i r c := by rw [arxToCtilde]; rfl

/-- Feedthrough matrix `D̃ = D` associated with an `ARXCoefficients m l` model. -/
def arxToDtilde {m l : ℕ} (arx : ARXCoefficients m l) : Matrix (Fin m) (Fin m) ℝ := arx.D_coeff

/-- Definitional unfolding of `arxToDtilde`. -/
theorem arxToDtilde_def {m l : ℕ} (arx : ARXCoefficients m l) :
    arxToDtilde arx = arx.D_coeff := by rw [arxToDtilde]

private lemma sum_fin_prod_shift_eq {m l : ℕ} (f : Fin l × Fin m → ℝ) (i : Fin l) (c : Fin m) :
    (∑ p : Fin l × Fin m, (if i.1 + 1 = p.1.1 ∧ c = p.2 then (1 : ℝ) else 0) * f p) =
      if h : i.1 + 1 < l then f (⟨i.1 + 1, h⟩, c) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.1 + 1, h⟩, c)]; · simp
    · rintro ⟨j, d⟩ _ hne; simp [show ¬ (i.1 + 1 = j.1 ∧ c = d) from
        fun ⟨hj, hc⟩ ↦ hne (Prod.ext (Fin.ext hj.symm) hc.symm)]
    · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun ⟨j, d⟩ _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]

/-- Exact one-step extended-state shift dynamics:
`ξ_{k+1} = [Ã ; 0] ξ_k + [B̃ ; 0] u_k + [0 ; I] y_k`. -/
theorem extendedStateVec_succ_eq_extShift {m l : ℕ} (u y : ℕ → Fin m → ℝ) (k : ℕ) :
    extendedStateVec u y l (k + 1) = extShiftA0 m l *ᵥ extendedStateVec u y l k +
      extShiftB0 m l *ᵥ u k + extOutputInject m l *ᵥ y k := by
  ext (⟨i, c⟩ | ⟨i, c⟩) <;> [rw [extendedStateVec_succ_inl]; rw [extendedStateVec_succ_inr]] <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extShiftA0,
      extShiftB0, extOutputInject, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
    first
    | rw [sum_fin_prod_shift_eq (fun p ↦ extendedStateVec u y l k (Sum.inl p)) i c]
    | rw [sum_fin_prod_shift_eq (fun p ↦ extendedStateVec u y l k (Sum.inr p)) i c]
    split_ifs <;> [simp [show i.1 + 1 ≠ l by omega]; simp [show i.1 + 1 = l by omega]]

/-- Uncertain extended state-space representation (`eq:system_uncertain`): when
`y_k = C̃ ξ_k + D̃ u_k + B_v v_k`, the next extended state satisfies
`ξ_{k+1} = ([Ã ; 0] + [0 ; I] C̃) ξ_k + ([B̃ ; 0] + [0 ; I] D̃) u_k + ([0 ; I] B_v) v_k`. -/
theorem extendedStateVec_succ_of_output_eq {m m_v l : ℕ} (u y : ℕ → Fin m → ℝ)
    (Ctilde : Matrix (Fin m) (ExtIdx m l) ℝ) (Dtilde : Matrix (Fin m) (Fin m) ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (v : Fin m_v → ℝ) (k : ℕ)
    (hy : y k = Ctilde *ᵥ extendedStateVec u y l k + Dtilde *ᵥ u k + B_v *ᵥ v) :
    extendedStateVec u y l (k + 1) =
      (extShiftA0 m l + extOutputInject m l * Ctilde) *ᵥ extendedStateVec u y l k +
        (extShiftB0 m l + extOutputInject m l * Dtilde) *ᵥ u k +
        (extOutputInject m l * B_v) *ᵥ v := by
  rw [extendedStateVec_succ_eq_extShift, hy]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

/-- Difference-operator output identity `C̃ ξ_k + D̃ u_k = arxOutputMap arx u y k`. -/
theorem arxToCtilde_mulVec_add {m l : ℕ} (arx : ARXCoefficients m l)
    (u y : ℕ → Fin m → ℝ) (k : ℕ) :
    arxToCtilde arx *ᵥ extendedStateVec u y l k + arxToDtilde arx *ᵥ u k =
      arxOutputMap arx u y k := by
  ext r; rw [arxOutputMap_def]
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_prod_type, arxToCtilde, arxToDtilde, Matrix.of_apply,
    neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  change (∑ x : Fin l, ∑ x_1 : Fin m, arx.B_coeff x r x_1 * laggedSlice u l k x x_1 -
      ∑ x : Fin l, ∑ x_1 : Fin m, arx.A_coeff x r x_1 * laggedSlice y l k x x_1) +
      ∑ x : Fin m, arx.D_coeff r x * u k x = _; ring

end ExtendedShiftMatrices

/-! ### Section 2: Quadratic Noise Set, Consistent Model Set, and Primal/Dual QMI Sets -/

section NoiseAndConsistentModels

/-- Quadratic matrix inequality noise set `𝒱` from Assumption 1 (`noise_assumption`):
`V ∈ ℝ^{m_v × d}` satisfies `[V^T ; I]^T [Q, S ; S^T, R] [V^T ; I] ⪰ 0`. -/
def NoiseSet {m_v d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) : Set (Matrix (Fin m_v) (Fin d) ℝ) :=
  {V | ((Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ))ᵀ *
    Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ)).PosSemidef}

/-- Definitional unfolding of `NoiseSet`. -/
theorem noiseSet_def {m_v d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    NoiseSet Q S R = {V | ((Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ))ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows Vᵀ 1).PosSemidef} := by rw [NoiseSet]

@[simp, grind =] lemma mem_noiseSet_iff {m_v d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {S : Matrix (Fin d) (Fin m_v) ℝ} {R : Matrix (Fin m_v) (Fin m_v) ℝ}
    {V : Matrix (Fin m_v) (Fin d) ℝ} :
    V ∈ NoiseSet Q S R ↔ ((Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ))ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows Vᵀ 1).PosSemidef := by rw [NoiseSet]; rfl

/-- Consistent model set `Σ` of pairs `(C̃, D̃)` explaining the data `(Ξ, U_Ξ, Y_Ξ)` for some
noise realization `V ∈ NoiseSet Q S R`: `Y_Ξ = C̃ Ξ + D̃ U_Ξ + B_v V`. -/
def ConsistentModelSet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    Set (Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {p | ∃ V ∈ NoiseSet Q S R, dataYXi y l N = p.1 * dataXi u y l N + p.2 * dataUXi u l N + B_v * V}

/-- Definitional unfolding of `ConsistentModelSet`. -/
theorem consistentModelSet_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    ConsistentModelSet u y B_v Q S R = {p | ∃ V ∈ NoiseSet Q S R,
      dataYXi y l N = p.1 * dataXi u y l N + p.2 * dataUXi u l N + B_v * V} := by
  rw [ConsistentModelSet]

@[simp, grind =] lemma mem_consistentModelSet_iff {m m_v l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {B_v : Matrix (Fin m) (Fin m_v) ℝ} {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    {S : Matrix (Fin (N - l)) (Fin m_v) ℝ} {R : Matrix (Fin m_v) (Fin m_v) ℝ}
    {p : Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    p ∈ ConsistentModelSet u y B_v Q S R ↔ ∃ V ∈ NoiseSet Q S R,
      dataYXi y l N = p.1 * dataXi u y l N + p.2 * dataUXi u l N + B_v * V := by
  rw [ConsistentModelSet]; rfl

/-- Primal data-transformed noise block matrix `[Q̄, S̄ ; S̄^T, R̄]` (`eq:inverse`), using the
well-typed symmetric `(2,1)` block `B_v * Sᵀ = (S * B_vᵀ)ᵀ`. -/
def primalNoiseBlock {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ℝ :=
  let dataMat := Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N)) 0
    (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ)
  dataMat * Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) * dataMatᵀ

/-- Definitional unfolding of `primalNoiseBlock`. -/
theorem primalNoiseBlock_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    primalNoiseBlock u y B_v Q S R =
      Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N)) 0 (dataYXi y l N) 1 *
      Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *
      (Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N)) 0
        (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ := by rw [primalNoiseBlock]

/-- Dual data-transformed noise block matrix `[Q̃, S̃ ; S̃^T, R̃] = (primalNoiseBlock ...)⁻¹`. -/
noncomputable def dualNoiseBlock {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ℝ :=
  (primalNoiseBlock u y B_v Q S R)⁻¹

/-- Definitional unfolding of `dualNoiseBlock`. -/
theorem dualNoiseBlock_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    dualNoiseBlock u y B_v Q S R = (primalNoiseBlock u y B_v Q S R)⁻¹ := by rw [dualNoiseBlock]

/-- Primal QMI set of pairs `(C̃, D̃)` satisfying
`[-C̃, -D̃, I] [Q̄, S̄ ; S̄^T, R̄] [-C̃, -D̃, I]^T ⪰ 0`. -/
def PrimalQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    Set (Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {p | let K := Matrix.fromRows (-(Matrix.fromCols p.1 p.2)ᵀ) (1 : Matrix (Fin m) (Fin m) ℝ)
    (Kᵀ * primalNoiseBlock u y B_v Q S R * K).PosSemidef}

/-- Definitional unfolding of `PrimalQMISet`. -/
theorem primalQMISet_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) : PrimalQMISet u y B_v Q S R =
    {p | let K := Matrix.fromRows (-(Matrix.fromCols p.1 p.2)ᵀ) (1 : Matrix (Fin m) (Fin m) ℝ)
      (Kᵀ * primalNoiseBlock u y B_v Q S R * K).PosSemidef} := by rw [PrimalQMISet]

@[simp, grind =] lemma mem_primalQMISet_iff {m m_v l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {B_v : Matrix (Fin m) (Fin m_v) ℝ} {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    {S : Matrix (Fin (N - l)) (Fin m_v) ℝ} {R : Matrix (Fin m_v) (Fin m_v) ℝ}
    {p : Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    p ∈ PrimalQMISet u y B_v Q S R ↔
      ((Matrix.fromRows (-(Matrix.fromCols p.1 p.2)ᵀ) (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ *
        primalNoiseBlock u y B_v Q S R *
        Matrix.fromRows (-(Matrix.fromCols p.1 p.2)ᵀ) 1).PosSemidef := by rw [PrimalQMISet]; rfl

/-- Dual QMI set (`eq:noise_set`) of pairs `(C̃, D̃)` satisfying
`[I, 0 ; 0, I ; C̃, D̃]^T [Q̃, S̃ ; S̃^T, R̃] [I, 0 ; 0, I ; C̃, D̃] ⪯ 0`. -/
def DualQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    Set (Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {p | let G : Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ :=
      Matrix.fromRows (1 : Matrix (ExtIdx m l ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ)
        (Matrix.fromCols p.1 p.2)
    (-(Gᵀ * dualNoiseBlock u y B_v Q S R * G)).PosSemidef}

/-- Definitional unfolding of `DualQMISet`. -/
theorem dualQMISet_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    (R : Matrix (Fin m_v) (Fin m_v) ℝ) : DualQMISet u y B_v Q S R =
    {p | let G : Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ :=
        Matrix.fromRows (1 : Matrix (ExtIdx m l ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ)
          (Matrix.fromCols p.1 p.2)
      (-(Gᵀ * dualNoiseBlock u y B_v Q S R * G)).PosSemidef} := by rw [DualQMISet]

@[simp, grind =] lemma mem_dualQMISet_iff {m m_v l N : ℕ} {u y : ℕ → Fin m → ℝ}
    {B_v : Matrix (Fin m) (Fin m_v) ℝ} {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    {S : Matrix (Fin (N - l)) (Fin m_v) ℝ} {R : Matrix (Fin m_v) (Fin m_v) ℝ}
    {p : Matrix (Fin m) (ExtIdx m l) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    p ∈ DualQMISet u y B_v Q S R ↔
      (-((Matrix.fromRows (1 : Matrix (ExtIdx m l ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ)
          (Matrix.fromCols p.1 p.2))ᵀ * dualNoiseBlock u y B_v Q S R *
        Matrix.fromRows (1 : Matrix (ExtIdx m l ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ)
          (Matrix.fromCols p.1 p.2))).PosSemidef := by rw [DualQMISet]; rfl

end NoiseAndConsistentModels

/-! ### Section 3: Elementary Block Schur-Complement Dualisation and Set Equivalence -/

section Dualisation

private lemma posDef_real_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosDef ↔ M.IsSymm ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; rfl

private lemma posSemidef_real_iff' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; rfl

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) (z : ι → ℝ) : (M *ᵥ v) ⬝ᵥ z = v ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma isUnit_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h1 : A * B = 1) : IsUnit A := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)

private lemma eq_nonsing_inv_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h1 : A * B = 1) : A⁻¹ = B := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_mul_eq_one h1)
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h1, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma isUnit_transpose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : IsUnit A) : IsUnit Aᵀ := by
  obtain ⟨u, rfl⟩ := h
  exact isUnit_of_mul_eq_one (by rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one])

/-- Symmetry of `primalNoiseBlock` when `Q` and `R` are symmetric. -/
theorem primalNoiseBlock_isSymm {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (hQ : Q.IsSymm) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hR : R.IsSymm) :
    (primalNoiseBlock u y B_v Q S R).IsSymm := by
  rw [primalNoiseBlock_def, Matrix.IsSymm]
  let dataMat := Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N)) 0
    (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ)
  let inner := Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ)
  have hIn : innerᵀ = inner := by
    dsimp [inner]; rw [Matrix.fromBlocks_transpose, hQ.eq]
    congr 1 <;> simp [Matrix.transpose_mul, hR.eq, Matrix.mul_assoc]
  change (dataMat * inner * dataMatᵀ)ᵀ = dataMat * inner * dataMatᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hIn, Matrix.mul_assoc]

/-- Negative definiteness `Q̄ ≺ 0` (`(-Q̄).PosDef`) of the top-left block of `primalNoiseBlock`
whenever `primalNoiseBlock` is invertible and `(-Q).PosDef`. -/
theorem neg_topLeft_primalNoiseBlock_posDef {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) (hQ : (-Q).PosDef) :
    (-(primalNoiseBlock u y B_v Q S R).toBlocks₁₁).PosDef := by
  let Z := Matrix.fromRows (dataXi u y l N) (dataUXi u l N)
  have h11 : -(primalNoiseBlock u y B_v Q S R).toBlocks₁₁ = Z * (-Q) * Zᵀ := by
    rw [primalNoiseBlock_def]
    change -((Matrix.fromBlocks Z 0 (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *
      (Matrix.fromBlocks Z 0 (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ).toBlocks₁₁) =
      Z * (-Q) * Zᵀ
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]
  rw [h11]; refine hQ.conjTranspose_mul_mul_same fun v₁ v₂ hv ↦ ?_
  let vExt : (ExtIdx m l ⊕ Fin m) ⊕ Fin m → ℝ := Sum.elim (v₁ - v₂) 0
  have hdataT : (Matrix.fromBlocks Z 0 (dataYXi y l N)
      (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ *ᵥ vExt = 0 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
    simp [vExt, Matrix.mulVec_sub, show Zᵀ *ᵥ v₁ = Zᵀ *ᵥ v₂ from hv]
  have hP0 : primalNoiseBlock u y B_v Q S R *ᵥ vExt = 0 := by
    rw [primalNoiseBlock_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change Matrix.fromBlocks Z 0 (dataYXi y l N) 1 *ᵥ
      (Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *ᵥ
        ((Matrix.fromBlocks Z 0 (dataYXi y l N) 1)ᵀ *ᵥ vExt)) = 0
    rw [hdataT, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hvExt0 : vExt = 0 := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)] using
      congrArg ((primalNoiseBlock u y B_v Q S R)⁻¹ *ᵥ ·) hP0
  exact sub_eq_zero.mp (funext fun i ↦ congrFun hvExt0 (Sum.inl i))

private lemma fromCols_mul_fromRows_eq {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (C : Matrix β δ ℝ) (D : Matrix γ δ ℝ) :
    Matrix.fromCols A B * Matrix.fromRows C D = A * C + B * D := by
  ext i j; simp only [Matrix.fromCols, Matrix.fromRows, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type]; rfl

private lemma fromCols_mul_fromBlocks {α β γ δ ε : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ)
    (M₁₁ : Matrix β δ ℝ) (M₁₂ : Matrix β ε ℝ) (M₂₁ : Matrix γ δ ℝ) (M₂₂ : Matrix γ ε ℝ) :
    Matrix.fromCols A B * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      Matrix.fromCols (A * M₁₁ + B * M₂₁) (A * M₁₂ + B * M₂₂) := by
  ext i (j | j) <;>
    simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma fromBlocks_mul_fromRows {α β γ δ ε : Type*} [Fintype γ] [Fintype δ]
    (M₁₁ : Matrix α γ ℝ) (M₁₂ : Matrix α δ ℝ) (M₂₁ : Matrix β γ ℝ) (M₂₂ : Matrix β δ ℝ)
    (C : Matrix γ ε ℝ) (D : Matrix δ ε ℝ) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * Matrix.fromRows C D =
      Matrix.fromRows (M₁₁ * C + M₁₂ * D) (M₂₁ * C + M₂₂ * D) := by
  ext (i | i) j <;>
    · simp only [Matrix.fromBlocks, Matrix.fromRows, Matrix.mul_apply, Fintype.sum_sum_type]; rfl

private lemma transpose_fromRows_eq {α β γ : Type*} (A : Matrix α γ ℝ) (B : Matrix β γ ℝ) :
    (Matrix.fromRows A B)ᵀ = Matrix.fromCols Aᵀ Bᵀ := by ext i (j | j) <;> rfl

private lemma transpose_fromCols_eq {α β γ : Type*} (A : Matrix α β ℝ) (B : Matrix α γ ℝ) :
    (Matrix.fromCols A B)ᵀ = Matrix.fromRows Aᵀ Bᵀ := by ext (i | i) j <;> rfl

private lemma unit_mul_inv_conj_eq_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {L : Matrix α β ℝ} {M R : Matrix β β ℝ} {Linv : Matrix β α ℝ}
    (hL : L * Linv = 1) (hR : Linv * L = 1) (hM : M * R = 1) :
    (L * M * Lᵀ) * (Linvᵀ * R * Linv) = 1 := by
  calc (L * M * Lᵀ) * (Linvᵀ * R * Linv)
    _ = L * (M * ((Linv * L)ᵀ * R)) * Linv := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.transpose_one, Matrix.one_mul, hM, Matrix.mul_one, hL]

private lemma dualisation_schur_core {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Qbar : Matrix α α ℝ} {Sbar : Matrix α β ℝ} {Rbar : Matrix β β ℝ}
    (hQsymm : Qbar.IsSymm) (hRsymm : Rbar.IsSymm)
    (hUnit : IsUnit (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)) (hQneg : (-Qbar).PosDef)
    (W : Matrix β α ℝ)
    (hPrimal : ((Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ))ᵀ *
      Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar *
      Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ)).PosSemidef) :
    (-((Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)⁻¹ *
      Matrix.fromRows (1 : Matrix α α ℝ) W)).PosSemidef ∧
    (((Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)⁻¹).toBlocks₂₂).PosDef := by
  let Pbar := Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar; let A := -Qbar
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hQneg.isUnit
  have hAAinv := Matrix.mul_nonsing_inv A hAdet; have hAinvA := Matrix.nonsing_inv_mul A hAdet
  have hAinvSymm : (A⁻¹).IsSymm := (posDef_real_iff.mp hQneg.inv).1
  let B := -Qbar * Wᵀ + Sbar
  let D := (Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ))ᵀ * Pbar * Matrix.fromRows (-Wᵀ) 1
  let J : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 (-W) 1
  let Jinv : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 W 1
  have hJJinv : J * Jinv = 1 := by
    simp [J, Jinv, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hJinvJ : Jinv * J = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hJJinv
  have hJPJT : J * Pbar * Jᵀ = Matrix.fromBlocks (-A) B Bᵀ D := by
    have hD : D = (-W * Qbar + Sbarᵀ) * (-Wᵀ) + (-W * Sbar + Rbar) := by
      dsimp [D, Pbar]
      rw [transpose_fromRows_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows_eq]; simp
    rw [hD]; simp only [J, Pbar, A, B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp [Matrix.mul_neg]
    · simp [Matrix.transpose_add, Matrix.transpose_mul, hQsymm.eq, Matrix.neg_mul]
    · simp [Matrix.mul_neg, Matrix.neg_mul]
  let S_schur := D + Bᵀ * A⁻¹ * B
  let L : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 (-Bᵀ * A⁻¹) 1
  let Linv : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 (Bᵀ * A⁻¹) 1
  have hLLinv : L * Linv = 1 := by
    simp [L, Linv, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hLinvL : Linv * L = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp hLLinv
  have hLDL : L * Matrix.fromBlocks (-A) 0 0 S_schur * Lᵀ = Matrix.fromBlocks (-A) B Bᵀ D := by
    simp only [L, S_schur, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hAinvSymm.eq]
    congr 1; · rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hAinvA, Matrix.mul_one]
    · rw [Matrix.mul_assoc Bᵀ A⁻¹ A, hAinvA, Matrix.mul_one, ← Matrix.mul_assoc]; abel
  have hUnitS : IsUnit S_schur := by
    have hUnitDiag : IsUnit (Matrix.fromBlocks (-A) 0 0 S_schur) := by
      have hDiag : Matrix.fromBlocks (-A) 0 0 S_schur = Linv * (J * Pbar * Jᵀ) * Linvᵀ := by
        rw [hJPJT, ← hLDL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLinvL, Matrix.one_mul,
          Matrix.mul_assoc, ← Matrix.transpose_mul, hLinvL, Matrix.transpose_one, Matrix.mul_one]
      have hUJ := isUnit_of_mul_eq_one hJJinv; have hUL := isUnit_of_mul_eq_one hLinvL
      rw [hDiag]; exact (hUL.mul ((hUJ.mul hUnit).mul (isUnit_transpose_of_isUnit hUJ))).mul
        (isUnit_transpose_of_isUnit hUL)
    obtain ⟨u, hu⟩ := hUnitDiag
    have h := congrArg Matrix.toBlocks₂₂ (hu ▸ u.mul_inv :
      Matrix.fromBlocks (-A) 0 0 S_schur * (↑u⁻¹ : Matrix (α ⊕ β) (α ⊕ β) ℝ) = 1)
    rw [← (↑u⁻¹ : Matrix (α ⊕ β) (α ⊕ β) ℝ).fromBlocks_toBlocks, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₂₂] at h
    exact isUnit_of_mul_eq_one (Matrix.ext fun i j ↦ by
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using congrFun (congrFun h i) j)
  have hS_pos : S_schur.PosDef := by
    refine Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
      ⟨hPrimal.add (by simpa using hQneg.inv.posSemidef.conjTranspose_mul_mul_same B),
        fun x y hxy ↦ ?_⟩
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S_schur
      ((Matrix.isUnit_iff_isUnit_det S_schur).mp hUnitS)] using congrArg (S_schur⁻¹ *ᵥ ·) hxy
  have hSSinv := Matrix.mul_nonsing_inv S_schur ((Matrix.isUnit_iff_isUnit_det S_schur).mp hUnitS)
  let Dinv := Matrix.fromBlocks (-A⁻¹) 0 0 (S_schur⁻¹); let Minv := Linvᵀ * Dinv * Linv
  have hMinv_eq : Jinvᵀ * Pbar⁻¹ * Jinv = Minv := by
    have hDiag_Dinv : Matrix.fromBlocks (-A) 0 0 S_schur * Dinv = 1 := by
      simp [Dinv, Matrix.fromBlocks_multiply, hAAinv, hSSinv, ← Matrix.fromBlocks_one]
    have hM_Minv : (J * Pbar * Jᵀ) * Minv = 1 := by
      rw [hJPJT, ← hLDL]; exact unit_mul_inv_conj_eq_one hLLinv hLinvL hDiag_Dinv
    have hM_Pinv : (J * Pbar * Jᵀ) * (Jinvᵀ * Pbar⁻¹ * Jinv) = 1 := unit_mul_inv_conj_eq_one
      hJJinv hJinvJ (Matrix.mul_nonsing_inv Pbar ((Matrix.isUnit_iff_isUnit_det Pbar).mp hUnit))
    exact (eq_nonsing_inv_of_mul_eq_one hM_Pinv).symm.trans (eq_nonsing_inv_of_mul_eq_one hM_Minv)
  have hPinv22 : (Pbar⁻¹).toBlocks₂₂ = S_schur⁻¹ := by
    have hPinv_eq : Pbar⁻¹ = Jᵀ * Minv * J := by
      rw [← hMinv_eq, show Jᵀ * (Jinvᵀ * Pbar⁻¹ * Jinv) * J =
          (Jinv * J)ᵀ * Pbar⁻¹ * (Jinv * J) by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc],
        hJinvJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hPinv_eq]
    simp [J, Minv, Linv, Dinv, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hDualMat_eq : (Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * Pbar⁻¹ *
      Matrix.fromRows (1 : Matrix α α ℝ) W = -A⁻¹ + A⁻¹ * B * S_schur⁻¹ * Bᵀ * A⁻¹ := by
    let E₁ : Matrix (α ⊕ β) α ℝ := Matrix.fromRows (1 : Matrix α α ℝ) 0
    have hcol : (Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * Pbar⁻¹ *
        Matrix.fromRows (1 : Matrix α α ℝ) W = (Jinvᵀ * Pbar⁻¹ * Jinv).toBlocks₁₁ := by
      rw [show Matrix.fromRows (1 : Matrix α α ℝ) W = Jinv * E₁ by
          simp [Jinv, E₁, fromBlocks_mul_fromRows], Matrix.transpose_mul,
        show E₁ᵀ * Jinvᵀ * Pbar⁻¹ * (Jinv * E₁) = E₁ᵀ * (Jinvᵀ * Pbar⁻¹ * Jinv) * E₁ by
          simp [Matrix.mul_assoc]]
      generalize Jinvᵀ * Pbar⁻¹ * Jinv = Q; conv_lhs => rw [← Q.fromBlocks_toBlocks]
      dsimp [E₁]
      rw [transpose_fromRows_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows_eq]; simp
    rw [hcol, hMinv_eq]; simp [Minv, Linv, Dinv, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.transpose_mul, hAinvSymm.eq, Matrix.mul_assoc]
  refine ⟨?_, hPinv22 ▸ hS_pos.inv⟩
  have hDualSymm : (-((Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * Pbar⁻¹ *
      Matrix.fromRows (1 : Matrix α α ℝ) W)).IsSymm := by
    have hPbarSymm : Pbar.IsSymm := by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hQsymm.eq,
      hRsymm.eq, Matrix.transpose_transpose]
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hPbarSymm.eq, Matrix.mul_assoc]
  refine posSemidef_real_iff'.mpr ⟨hDualSymm, fun u ↦ ?_⟩; rw [hDualMat_eq]
  let y := A⁻¹ *ᵥ u; let w := -(S_schur⁻¹ *ᵥ (Bᵀ *ᵥ y))
  have hAy : A *ᵥ y = u := by dsimp [y]; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hq1 : 0 ≤ (y + A⁻¹ *ᵥ (B *ᵥ w)) ⬝ᵥ (A *ᵥ (y + A⁻¹ *ᵥ (B *ᵥ w))) :=
    (posSemidef_real_iff'.mp hQneg.posSemidef).2 _
  have hq2 : 0 ≤ w ⬝ᵥ (D *ᵥ w) := (posSemidef_real_iff'.mp hPrimal).2 w
  have hBw_u : (A⁻¹ *ᵥ (B *ᵥ w)) ⬝ᵥ u = w ⬝ᵥ (Bᵀ *ᵥ y) := by
    rw [mulVec_dotProduct_eq (A⁻¹) (B *ᵥ w) u, hAinvSymm.eq, mulVec_dotProduct_eq B w]
  have hy_Bw : y ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (Bᵀ *ᵥ y) := by rw [dotProduct_comm, mulVec_dotProduct_eq B w y]
  have hSw_exp : (A⁻¹ *ᵥ (B *ᵥ w)) ⬝ᵥ (B *ᵥ w) + w ⬝ᵥ (D *ᵥ w) = -(w ⬝ᵥ (Bᵀ *ᵥ y)) := by
    have h1 : (A⁻¹ *ᵥ (B *ᵥ w)) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ w) := by
      rw [dotProduct_comm, mulVec_dotProduct_eq B w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hSw : S_schur *ᵥ w = -(Bᵀ *ᵥ y) := by
      dsimp [w]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
    rw [h1, ← dotProduct_add, ← Matrix.add_mulVec, add_comm (Bᵀ * A⁻¹ * B) D, hSw, dotProduct_neg]
  have hRHS : u ⬝ᵥ ((-(-A⁻¹ + A⁻¹ * B * S_schur⁻¹ * Bᵀ * A⁻¹)) *ᵥ u) =
      y ⬝ᵥ u + w ⬝ᵥ (Bᵀ *ᵥ y) := by
    have hneg : -(-A⁻¹ + A⁻¹ * B * S_schur⁻¹ * Bᵀ * A⁻¹) =
        A⁻¹ - A⁻¹ * (B * (S_schur⁻¹ * (Bᵀ * A⁻¹))) := by simp only [Matrix.mul_assoc]; abel
    have hterm2 : u ⬝ᵥ ((A⁻¹ * (B * (S_schur⁻¹ * (Bᵀ * A⁻¹)))) *ᵥ u) = -(w ⬝ᵥ (Bᵀ *ᵥ y)) := by
      have hnw : S_schur⁻¹ *ᵥ (Bᵀ *ᵥ (A⁻¹ *ᵥ u)) = -w := by dsimp [w, y]; rw [neg_neg]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hnw, Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_neg,
        dotProduct_comm u, hBw_u]
    rw [hneg, Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm u, hterm2, sub_neg_eq_add]
  have hAABw : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) = B *ᵥ w := by
    rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  rw [Matrix.mulVec_add, hAy, hAABw, add_dotProduct, dotProduct_add, dotProduct_add,
    hBw_u, hy_Bw] at hq1; linarith [hq1, hq2, hSw_exp, hRHS]

/-- **Block Schur-Complement Dualisation Lemma** (Scherer–Weiland, Lemma 4.9): for any symmetric
invertible block matrix `Π̄ = [Q̄, S̄ ; S̄^T, R̄]` with `(-Q̄).PosDef`, the primal QMI
`[-W, I] Π̄ [-W, I]^T ⪰ 0` implies the dual QMI `-[I ; W]^T Π̄⁻¹ [I ; W] ⪰ 0`. -/
theorem dualisation_posSemidef {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Qbar : Matrix α α ℝ} {Sbar : Matrix α β ℝ} {Rbar : Matrix β β ℝ}
    (hQsymm : Qbar.IsSymm) (hRsymm : Rbar.IsSymm)
    (hUnit : IsUnit (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)) (hQneg : (-Qbar).PosDef)
    (W : Matrix β α ℝ)
    (hPrimal : ((Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ))ᵀ *
      Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar *
      Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ)).PosSemidef) :
    (-((Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)⁻¹ *
      Matrix.fromRows (1 : Matrix α α ℝ) W)).PosSemidef :=
  (dualisation_schur_core hQsymm hRsymm hUnit hQneg W hPrimal).1

private lemma primal_qmi_of_residual {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ)
    (Ctilde : Matrix (Fin m) (ExtIdx m l) ℝ) (Dtilde : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin m_v) (Fin (N - l)) ℝ)
    (hRes : dataYXi y l N = Ctilde * dataXi u y l N + Dtilde * dataUXi u l N + B_v * V) :
    let W := Matrix.fromCols Ctilde Dtilde
    let K := Matrix.fromRows (-Wᵀ) (1 : Matrix (Fin m) (Fin m) ℝ)
    Kᵀ * primalNoiseBlock u y B_v Q S R * K =
      B_v * ((Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ))ᵀ *
        Matrix.fromBlocks Q S Sᵀ R *
        Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ)) * B_vᵀ := by
  intro W K
  let dataMat := Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N)) 0
    (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ)
  have hKdata : Kᵀ * dataMat = Matrix.fromCols (B_v * V) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [show Kᵀ = Matrix.fromCols (-W) (1 : Matrix (Fin m) (Fin m) ℝ) by
      dsimp [K]; rw [transpose_fromRows_eq]; simp]
    dsimp [dataMat]; rw [fromCols_mul_fromBlocks]; congr 1
    · rw [Matrix.neg_mul, Matrix.one_mul]; dsimp [W]; rw [fromCols_mul_fromRows_eq, hRes]; abel
    · simp
  rw [primalNoiseBlock_def]
  change Kᵀ * (dataMat * Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *
      dataMatᵀ) * K = _
  rw [show Kᵀ * (dataMat * Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *
      dataMatᵀ) * K = (Kᵀ * dataMat) * Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ)
        (B_v * R * B_vᵀ) * (Kᵀ * dataMat)ᵀ by simp [Matrix.mul_assoc, Matrix.transpose_mul],
    hKdata, fromCols_mul_fromBlocks, transpose_fromCols_eq, fromCols_mul_fromRows_eq,
    transpose_fromRows_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows_eq]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Every consistent model `(C̃, D̃) ∈ ConsistentModelSet` belongs to `PrimalQMISet`. -/
theorem consistentModelSet_subset_primalQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ) :
    ConsistentModelSet u y B_v Q S R ⊆ PrimalQMISet u y B_v Q S R := by
  rintro ⟨Ctilde, Dtilde⟩ ⟨V, hV, hRes⟩
  rw [mem_primalQMISet_iff, primal_qmi_of_residual u y B_v Q S R Ctilde Dtilde V hRes]
  simpa using hV.mul_mul_conjTranspose_same B_v

private lemma primalNoiseBlock_eq_fromBlocks {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (hQ : Q.IsSymm) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hR : R.IsSymm) :
    let Pbar := primalNoiseBlock u y B_v Q S R
    Pbar = Matrix.fromBlocks Pbar.toBlocks₁₁ Pbar.toBlocks₁₂ (Pbar.toBlocks₁₂)ᵀ Pbar.toBlocks₂₂ ∧
    Pbar.toBlocks₁₁.IsSymm ∧ Pbar.toBlocks₂₂.IsSymm := by
  intro Pbar; have htr : Pbarᵀ = Pbar := (primalNoiseBlock_isSymm u y B_v hQ S hR).eq
  have h21 : Pbar.toBlocks₂₁ = (Pbar.toBlocks₁₂)ᵀ := by
    ext i j; simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
      (congrFun (congrFun htr (Sum.inr i)) (Sum.inl j)).symm
  exact ⟨by rw [← h21]; exact Pbar.fromBlocks_toBlocks.symm,
    by ext i j; simpa [Matrix.toBlocks₁₁] using congrFun (congrFun htr (Sum.inl i)) (Sum.inl j),
    by ext i j; simpa [Matrix.toBlocks₂₂] using congrFun (congrFun htr (Sum.inr i)) (Sum.inr j)⟩

/-- Under Assumption 1 and invertibility of `primalNoiseBlock`, `PrimalQMISet ⊆ DualQMISet`. -/
theorem primalQMISet_subset_dualQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (hQsymm : Q.IsSymm) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) :
    PrimalQMISet u y B_v Q S R ⊆ DualQMISet u y B_v Q S R := by
  obtain ⟨hfb, h11, h22⟩ := primalNoiseBlock_eq_fromBlocks u y B_v hQsymm S hRsymm
  have hQbar_neg := neg_topLeft_primalNoiseBlock_posDef u y B_v S R hUnit hQneg
  rintro ⟨Ctilde, Dtilde⟩ hp; rw [mem_primalQMISet_iff] at hp
  rw [mem_dualQMISet_iff, dualNoiseBlock_def]; rw [hfb] at hp hUnit ⊢
  exact dualisation_posSemidef h11 h22 hUnit hQbar_neg (Matrix.fromCols Ctilde Dtilde) hp

/-- Under Assumption 1 and invertibility of `primalNoiseBlock`, every consistent model
`(C̃, D̃) ∈ ConsistentModelSet` belongs to `DualQMISet` (for arbitrary `B_v`). -/
theorem consistentModelSet_subset_dualQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (hQsymm : Q.IsSymm) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) :
    ConsistentModelSet u y B_v Q S R ⊆ DualQMISet u y B_v Q S R :=
  (consistentModelSet_subset_primalQMISet u y B_v Q S R).trans
    (primalQMISet_subset_dualQMISet u y B_v hQsymm S hRsymm hQneg hUnit)

private lemma dualisation_converse {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Qbar : Matrix α α ℝ} {Sbar : Matrix α β ℝ} {Rbar : Matrix β β ℝ}
    (hQsymm : Qbar.IsSymm) (hRsymm : Rbar.IsSymm)
    (hUnit : IsUnit (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)) (hQneg : (-Qbar).PosDef)
    (W₀ W : Matrix β α ℝ)
    (hPrimal₀ : ((Matrix.fromRows (-W₀ᵀ) (1 : Matrix β β ℝ))ᵀ *
      Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar *
      Matrix.fromRows (-W₀ᵀ) (1 : Matrix β β ℝ)).PosSemidef)
    (hDual : (-((Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ *
      (Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar)⁻¹ *
      Matrix.fromRows (1 : Matrix α α ℝ) W)).PosSemidef) :
    ((Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ))ᵀ * Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar *
      Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ)).PosSemidef := by
  let Pbar := Matrix.fromBlocks Qbar Sbar Sbarᵀ Rbar
  have hRtilde_pos := (dualisation_schur_core hQsymm hRsymm hUnit hQneg W₀ hPrimal₀).2
  have hPinvSymm : (Pbar⁻¹).IsSymm := by
    have hPbarSymm : Pbar.IsSymm := by rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hQsymm.eq,
      hRsymm.eq, Matrix.transpose_transpose]
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hPbarSymm.eq]
  let Qtilde := (Pbar⁻¹).toBlocks₁₁; let Stilde := (Pbar⁻¹).toBlocks₁₂
  let Rtilde := (Pbar⁻¹).toBlocks₂₂
  have hPinv_fb : Pbar⁻¹ = Matrix.fromBlocks Qtilde Stilde Stildeᵀ Rtilde := by
    have h21 : (Pbar⁻¹).toBlocks₂₁ = Stildeᵀ := by
      ext i j; simpa [Stilde, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using
        (congrFun (congrFun hPinvSymm.eq (Sum.inr i)) (Sum.inl j)).symm
    rw [← h21]; exact (Pbar⁻¹).fromBlocks_toBlocks.symm
  have hQtSymm : Qtilde.IsSymm := by
    ext i j; simpa [Qtilde, Matrix.toBlocks₁₁] using
      congrFun (congrFun hPinvSymm.eq (Sum.inl i)) (Sum.inl j)
  let Pswap : Matrix (β ⊕ α) (α ⊕ β) ℝ := Matrix.fromBlocks 0 1 1 0
  let PdualSwap := Matrix.fromBlocks (-Rtilde) (-Stildeᵀ) (-Stildeᵀ)ᵀ (-Qtilde)
  have hSwap_eq : PdualSwap = Pswap * (-Pbar⁻¹) * Pswapᵀ := by
    rw [hPinv_fb]; simp [PdualSwap, Pswap, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg]
  have hSwap_inv_mul : PdualSwap * (Pswap * (-Pbar) * Pswapᵀ) = 1 := by
    have hPT : Pswapᵀ * Pswap = 1 := by
      simp [Pswap, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hPP : Pswap * Pswapᵀ = 1 := by
      simp [Pswap, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have hPinvP := Matrix.nonsing_inv_mul Pbar ((Matrix.isUnit_iff_isUnit_det Pbar).mp hUnit)
    rw [hSwap_eq, show (Pswap * (-Pbar⁻¹) * Pswapᵀ) * (Pswap * (-Pbar) * Pswapᵀ) =
        Pswap * ((-Pbar⁻¹) * ((Pswapᵀ * Pswap) * (-Pbar))) * Pswapᵀ by simp [Matrix.mul_assoc],
      hPT, Matrix.one_mul, neg_mul_neg, hPinvP, Matrix.mul_one, hPP]
  have hDualAsPrimal : ((Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ))ᵀ * PdualSwap *
      Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ)).PosSemidef := by
    have hrow : Pswapᵀ * Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ) = Matrix.fromRows 1 W := by
      simp [Pswap, Matrix.fromBlocks_transpose, fromBlocks_mul_fromRows]
    rw [show (Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ))ᵀ * PdualSwap *
        Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ) =
        -((Matrix.fromRows (1 : Matrix α α ℝ) W)ᵀ * Pbar⁻¹ * Matrix.fromRows 1 W) by
      rw [hSwap_eq, show (Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ))ᵀ *
          (Pswap * (-Pbar⁻¹) * Pswapᵀ) * Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ) =
          (Pswapᵀ * Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ))ᵀ * (-Pbar⁻¹) *
            (Pswapᵀ * Matrix.fromRows (-(-Wᵀ)ᵀ) (1 : Matrix α α ℝ)) by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc], hrow]
      simp [Matrix.mul_neg, Matrix.neg_mul]]; exact hDual
  have hStep := dualisation_posSemidef (posDef_real_iff.mp hRtilde_pos).1.neg hQtSymm.neg
    (isUnit_of_mul_eq_one hSwap_inv_mul) (by simpa using hRtilde_pos) (-Wᵀ) hDualAsPrimal
  have hrow₂ : Pswapᵀ * Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ) = Matrix.fromRows (-Wᵀ) 1 := by
    simp [Pswap, Matrix.fromBlocks_transpose, fromBlocks_mul_fromRows]
  have hStep_eq : -((Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ))ᵀ * PdualSwap⁻¹ *
      Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ)) =
      (Matrix.fromRows (-Wᵀ) (1 : Matrix β β ℝ))ᵀ * Pbar * Matrix.fromRows (-Wᵀ) 1 := by
    rw [eq_nonsing_inv_of_mul_eq_one hSwap_inv_mul,
      show -((Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ))ᵀ * (Pswap * (-Pbar) * Pswapᵀ) *
          Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ)) =
          -((Pswapᵀ * Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ))ᵀ * (-Pbar) *
            (Pswapᵀ * Matrix.fromRows (1 : Matrix β β ℝ) (-Wᵀ))) by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc], hrow₂]
    simp [Matrix.mul_neg, Matrix.neg_mul]
  rwa [hStep_eq] at hStep

/-- When `PrimalQMISet` is nonempty, `PrimalQMISet = DualQMISet` by dualising the swapped
inverse block matrix. -/
theorem primalQMISet_eq_dualQMISet {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ}
    (hQsymm : Q.IsSymm) (S : Matrix (Fin (N - l)) (Fin m_v) ℝ)
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R))
    (hne : (PrimalQMISet u y B_v Q S R).Nonempty) :
    PrimalQMISet u y B_v Q S R = DualQMISet u y B_v Q S R := by
  refine Subset.antisymm (primalQMISet_subset_dualQMISet u y B_v hQsymm S hRsymm hQneg hUnit) ?_
  obtain ⟨⟨C₀, D₀⟩, hp₀⟩ := hne
  obtain ⟨hfb, h11, h22⟩ := primalNoiseBlock_eq_fromBlocks u y B_v hQsymm S hRsymm
  have hQbar_neg := neg_topLeft_primalNoiseBlock_posDef u y B_v S R hUnit hQneg
  rw [mem_primalQMISet_iff] at hp₀; rintro ⟨Ctilde, Dtilde⟩ hd
  rw [mem_dualQMISet_iff, dualNoiseBlock_def] at hd
  rw [mem_primalQMISet_iff]; dsimp only; rw [hfb] at hp₀ hUnit hd ⊢
  exact dualisation_converse h11 h22 hUnit hQbar_neg (Matrix.fromCols C₀ D₀)
    (Matrix.fromCols Ctilde Dtilde) hp₀ hd

/-- Exact consistent model set equivalence `Σ = DualQMISet` (`eq:noise_set`) when `B_v` is
invertible (`m_v = m`, `IsUnit B_v`) and `ConsistentModelSet` is nonempty. -/
theorem consistentModelSet_eq_dualQMISet {m l N : ℕ} (u y : ℕ → Fin m → ℝ)
    {B_v : Matrix (Fin m) (Fin m) ℝ} (hBv : IsUnit B_v)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R))
    (hne : (ConsistentModelSet u y B_v Q S R).Nonempty) :
    ConsistentModelSet u y B_v Q S R = DualQMISet u y B_v Q S R := by
  have hBinvB := Matrix.nonsing_inv_mul B_v ((Matrix.isUnit_iff_isUnit_det B_v).mp hBv)
  have hPrimal_eq : ConsistentModelSet u y B_v Q S R = PrimalQMISet u y B_v Q S R := by
    refine Subset.antisymm (consistentModelSet_subset_primalQMISet u y B_v Q S R) ?_
    rintro ⟨Ctilde, Dtilde⟩ hp; rw [mem_primalQMISet_iff] at hp; dsimp only at hp
    let V := B_v⁻¹ * (dataYXi y l N - Ctilde * dataXi u y l N - Dtilde * dataUXi u l N)
    have hRes : dataYXi y l N = Ctilde * dataXi u y l N + Dtilde * dataUXi u l N + B_v * V := by
      have hBBinv := Matrix.mul_nonsing_inv B_v ((Matrix.isUnit_iff_isUnit_det B_v).mp hBv)
      dsimp [V]; rw [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]; abel
    rw [primal_qmi_of_residual u y B_v Q S R Ctilde Dtilde V hRes] at hp
    refine ⟨V, mem_noiseSet_iff.mpr ?_, hRes⟩
    have hBT : B_vᵀ * (B_v⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hBinvB, Matrix.transpose_one]
    have hcong := hp.mul_mul_conjTranspose_same B_v⁻¹
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hcong
    rwa [show B_v⁻¹ * (B_v * ((Matrix.fromRows Vᵀ (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows Vᵀ 1) * B_vᵀ) * (B_v⁻¹)ᵀ =
        (B_v⁻¹ * B_v) * ((Matrix.fromRows Vᵀ 1)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
          Matrix.fromRows Vᵀ 1) * (B_vᵀ * (B_v⁻¹)ᵀ) by simp [Matrix.mul_assoc],
      hBinvB, hBT, Matrix.one_mul, Matrix.mul_one] at hcong
  rw [hPrimal_eq]
  exact primalQMISet_eq_dualQMISet u y B_v hQsymm S hRsymm hQneg hUnit (hPrimal_eq ▸ hne)

end Dualisation

end Papers.arxiv_2603_05239
