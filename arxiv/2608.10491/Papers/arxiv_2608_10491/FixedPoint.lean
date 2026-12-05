module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Papers.arxiv_2608_10491.CompanionSpectral
public import Papers.arxiv_2608_10491.StochasticProcess

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Fixed Points, Global Stability, Zero-Drift Absorption, Memory Monotonicity, and Friedman Urns

Existence, uniqueness, global asymptotic convergence, zero-drift absorption, non-homogeneous
monotonicity in memory size, closed-form two-node equilibria, and finite-memory Friedman-urn
specializations for opinion dynamics with memory loss and communication delays (`arXiv:2608.10491`),
proved entirely under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
* `\label{thm:fixed_pt}`, `\label{eqn:P_star_matrix}`: Section 1.
* `\label{rem:C1_zero}` and zero-drift absorption: Section 2.
* `\label{rem:non_homo}`, `\label{thm:conjecture}`: Section 3.
* `\label{rem:Friedman}`, `\label{eqn:ratio}`: Section 4.

## Formalization Notes

See `README.md#formalization-notes` regarding the swapped agent superscripts in the two-node
closed-form equilibrium formula `\label{eqn:fix_pt_nonhomo_twonodes}` and the lag-$(L + 1)$ shift
in the companion-matrix recurrence.
-/

public section

open Filter MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Matrix BigOperators Topology

namespace Papers.arxiv_2608_10491

/-! ### 1. Homogeneous fixed point, uniqueness, and global stability -/

section Homogeneous

variable {N : ℕ} {S : MemorySchedule N} {S_mat : Matrix (Fin N) (Fin N) ℝ}

/-- Action of `I_N - (c₂ * M) • S_mat` on the all-ones vector for a row-stochastic `S_mat`. -/
theorem one_sub_smul_rowStochastic_mulVec_const (M : ℕ)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₂ : ℝ) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 - c₂ * (M : ℝ)) • (fun _ ↦ (1 : ℝ)) := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
  simp_rw [mul_one, Matrix.sum_row_of_mem_rowStochastic hsto i, mul_one]

private lemma one_sub_smul_mulVec_homoFixedPtVec (M : ℕ)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat) *ᵥ homoFixedPtVec N M c₁ c₂ =
      fun _ ↦ c₁ := by
  have hden : 1 - c₂ * (M : ℝ) ≠ 0 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self c₂) (Nat.cast_nonneg (α := ℝ) M)]
  have hvec : homoFixedPtVec N M c₁ c₂ = homoFixedPtScalar M c₁ c₂ • (fun _ ↦ (1 : ℝ)) := by
    ext i; simp [homoFixedPtVec_apply]
  rw [hvec, Matrix.mulVec_smul, one_sub_smul_rowStochastic_mulVec_const M hsto c₂, smul_smul,
    homoFixedPtScalar_def, div_mul_cancel₀ c₁ hden]
  ext i; simp

/-- Inverse action `(I_N - (c₂ * M) • S_mat)⁻¹ *ᵥ (fun _ ↦ c₁) = homoFixedPtVec N M c₁ c₂`. -/
theorem inv_one_sub_smul_rowStochastic_mulVec_const (M : ℕ)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat)⁻¹ *ᵥ (fun _ ↦ c₁) =
      homoFixedPtVec N M c₁ c₂ := by
  have hU := isUnit_one_sub_smul_rowSubstochastic M
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) hc₂
  rw [← one_sub_smul_mulVec_homoFixedPtVec M hsto c₁ hc₂, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- For constant parameters and row-stochastic `S_mat`, `nonHomoFixedPt` reduces to
`homoFixedPtVec`. -/
theorem nonHomoFixedPt_const_eq_homoFixedPtVec (M : ℕ)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    nonHomoFixedPt S_mat M (fun _ ↦ c₁) (fun _ ↦ c₂) = homoFixedPtVec N M c₁ c₂ := by
  rw [nonHomoFixedPt_def, nonHomoCoeffMatrix_const, homoCoeffMatrix_def, smul_smul, mul_comm]
  exact inv_one_sub_smul_rowStochastic_mulVec_const M hsto c₁ hc₂

/-- The homogeneous equilibrium satisfies `P = ((c₂ * M) • S_mat) *ᵥ P + fun _ ↦ c₁`. -/
theorem homoFixedPt_spec (M : ℕ) (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ)
    {c₂ : ℝ} (hc₂ : |c₂| * M < 1) :
    homoFixedPtVec N M c₁ c₂ =
      ((c₂ * (M : ℝ)) • S_mat) *ᵥ homoFixedPtVec N M c₁ c₂ + fun _ ↦ c₁ := by
  ext i
  have hi := congrFun (one_sub_smul_mulVec_homoFixedPtVec M hsto c₁ hc₂) i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
  rw [Pi.add_apply]; linarith

/-- Uniqueness of the solution to `P = ((c₂ * M) • S_mat) *ᵥ P + fun _ ↦ c₁`. -/
theorem homoFixedPt_unique (M : ℕ) (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ)
    {c₂ : ℝ} (hc₂ : |c₂| * M < 1) {P : Fin N → ℝ}
    (hP : P = ((c₂ * (M : ℝ)) • S_mat) *ᵥ P + fun _ ↦ c₁) :
    P = homoFixedPtVec N M c₁ c₂ := by
  have hU := isUnit_one_sub_smul_rowSubstochastic M
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) hc₂
  have h1 : ((1 : Matrix (Fin N) (Fin N) ℝ) - (c₂ * (M : ℝ)) • S_mat) *ᵥ P = fun _ ↦ c₁ := by
    ext i; have hi := congrFun hP i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  rw [← inv_one_sub_smul_rowStochastic_mulVec_const M hsto c₁ hc₂, ← h1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Uniqueness of the fixed point of the repaired homogeneous companion operator. -/
theorem homoFixedPt_companion_unique (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : |c₂| * S.memorySize < 1) {x : (Fin (memoryDepth S + 1) × Fin N) → ℝ}
    (hx : x = repairedCompanion S (homoCoeffMatrix c₂ S_mat) (memoryDepth S) *ᵥ x +
      headBlockVec (fun _ ↦ c₁)) :
    x = blockConstantVec (memoryDepth S + 1) (homoFixedPtVec N S.memorySize c₁ c₂) := by
  have hrow := sum_abs_shiftedBlockCoeffs_lt_one hS
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) (c₂ := fun _ ↦ c₂) (fun _ ↦ hc₂)
  rw [nonHomoCoeffMatrix_const] at hrow; rw [repairedCompanion_def] at hx
  have huniq := eq_blockConstantVec_of_blockCompanion_fixedPt _ hrow hx
  rwa [sum_shiftedBlockCoeffs_eq hS, homoCoeffMatrix_def, smul_smul, mul_comm,
    inv_one_sub_smul_rowStochastic_mulVec_const S.memorySize hsto c₁ hc₂] at huniq

/-- Uniqueness of the fixed point of the literal `L`-block homogeneous companion operator. -/
theorem homoFixedPt_literalCompanion_unique (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : |c₂| * S.memorySize < 1) {x : (Fin (memoryDepth S) × Fin N) → ℝ}
    (hx : x = literalCompanion S (homoCoeffMatrix c₂ S_mat) (memoryDepth S) *ᵥ x +
      headBlockVec (fun _ ↦ c₁)) :
    x = blockConstantVec (memoryDepth S) (homoFixedPtVec N S.memorySize c₁ c₂) := by
  have hrow := sum_abs_literalBlockCoeffs_lt_one hS
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) (c₂ := fun _ ↦ c₂) (fun _ ↦ hc₂)
  rw [nonHomoCoeffMatrix_const] at hrow; rw [literalCompanion_def] at hx
  have huniq := eq_blockConstantVec_of_blockCompanion_fixedPt _ hrow hx
  rwa [sum_literalBlockCoeffs_eq hS, homoCoeffMatrix_def, smul_smul, mul_comm,
    inv_one_sub_smul_rowStochastic_mulVec_const S.memorySize hsto c₁ hc₂] at huniq

/-- Global asymptotic convergence of the non-homogeneous Ionescu–Tulcea belief vector to
`nonHomoFixedPt S_mat S.memorySize c₁ c₂`. -/
theorem tendsto_opinionBelief_nonHomo (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t) atTop
      (𝓝 (nonHomoFixedPt S_mat S.memorySize c₁ c₂)) := by
  have hS_nn := (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
  have hrow_le : ∀ i, ∑ j, S_mat i j + (0 : Fin N → ℝ) i ≤ 1 := fun i ↦ by
    rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i]
  have hrow := sum_abs_shiftedBlockCoeffs_lt_one hS
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) (fun i ↦ (hnh i).2.2)
  have hrec : ∀ t, S.activationTime + 1 ≤ t →
      beliefBlockVec hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow_le hX₀ hpre hnh (t + 1) =
        blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S)) *ᵥ
          beliefBlockVec hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow_le hX₀ hpre hnh t +
          headBlockVec c₁ := fun t ht ↦ by
    simpa only [repairedCompanion_def, effectiveDrift_rowStochastic_zero hsto c₁] using
      beliefBlockVec_recurrence hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow_le hX₀ hpre hnh ht
  have hblk := tendsto_blockCompanion_affine_from _ hrow hrec
  rw [sum_shiftedBlockCoeffs_eq hS, ← nonHomoFixedPt_def] at hblk
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simpa only [beliefBlockVec_apply, Fin.val_zero, Nat.sub_zero, blockConstantVec_apply,
    ← opinionBelief_eq_forcedBelief hS hsto hX₀ hpre hnh] using (tendsto_pi_nhds.mp hblk) (0, i)

/-- Coordinatewise convergence of the non-homogeneous Ionescu–Tulcea agent beliefs. -/
theorem tendsto_opinionBelief_nonHomo_apply (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (i : Fin N) :
    Tendsto (fun t ↦ opinionBelief hS hsto hX₀ hpre hnh t i) atTop
      (𝓝 (nonHomoFixedPt S_mat S.memorySize c₁ c₂ i)) :=
  tendsto_pi_nhds.mp (tendsto_opinionBelief_nonHomo hS hsto hX₀ hpre hnh) i

/-- **Global stability of the homogeneous equilibrium**: the belief vector converges to
`homoFixedPtVec N S.memorySize c₁ c₂`, independent of `S_mat`, `X₀`, and the schedule `S` of
memory size `S.memorySize`. -/
theorem tendsto_opinionBelief_homo (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ c₁ + c₂ * K ∧ c₁ + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize c₁ c₂) :
    Tendsto
      (fun t ↦ opinionBelief hS hsto (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂) hX₀
        (fun _ ↦ hpre) (fun _ ↦ hfeas) t)
      atTop (𝓝 (homoFixedPtVec N S.memorySize c₁ c₂)) := by
  simpa only [nonHomoFixedPt_const_eq_homoFixedPtVec S.memorySize hsto c₁ hfeas.2.2] using
    tendsto_opinionBelief_nonHomo hS hsto (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂) hX₀
      (fun _ ↦ hpre) (fun _ ↦ hfeas)

/-- Coordinatewise convergence of homogeneous agent beliefs to `homoFixedPtScalar`. -/
theorem tendsto_opinionBelief_homo_apply (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ c₁ + c₂ * K ∧ c₁ + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize c₁ c₂) (i : Fin N) :
    Tendsto
      (fun t ↦ opinionBelief hS hsto (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂) hX₀
        (fun _ ↦ hpre) (fun _ ↦ hfeas) t i)
      atTop (𝓝 (homoFixedPtScalar S.memorySize c₁ c₂)) := by
  simpa only [homoFixedPtVec_apply] using
    tendsto_pi_nhds.mp (tendsto_opinionBelief_homo hS hsto hX₀ hpre hfeas) i

/-- Strict monotonicity of the homogeneous scalar fixed point in memory size `M`. -/
theorem homoFixedPtScalar_strictMono_memorySize {M₁ M₂ : ℕ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hM : M₁ < M₂) (hbound : c₂ * M₂ < 1) :
    homoFixedPtScalar M₁ c₁ c₂ < homoFixedPtScalar M₂ c₁ c₂ := by
  rw [homoFixedPtScalar_def, homoFixedPtScalar_def]
  have hM' : (M₁ : ℝ) < (M₂ : ℝ) := Nat.cast_lt.mpr hM
  exact div_lt_div_of_pos_left hc₁ (by linarith) (by nlinarith)

end Homogeneous

/-! ### 2. Zero-drift case `c₁ = 0` and absorption -/

section ZeroDrift

variable {N : ℕ} {S : MemorySchedule N} {S_mat : Matrix (Fin N) (Fin N) ℝ}

/-- When the baseline drift `c₁` vanishes, the homogeneous scalar fixed point equals `0`. -/
@[simp]
theorem homoFixedPtScalar_zero_left (M : ℕ) (c₂ : ℝ) : homoFixedPtScalar M 0 c₂ = 0 := by
  rw [homoFixedPtScalar_def, zero_div]

/-- Under zero homogeneous drift `c₁ = 0`, every agent's belief converges to `0`. -/
theorem tendsto_opinionBelief_zero_drift (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ 0 + c₂ * K ∧ 0 + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize 0 c₂) (i : Fin N) :
    Tendsto
      (fun t ↦ opinionBelief hS hsto (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀
        (fun _ ↦ hpre) (fun _ ↦ hfeas) t i)
      atTop (𝓝 0) := by
  simpa only [homoFixedPtScalar_zero_left] using
    tendsto_opinionBelief_homo_apply hS hsto hX₀ hpre hfeas i

private lemma opinionMeasure_Ico_all_false_step (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) {a n : ℕ} (han : a ≤ n + 1) :
    let A : Set ((m : Finset.Iic n) → Fin N → Bool) :=
      {u | ∀ m : Finset.Iic n, a ≤ m.1 → ∀ j, u m j = false}
    opinionMeasure hS hsto hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Ico a (n + 2), ∀ j, ω m j = false} =
      ∫⁻ u in A,
        opinionStepKernel hS (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (b := 0) (fun _ ↦ le_rfl)
          (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
          hX₀ hpre hnh n u {fun _ ↦ false}
        ∂((opinionMeasure hS hsto hX₀ hpre hnh).map (frestrictLe n)) := by
  intro A
  have hset : {ω : ℕ → Fin N → Bool | ∀ m ∈ Finset.Ico a (n + 2), ∀ j, ω m j = false} =
      {ω : ℕ → Fin N → Bool | frestrictLe n ω ∈ A ∧ ω (n + 1) = fun _ ↦ false} := by
    ext ω; simp only [Set.mem_ofPred_eq, funext_iff, Finset.mem_Ico, A]
    refine ⟨fun h ↦ ⟨fun m hm1 j ↦ h m.1 ⟨hm1, by have := Finset.mem_Iic.mp m.2; omega⟩ j,
      fun j ↦ h (n + 1) ⟨han, by omega⟩ j⟩, fun ⟨h1, h2⟩ m ⟨hm1, hm2⟩ j ↦ ?_⟩
    by_cases hmn : m ≤ n
    · exact h1 ⟨m, Finset.mem_Iic.mpr hmn⟩ hm1 j
    · obtain rfl : m = n + 1 := by omega
      exact h2 j
  rw [hset, opinionMeasure_def,
    forcedOpinion_measure_preimage_frestrictLe_inter_succ hS
      (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (b := 0) (fun _ ↦ le_rfl)
      (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
      hX₀ hpre hnh n .of_discrete (fun _ ↦ false)]

private lemma preimage_frestrictLe_all_false_Ico (a n : ℕ) :
    (frestrictLe (π := fun _ : ℕ ↦ Fin N → Bool) n) ⁻¹'
        {u | ∀ m : Finset.Iic n, a ≤ m.1 → ∀ j, u m j = false} =
      {ω : ℕ → Fin N → Bool | ∀ m ∈ Finset.Ico a (n + 1), ∀ j, ω m j = false} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_Ico]
  exact ⟨fun h m ⟨h1, h2⟩ j ↦ h ⟨m, Finset.mem_Iic.mpr (by omega)⟩ h1 j,
    fun h m h1 j ↦ h m.1 ⟨h1, by have := Finset.mem_Iic.mp m.2; omega⟩ j⟩

private lemma opinionMeasure_Ico_all_false_eq_of_zero (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) {a n : ℕ} (han : a ≤ n + 1)
    (hzero : ∀ u : (m : Finset.Iic n) → Fin N → Bool,
      (∀ m : Finset.Iic n, a ≤ m.1 → ∀ j, u m j = false) →
      ∀ i, stepProb S S_mat 0 c₁ c₂ X₀ n (extendPrefix n u) i = 0) :
    opinionMeasure hS hsto hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Ico a (n + 2), ∀ j, ω m j = false} =
      opinionMeasure hS hsto hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Ico a (n + 1), ∀ j, ω m j = false} := by
  rw [opinionMeasure_Ico_all_false_step hS hsto hX₀ hpre hnh han]
  have hker : ∀ u ∈ ({u : (m : Finset.Iic n) → Fin N → Bool |
      ∀ m : Finset.Iic n, a ≤ m.1 → ∀ j, u m j = false}),
      opinionStepKernel hS (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (b := 0) (fun _ ↦ le_rfl)
        (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
        hX₀ hpre hnh n u {fun _ ↦ false} = 1 := fun u hu ↦ by
    rw [opinionStepKernel_apply_singleton]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hzero u hu i]
  rw [MeasureTheory.setLIntegral_congr_fun .of_discrete hker, MeasureTheory.setLIntegral_const,
    one_mul, Measure.map_apply (by fun_prop) .of_discrete, preimage_frestrictLe_all_false_Ico]

/-- Exact probability `((1 - X₀) ^ N)` that all agents express opinion `false` (`0`) at `t = 1`. -/
theorem opinionMeasure_all_false_one (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    opinionMeasure hS hsto hX₀ hpre hnh {ω | ∀ i, ω 1 i = false} =
      ENNReal.ofReal ((1 - X₀) ^ N) := by
  rw [show {ω : ℕ → Fin N → Bool | ∀ i, ω 1 i = false} =
      {ω | ∀ m ∈ Finset.Ico 1 2, ∀ j, ω m j = false} by ext ω; simp,
    opinionMeasure_Ico_all_false_step hS hsto hX₀ hpre hnh (a := 1) (n := 0) le_rfl]
  have hA_univ : ({u : (m : Finset.Iic 0) → Fin N → Bool |
      ∀ m : Finset.Iic 0, 1 ≤ m.1 → ∀ j, u m j = false}) = Set.univ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro m hm1; have := Finset.mem_Iic.mp m.2; omega
  have hker : ∀ u : (m : Finset.Iic 0) → Fin N → Bool,
      opinionStepKernel hS (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (b := 0) (fun _ ↦ le_rfl)
        (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
        hX₀ hpre hnh 0 u {fun _ ↦ false} = ENNReal.ofReal ((1 - X₀) ^ N) := fun u ↦ by
    rw [opinionStepKernel_apply_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte, stepProb_zero,
      Matrix.sum_row_of_mem_rowStochastic hsto, one_mul, Pi.zero_apply, add_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (sub_nonneg.mpr hX₀.2)]
  simp_rw [hker]
  rw [hA_univ, MeasureTheory.setLIntegral_const, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]

/-- Strictly positive probability of all-false opinions at `t = 1` whenever `X₀ < 1`. -/
theorem opinionMeasure_all_false_one_pos (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1) (hX₀_lt : X₀ < 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    0 < opinionMeasure hS hsto hX₀ hpre hnh {ω | ∀ i, ω 1 i = false} := by
  rw [opinionMeasure_all_false_one hS hsto hX₀ hpre hnh]
  exact ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hX₀_lt) N)

/-- Under zero drift, if every past opinion in agent `i`'s memory sets at step `t ≥ 1` is `false`,
then `stepProb` for agent `i` vanishes. -/
theorem stepProb_zero_drift_eq_zero (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (c₂ : Fin N → ℝ) (X₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) {ω : ℕ → (Fin N → Bool)} {i : Fin N}
    (hall : ∀ j, ∀ n ∈ S.sets j i t, ω n j = false) :
    stepProb S S_mat 0 (fun _ ↦ 0) c₂ X₀ t ω i = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [stepProb_succ, effectiveDrift_apply, Pi.zero_apply, zero_mul, add_zero, zero_add]
  have hsum : ∀ j : Fin N, ∑ n ∈ S.sets j i (s + 1), (if ω n j then (1 : ℝ) else 0) = 0 :=
    fun j ↦ Finset.sum_eq_zero fun n hn ↦ by simp [hall j n hn]
  simp [hsum]

/-- Under zero drift on a finitely recent schedule, if all agents expressed `false` throughout
`1 ≤ m ≤ t`, then every agent's conditional probability at step `t` vanishes. -/
theorem stepProb_zero_drift_of_all_false_Icc (hS : IsFinitelyRecent S)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (c₂ : Fin N → ℝ) (X₀ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {ω : ℕ → (Fin N → Bool)} (hall : ∀ m ∈ Finset.Icc 1 t, ∀ j, ω m j = false) (i : Fin N) :
    stepProb S S_mat 0 (fun _ ↦ 0) c₂ X₀ t ω i = 0 :=
  stepProb_zero_drift_eq_zero S S_mat c₂ X₀ ht fun j n hn ↦
    hall n (Finset.mem_Icc.mpr ⟨(hS.mem_bounds hn).1, (hS.mem_bounds hn).2.le⟩) j

/-- Exact absorption invariance for `c₁ = 0`: for every `t ≥ 1`, the probability that all agents
remain `false` throughout `{1, …, t}` stays identically equal to `((1 - X₀) ^ N)`. -/
theorem opinionMeasure_all_false_Icc (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ 0 + c₂ i * K ∧ 0 + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize (fun _ ↦ 0) c₂) {t : ℕ} (ht : 1 ≤ t) :
    opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Icc 1 t, ∀ j, ω m j = false} =
      ENNReal.ofReal ((1 - X₀) ^ N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; clear ht
  induction k with
  | zero =>
    simpa [show {ω : ℕ → Fin N → Bool | ∀ m ∈ Finset.Icc 1 (0 + 1), ∀ j, ω m j = false} =
        {ω | ∀ j, ω 1 j = false} by ext ω; simp] using
      opinionMeasure_all_false_one hS hsto hX₀ hpre hnh
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1 + 1) = Finset.Ico 1 (k + 1 + 2) from rfl,
      opinionMeasure_Ico_all_false_eq_of_zero hS hsto hX₀ hpre hnh (by omega : 1 ≤ k + 1 + 1)]
    · exact ih
    · intro u hu i
      refine stepProb_zero_drift_of_all_false_Icc hS S_mat c₂ X₀ (by omega) (fun m hm j ↦ ?_) i
      obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
      rw [extendPrefix_apply_le (k + 1) u hmn]; exact hu ⟨m, Finset.mem_Iic.mpr hmn⟩ hm1 j

/-- Permanent absorption probability from `t = 1` onward under zero drift equals
`ENNReal.ofReal ((1 - X₀) ^ N)`. -/
theorem opinionMeasure_all_false_ge_one (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ 0 + c₂ i * K ∧ 0 + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize (fun _ ↦ 0) c₂) :
    opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh {ω | ∀ m, 1 ≤ m → ∀ j, ω m j = false} =
      ENNReal.ofReal ((1 - X₀) ^ N) := by
  let E : ℕ → Set (ℕ → Fin N → Bool) :=
    fun k ↦ {ω | ∀ m ∈ Finset.Icc 1 (k + 1), ∀ j, ω m j = false}
  have hE_eq : {ω : ℕ → Fin N → Bool | ∀ m, 1 ≤ m → ∀ j, ω m j = false} = ⋂ k : ℕ, E k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, E, Finset.mem_Icc]
    exact ⟨fun h k m ⟨h1, _⟩ j ↦ h m h1 j, fun h m h1 j ↦ h (m - 1) m ⟨h1, by omega⟩ j⟩
  have hE_meas : ∀ k, NullMeasurableSet (E k)
      (opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh) := fun k ↦ by
    have hEq : E k = ⋂ (m : Finset.Icc 1 (k + 1)), ⋂ j : Fin N,
        (fun ω : ℕ → Fin N → Bool ↦ ω m.1 j) ⁻¹' {false} := by ext ω; simp [E]
    have hm : MeasurableSet (E k) := by
      rw [hEq]; exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun j ↦
        (measurableSet_singleton false).preimage
          ((measurable_pi_apply j).comp (measurable_pi_apply m.1))
    exact hm.nullMeasurableSet
  have hE_anti : Antitone E := fun a b hab ω h m hm j ↦
    h m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
      have := (Finset.mem_Icc.mp hm).2; omega⟩) j
  rw [hE_eq, hE_anti.measure_iInter hE_meas ⟨0, measure_ne_top _ _⟩]
  have hconst : ∀ k : ℕ, opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh (E k) =
      ENNReal.ofReal ((1 - X₀) ^ N) :=
    fun k ↦ opinionMeasure_all_false_Icc hS hsto hX₀ hpre hnh (Nat.succ_pos k)
  simp_rw [hconst]
  exact ciInf_const

private lemma zero_drift_c₂_pos {M : ℕ} (hM : 0 < M) {c₂ : ℝ}
    (hfeas : IsHomogeneousFeasible M 0 c₂) : 0 < c₂ ∧ c₂ * M < 1 := by
  rcases (isHomogeneousFeasible_iff_cases M 0 c₂).mp hfeas with
    ⟨hpos, _, _, hlt⟩ | ⟨hneg, hlb, _, _⟩
  · exact ⟨hpos, hlt⟩
  · have : (0 : ℝ) < M := Nat.cast_pos.mpr hM; nlinarith

/-- Post-activation upper bound `stepProb ≤ c₂ i * M` under zero drift. -/
theorem stepProb_zero_drift_le_post (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ : Fin N → ℝ}
    (hnh : IsNonHomoFeasible S.memorySize (fun _ ↦ 0) c₂) (X₀ : ℝ) {t : ℕ}
    (ht : S.activationTime < t) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat 0 (fun _ ↦ 0) c₂ X₀ t ω i ≤ c₂ i * S.memorySize := by
  have hc₂_pos := (zero_drift_c₂_pos hS.memorySize_pos (hnh i)).1
  have hS_nn := (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 i
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [stepProb_succ, effectiveDrift_apply, Pi.zero_apply, zero_mul, add_zero, zero_add]
  have hinner : ∀ j : Fin N,
      ∑ n ∈ S.sets j i (s + 1), (if ω n j then (1 : ℝ) else 0) ≤ S.memorySize := fun j ↦ by
    calc ∑ n ∈ S.sets j i (s + 1), (if ω n j then (1 : ℝ) else 0)
        ≤ ∑ _n ∈ S.sets j i (s + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by by_cases h : ω n j = true <;> simp [h]
      _ = S.memorySize := by simp [hS.card_sets j i ht]
  have hsum : ∑ j : Fin N, S_mat i j *
      ∑ n ∈ S.sets j i (s + 1), (if ω n j then (1 : ℝ) else 0) ≤ S.memorySize := by
    calc _ ≤ ∑ j : Fin N, S_mat i j * (S.memorySize : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hinner j) (hS_nn j)
      _ = S.memorySize := by
          rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hsto i, one_mul]
  exact mul_le_mul_of_nonneg_left hsum hc₂_pos.le

/-- Uniform strictly positive post-activation single-step probability of transitioning to the
all-false state under zero homogeneous drift (independent of `X₀` and prior history `u`). -/
theorem opinionStepKernel_zero_drift_all_false_ge (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {hS_nn : ∀ i j, 0 ≤ S_mat i j}
    {hrow : ∀ i, ∑ j, S_mat i j + (0 : Fin N → ℝ) i ≤ 1} {c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ 0 + c₂ * K ∧ 0 + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize 0 c₂) {n : ℕ} (hn : S.activationTime < n)
    (u : (m : Finset.Iic n) → Fin N → Bool) :
    ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ≤
      opinionStepKernel hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow
        (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀ (fun _ ↦ hpre) (fun _ ↦ hfeas) n u
        {fun _ ↦ false} := by
  have hlt := (zero_drift_c₂_pos hS.memorySize_pos hfeas).2
  have hnh : IsNonHomoFeasible (N := N) S.memorySize (fun _ ↦ 0) (fun _ ↦ c₂) :=
    (isNonHomoFeasible_iff _ _ _).mpr fun _ ↦ hfeas
  rw [show opinionStepKernel hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow
        (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀ (fun _ ↦ hpre) (fun _ ↦ hfeas) =
      opinionStepKernel hS hS_nn (b := 0) (fun _ ↦ le_rfl) hrow
        (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀ (fun _ ↦ hpre) hnh from rfl,
    opinionStepKernel_apply_singleton,
    ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - c₂ * S.memorySize)]
  calc ENNReal.ofReal (1 - c₂ * S.memorySize) ^ N
      = ∏ _i : Fin N, ENNReal.ofReal (1 - c₂ * S.memorySize) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod fun i _ ↦ by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
          (stepProb_zero_drift_le_post hS hsto hnh X₀ hn (extendPrefix n u) i) 1)

/-- Quantitative lower bound on the probability of hitting an all-false post-activation window of
length `k` starting at `T + 2` under zero homogeneous drift (valid even when `X₀ = 1`). -/
theorem opinionMeasure_zero_drift_window_ge (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ 0 + c₂ * K ∧ 0 + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize 0 c₂) (k : ℕ) :
    ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ^ k ≤
      opinionMeasure hS hsto (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀
        (fun _ ↦ hpre) (fun _ ↦ hfeas)
        {ω | ∀ m ∈ Finset.Ico (S.activationTime + 2) (S.activationTime + 2 + k),
          ∀ j, ω m j = false} := by
  have hnh : IsNonHomoFeasible (N := N) S.memorySize (fun _ ↦ 0) (fun _ ↦ c₂) := fun _ ↦ hfeas
  let μ := opinionMeasure hS hsto hX₀ (fun _ ↦ hpre) hnh
  change ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ^ k ≤ μ _
  induction k with
  | zero =>
    have hset : {ω : ℕ → Fin N → Bool |
        ∀ m ∈ Finset.Ico (S.activationTime + 2) (S.activationTime + 2 + 0),
          ∀ j, ω m j = false} = Set.univ := by ext ω; simp
    rw [pow_zero, hset, measure_univ]
  | succ k ih =>
    let n : ℕ := S.activationTime + 1 + k
    let A : Set ((m : Finset.Iic n) → Fin N → Bool) :=
      {u | ∀ m : Finset.Iic n, S.activationTime + 2 ≤ m.1 → ∀ j, u m j = false}
    rw [show S.activationTime + 2 + (k + 1) = n + 2 by omega,
      opinionMeasure_Ico_all_false_step hS hsto hX₀ (fun _ ↦ hpre) hnh (by omega)]
    calc ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ^ (k + 1)
        = ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) *
            ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ^ k := pow_succ' _ _
      _ ≤ ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) * μ ((frestrictLe n) ⁻¹' A) := by
            rw [preimage_frestrictLe_all_false_Ico, show n + 1 = S.activationTime + 2 + k by omega]
            exact mul_le_mul_right ih _
      _ = ∫⁻ _ in A, ENNReal.ofReal ((1 - c₂ * S.memorySize) ^ N) ∂(μ.map (frestrictLe n)) := by
            rw [MeasureTheory.setLIntegral_const, Measure.map_apply (by fun_prop) .of_discrete]
      _ ≤ _ := MeasureTheory.setLIntegral_mono' .of_discrete fun u _ ↦
            opinionStepKernel_zero_drift_all_false_ge hS hsto hX₀ hpre hfeas (by omega) u

/-- Strictly positive probability of hitting a post-activation all-false window of length
`memoryDepth S + 1`, holding even when `X₀ = 1`. -/
theorem opinionMeasure_zero_drift_post_window_pos (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ K < S.activationTime, 0 ≤ 0 + c₂ * K ∧ 0 + c₂ * K ≤ 1)
    (hfeas : IsHomogeneousFeasible S.memorySize 0 c₂) :
    0 < opinionMeasure hS hsto (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ c₂) hX₀
      (fun _ ↦ hpre) (fun _ ↦ hfeas)
      {ω | ∀ m ∈ Finset.Ico (S.activationTime + 2)
          (S.activationTime + 2 + (memoryDepth S + 1)), ∀ j, ω m j = false} := by
  have hlt := (zero_drift_c₂_pos hS.memorySize_pos hfeas).2
  exact lt_of_lt_of_le
    (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hlt) N)) _)
    (opinionMeasure_zero_drift_window_ge hS hsto hX₀ hpre hfeas (memoryDepth S + 1))

/-- Once a trajectory hits an all-false window of length `memoryDepth S + 1` starting at `T + 2`,
zero drift traps all agents at `false` for every subsequent time step with unchanged probability. -/
theorem opinionMeasure_zero_drift_post_absorption_eq (hS : IsFinitelyRecent S)
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) {c₂ : Fin N → ℝ} {X₀ : ℝ}
    (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ 0 + c₂ i * K ∧ 0 + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize (fun _ ↦ 0) c₂) (r : ℕ) :
    opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Ico (S.activationTime + 2)
            (S.activationTime + 2 + (memoryDepth S + 1) + r), ∀ j, ω m j = false} =
      opinionMeasure hS hsto (c₁ := fun _ ↦ 0) hX₀ hpre hnh
        {ω | ∀ m ∈ Finset.Ico (S.activationTime + 2)
            (S.activationTime + 2 + (memoryDepth S + 1)), ∀ j, ω m j = false} := by
  induction r with
  | zero => simp
  | succ r ih =>
    let n : ℕ := S.activationTime + 2 + memoryDepth S + r
    rw [show S.activationTime + 2 + (memoryDepth S + 1) + (r + 1) = n + 2 by omega,
      opinionMeasure_Ico_all_false_eq_of_zero hS hsto hX₀ hpre hnh
        (by omega : S.activationTime + 2 ≤ n + 1)]
    · simpa only [show n + 1 = S.activationTime + 2 + (memoryDepth S + 1) + r by omega] using ih
    · intro u hu i
      refine stepProb_zero_drift_eq_zero S S_mat c₂ X₀ (by omega) fun j m hm ↦ ?_
      obtain ⟨k, hk, _, rfl⟩ := (hS.mem_sets_iff_delayOffsets j i (by omega) m).mp hm
      have hk_le := le_memoryDepth_of_mem_delayOffsets hk
      have hk_pos := (hS.mem_delayOffsets_bounds hk).1
      rw [extendPrefix_apply_le n u (by omega)]
      exact hu ⟨n - k, Finset.mem_Iic.mpr (by omega)⟩ (by dsimp [n]; omega) j

end ZeroDrift

/-! ### 3. Non-homogeneous fixed point, memory monotonicity, and two-node closed form -/

section NonHomogeneous

variable {N : ℕ} {S_mat : Matrix (Fin N) (Fin N) ℝ}

/-- Spectral radius of `(M : ℝ) • nonHomoCoeffMatrix c₂ S_mat` is strictly less than `1` for any
row-substochastic matrix `S_mat` with `|c₂ i| * M < 1`. -/
theorem perronRoot_smul_nonHomoCoeffMatrix_lt_one (M : ℕ) (hsto : S_mat.IsRowSubstochastic)
    {c₂ : Fin N → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    Matrix.perronRoot ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) < 1 := by
  cases Nat.eq_zero_or_pos M with
  | inl hM =>
    subst hM; simpa using perronRoot_smul_rowSubstochastic_lt_one 0 hsto (c₂ := 0) (by simp)
  | inr hM =>
    exact perronRoot_nonHomoCoeffMatrix_mul_memorySize_lt_one
      (isFinitelyRecent_standardMemorySchedule (N := N) hM le_rfl) hsto hc₂

/-- Invertibility of `I_N - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat`. -/
theorem isUnit_one_sub_smul_nonHomoCoeffMatrix (M : ℕ) (hsto : S_mat.IsRowSubstochastic)
    {c₂ : Fin N → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_smul_nonHomoCoeffMatrix_lt_one M hsto hc₂)

/-- `nonHomoFixedPt S_mat M c₁ c₂` satisfies
`P = ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ P + c₁`. -/
theorem nonHomoFixedPt_spec (M : ℕ) (hsto : S_mat.IsRowSubstochastic) (c₁ : Fin N → ℝ)
    {c₂ : Fin N → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    nonHomoFixedPt S_mat M c₁ c₂ =
      ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ nonHomoFixedPt S_mat M c₁ c₂ + c₁ := by
  have hU := isUnit_one_sub_smul_nonHomoCoeffMatrix M hsto hc₂
  have hmul : ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ
      nonHomoFixedPt S_mat M c₁ c₂ = c₁ := by
    rw [nonHomoFixedPt_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]
  ext i; have hi := congrFun hmul i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
  rw [Pi.add_apply]; linarith

/-- Uniqueness of the solution to `P = ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ P + c₁`. -/
theorem nonHomoFixedPt_unique (M : ℕ) (hsto : S_mat.IsRowSubstochastic) (c₁ : Fin N → ℝ)
    {c₂ : Fin N → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) {P : Fin N → ℝ}
    (hP : P = ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ P + c₁) :
    P = nonHomoFixedPt S_mat M c₁ c₂ := by
  have hU := isUnit_one_sub_smul_nonHomoCoeffMatrix M hsto hc₂
  have h1 : ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) *ᵥ P = c₁ := by
    ext i; have hi := congrFun hP i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  rw [nonHomoFixedPt_def, ← h1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Entrywise nonnegativity of `(I_N - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹`. -/
theorem inv_one_sub_nonHomoCoeffMatrix_nonneg (M : ℕ) (hsto : S_mat.IsRowSubstochastic)
    {c₂ : Fin N → ℝ} (hc₂_nn : ∀ i, 0 ≤ c₂ i) (hc₂_lt : ∀ i, c₂ i * M < 1) (i j : Fin N) :
    0 ≤ ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ i j := by
  have hc₂_abs : ∀ k, |c₂ k| * M < 1 := fun k ↦ by rw [abs_of_nonneg (hc₂_nn k)]; exact hc₂_lt k
  have hAnn : ∀ a b, 0 ≤ ((M : ℝ) • nonHomoCoeffMatrix c₂ S_mat) a b := fun a b ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, nonHomoCoeffMatrix_apply]
    exact mul_nonneg (Nat.cast_nonneg M) (mul_nonneg (hc₂_nn a) (hsto.nonneg a b))
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hAnn
    (perronRoot_smul_nonHomoCoeffMatrix_lt_one M hsto hc₂_abs) i j

/-- Entrywise comparison `I_N ≤ (I_N - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹`. -/
theorem one_le_inv_one_sub_nonHomoCoeffMatrix (M : ℕ) (hsto : S_mat.IsRowSubstochastic)
    {c₂ : Fin N → ℝ} (hc₂_nn : ∀ i, 0 ≤ c₂ i) (hc₂_lt : ∀ i, c₂ i * M < 1) (i j : Fin N) :
    (1 : Matrix (Fin N) (Fin N) ℝ) i j ≤
      ((1 : Matrix (Fin N) (Fin N) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)⁻¹ i j := by
  let A : Matrix (Fin N) (Fin N) ℝ := (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat
  have hc₂_abs : ∀ k, |c₂ k| * M < 1 := fun k ↦ by rw [abs_of_nonneg (hc₂_nn k)]; exact hc₂_lt k
  have hU := isUnit_one_sub_smul_nonHomoCoeffMatrix M hsto hc₂_abs
  have hid : (1 - A)⁻¹ = 1 + A * (1 - A)⁻¹ := by
    have hmul := Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    rw [sub_mul, one_mul] at hmul; exact eq_add_of_sub_eq hmul
  have hprod_nn : 0 ≤ (A * (1 - A)⁻¹) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_
      (inv_one_sub_nonHomoCoeffMatrix_nonneg M hsto hc₂_nn hc₂_lt k j)
    dsimp only [A]; rw [Matrix.smul_apply, smul_eq_mul, nonHomoCoeffMatrix_apply]
    exact mul_nonneg (Nat.cast_nonneg M) (mul_nonneg (hc₂_nn i) (hsto.nonneg i k))
  change (1 : Matrix (Fin N) (Fin N) ℝ) i j ≤ (1 - A)⁻¹ i j
  rw [hid, Matrix.add_apply]; linarith

/-- Lower bound `c₁ i ≤ nonHomoFixedPt S_mat M c₁ c₂ i` for nonnegative `c₁, c₂`. -/
theorem nonHomoFixedPt_ge_c₁ (M : ℕ) (hsto : S_mat.IsRowSubstochastic) {c₁ c₂ : Fin N → ℝ}
    (hc₁_nn : ∀ i, 0 ≤ c₁ i) (hc₂_nn : ∀ i, 0 ≤ c₂ i) (hc₂_lt : ∀ i, c₂ i * M < 1) (i : Fin N) :
    c₁ i ≤ nonHomoFixedPt S_mat M c₁ c₂ i := by
  rw [nonHomoFixedPt_def, Matrix.mulVec, dotProduct]
  simpa [Matrix.one_apply] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right
      (one_le_inv_one_sub_nonHomoCoeffMatrix M hsto hc₂_nn hc₂_lt i j) (hc₁_nn j)

/-- **Unconditional strict monotonicity of the non-homogeneous fixed point in memory size**:
for any row-stochastic `S_mat`, strictly positive `c₁, c₂`, and `M₁ < M₂` with `c₂ i * M₂ < 1`,
every coordinate of `nonHomoFixedPt S_mat M c₁ c₂` strictly increases from `M₁` to `M₂`. -/
theorem nonHomoFixedPt_strictMono_memorySize (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i) {M₁ M₂ : ℕ} (hM : M₁ < M₂)
    (hbound : ∀ i, c₂ i * M₂ < 1) (i : Fin N) :
    nonHomoFixedPt S_mat M₁ c₁ c₂ i < nonHomoFixedPt S_mat M₂ c₁ c₂ i := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
  have hM' : (M₁ : ℝ) < (M₂ : ℝ) := Nat.cast_lt.mpr hM
  have hbound₁ : ∀ k, c₂ k * M₁ < 1 := fun k ↦
    lt_trans (mul_lt_mul_of_pos_left hM' (hc₂ k)) (hbound k)
  have habs₁ : ∀ k, |c₂ k| * M₁ < 1 := fun k ↦ by rw [abs_of_pos (hc₂ k)]; exact hbound₁ k
  have habs₂ : ∀ k, |c₂ k| * M₂ < 1 := fun k ↦ by rw [abs_of_pos (hc₂ k)]; exact hbound k
  let A := nonHomoCoeffMatrix c₂ S_mat
  let P₁ := nonHomoFixedPt S_mat M₁ c₁ c₂
  let P₂ := nonHomoFixedPt S_mat M₂ c₁ c₂
  have hP₁ := nonHomoFixedPt_spec M₁ hsub c₁ habs₁
  have hP₂ := nonHomoFixedPt_spec M₂ hsub c₁ habs₂
  let v : Fin N → ℝ := ((M₂ : ℝ) - M₁) • (A *ᵥ P₁)
  have hdiff_eq : ((1 : Matrix (Fin N) (Fin N) ℝ) - (M₂ : ℝ) • A) *ᵥ (P₂ - P₁) = v := by
    ext k; have hk1 := congrFun hP₁ k; have hk2 := congrFun hP₂ k
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v] at hk1 hk2 ⊢; linarith
  have hU₂ := isUnit_one_sub_smul_nonHomoCoeffMatrix M₂ hsub habs₂
  have hPdiff : P₂ - P₁ = ((1 : Matrix (Fin N) (Fin N) ℝ) - (M₂ : ℝ) • A)⁻¹ *ᵥ v := by
    rw [← hdiff_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU₂), Matrix.one_mulVec]
  have hv_pos : ∀ k : Fin N, 0 < v k := fun k ↦ by
    have hge := nonHomoFixedPt_ge_c₁ M₁ hsub (fun j ↦ (hc₁ j).le) (fun j ↦ (hc₂ j).le) hbound₁
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N, 0 < S_mat k j := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hsub.nonneg k j)
      linarith [Matrix.sum_row_of_mem_rowStochastic hsto k]
    have hsum_pos : 0 < ∑ j : Fin N, S_mat k j * P₁ j :=
      lt_of_lt_of_le (mul_pos hj₀ (lt_of_lt_of_le (hc₁ j₀) (hge j₀)))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hsub.nonneg k j)
          (le_trans (hc₁ j).le (hge j))) (Finset.mem_univ j₀))
    have hAP : (A *ᵥ P₁) k = c₂ k * ∑ j : Fin N, S_mat k j * P₁ j := by
      rw [Matrix.mulVec, dotProduct]
      simp_rw [A, nonHomoCoeffMatrix_apply, mul_assoc, ← Finset.mul_sum]
    rw [show v k = ((M₂ : ℝ) - M₁) * (A *ᵥ P₁) k from rfl, hAP]
    exact mul_pos (sub_pos.mpr hM') (mul_pos (hc₂ k) hsum_pos)
  have hge_v : v i ≤ (P₂ - P₁) i := by
    rw [hPdiff, Matrix.mulVec, dotProduct]
    simpa [Matrix.one_apply] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right
        (one_le_inv_one_sub_nonHomoCoeffMatrix M₂ hsub (fun k ↦ (hc₂ k).le) hbound i j)
        (hv_pos j).le
  exact sub_pos.mp (lt_of_lt_of_le (hv_pos i) hge_v)

end NonHomogeneous

section TwoNode

variable {S_mat : Matrix (Fin 2) (Fin 2) ℝ}

/-- Determinant `Δ` of `I_2 - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat` for a two-node network. -/
def twoNodeDet (S_mat : Matrix (Fin 2) (Fin 2) ℝ) (M : ℕ) (c₂ : Fin 2 → ℝ) : ℝ :=
  (1 - (M : ℝ) * c₂ 0 * S_mat 0 0) * (1 - (M : ℝ) * c₂ 1 * S_mat 1 1) -
    ((M : ℝ) * c₂ 0) * ((M : ℝ) * c₂ 1) * S_mat 0 1 * S_mat 1 0

theorem twoNodeDet_def (S_mat : Matrix (Fin 2) (Fin 2) ℝ) (M : ℕ) (c₂ : Fin 2 → ℝ) :
    twoNodeDet S_mat M c₂ =
      (1 - (M : ℝ) * c₂ 0 * S_mat 0 0) * (1 - (M : ℝ) * c₂ 1 * S_mat 1 1) -
        ((M : ℝ) * c₂ 0) * ((M : ℝ) * c₂ 1) * S_mat 0 1 * S_mat 1 0 := by rfl

/-- Identification of `twoNodeDet` with `det (I_2 - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat)`. -/
theorem twoNodeDet_eq_det (S_mat : Matrix (Fin 2) (Fin 2) ℝ) (M : ℕ) (c₂ : Fin 2 → ℝ) :
    twoNodeDet S_mat M c₂ =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (M : ℝ) • nonHomoCoeffMatrix c₂ S_mat).det := by
  rw [Matrix.det_fin_two, twoNodeDet_def]; simp [nonHomoCoeffMatrix_apply]; ring

/-- Strict positivity of `twoNodeDet` for row-substochastic `S_mat` with `|c₂ i| * M < 1`. -/
theorem twoNodeDet_pos (hsto : S_mat.IsRowSubstochastic) (M : ℕ) {c₂ : Fin 2 → ℝ}
    (hc₂ : ∀ i, |c₂ i| * M < 1) : 0 < twoNodeDet S_mat M c₂ := by
  rw [twoNodeDet_def]
  set a : ℝ := (M : ℝ) * c₂ 0; set b : ℝ := (M : ℝ) * c₂ 1
  have ha : |a| < 1 := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M), mul_comm]; exact hc₂ 0
  have hb : |b| < 1 := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M), mul_comm]; exact hc₂ 1
  have hrow0 : S_mat 0 0 + S_mat 0 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hsto.rowSum_le_one 0
  have hrow1 : S_mat 1 0 + S_mat 1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hsto.rowSum_le_one 1
  have hdiag0 : |a| * S_mat 0 1 < 1 - a * S_mat 0 0 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (hsto.nonneg 0 0),
      mul_le_mul_of_nonneg_left hrow0 (abs_nonneg a)]
  have hdiag1 : |b| * S_mat 1 0 < 1 - b * S_mat 1 1 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self b) (hsto.nonneg 1 1),
      mul_le_mul_of_nonneg_left hrow1 (abs_nonneg b)]
  have hmul_lt := mul_lt_mul'' hdiag0 hdiag1
    (mul_nonneg (abs_nonneg a) (hsto.nonneg 0 1)) (mul_nonneg (abs_nonneg b) (hsto.nonneg 1 0))
  have hprod : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self (a * b)
  linarith [mul_le_mul_of_nonneg_right hprod (mul_nonneg (hsto.nonneg 0 1) (hsto.nonneg 1 0))]

private theorem nonHomoFixedPt_fin_two_eq (hsto : S_mat.IsRowSubstochastic) (M : ℕ)
    (c₁ : Fin 2 → ℝ) {c₂ : Fin 2 → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    nonHomoFixedPt S_mat M c₁ c₂ =
      ![((1 - (M : ℝ) * c₂ 1 * S_mat 1 1) * c₁ 0 +
          (M : ℝ) * c₂ 0 * c₁ 1 * S_mat 0 1) / twoNodeDet S_mat M c₂,
        ((1 - (M : ℝ) * c₂ 0 * S_mat 0 0) * c₁ 1 +
          (M : ℝ) * c₂ 1 * c₁ 0 * S_mat 1 0) / twoNodeDet S_mat M c₂] := by
  have hΔ := (twoNodeDet_pos hsto M hc₂).ne'
  symm; refine nonHomoFixedPt_unique M hsto c₁ hc₂ ?_; ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, nonHomoCoeffMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hΔ]; rw [twoNodeDet_def]; ring
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, nonHomoCoeffMatrix_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hΔ]; rw [twoNodeDet_def]; ring

/-- Repaired closed-form equilibrium formula for node `0` of a two-node network. -/
theorem nonHomoFixedPt_fin_two_zero (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2)) (M : ℕ)
    (c₁ : Fin 2 → ℝ) {c₂ : Fin 2 → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    nonHomoFixedPt S_mat M c₁ c₂ 0 =
      ((1 - (M : ℝ) * c₂ 1 * S_mat 1 1) * c₁ 0 + (M : ℝ) * c₂ 0 * c₁ 1 * S_mat 0 1) /
        twoNodeDet S_mat M c₂ := by
  simpa using congrFun
    (nonHomoFixedPt_fin_two_eq (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) M c₁ hc₂) 0

/-- Repaired closed-form equilibrium formula for node `1` of a two-node network. -/
theorem nonHomoFixedPt_fin_two_one (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2)) (M : ℕ)
    (c₁ : Fin 2 → ℝ) {c₂ : Fin 2 → ℝ} (hc₂ : ∀ i, |c₂ i| * M < 1) :
    nonHomoFixedPt S_mat M c₁ c₂ 1 =
      ((1 - (M : ℝ) * c₂ 0 * S_mat 0 0) * c₁ 1 + (M : ℝ) * c₂ 1 * c₁ 0 * S_mat 1 0) /
        twoNodeDet S_mat M c₂ := by
  simpa using congrFun
    (nonHomoFixedPt_fin_two_eq (Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto) M c₁ hc₂) 1

/-- Two-node equilibrium coordinate `0` specialized to memory size `M = 1`. -/
theorem nonHomoFixedPt_fin_two_one_memory_zero (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2))
    (c₁ : Fin 2 → ℝ) {c₂ : Fin 2 → ℝ} (hc₂ : ∀ i, |c₂ i| < 1) :
    nonHomoFixedPt S_mat 1 c₁ c₂ 0 =
      ((1 - c₂ 1 * S_mat 1 1) * c₁ 0 + c₂ 0 * c₁ 1 * S_mat 0 1) /
        ((1 - c₂ 0 * S_mat 0 0) * (1 - c₂ 1 * S_mat 1 1) -
          c₂ 0 * c₂ 1 * S_mat 0 1 * S_mat 1 0) := by
  simpa [twoNodeDet_def] using
    nonHomoFixedPt_fin_two_zero hsto 1 c₁ (fun i ↦ by simpa using hc₂ i)

/-- Two-node equilibrium coordinate `1` specialized to memory size `M = 1`. -/
theorem nonHomoFixedPt_fin_two_one_memory_one (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin 2))
    (c₁ : Fin 2 → ℝ) {c₂ : Fin 2 → ℝ} (hc₂ : ∀ i, |c₂ i| < 1) :
    nonHomoFixedPt S_mat 1 c₁ c₂ 1 =
      ((1 - c₂ 0 * S_mat 0 0) * c₁ 1 + c₂ 1 * c₁ 0 * S_mat 1 0) /
        ((1 - c₂ 0 * S_mat 0 0) * (1 - c₂ 1 * S_mat 1 1) -
          c₂ 0 * c₂ 1 * S_mat 0 1 * S_mat 1 0) := by
  simpa [twoNodeDet_def] using
    nonHomoFixedPt_fin_two_one hsto 1 c₁ (fun i ↦ by simpa using hc₂ i)

end TwoNode

/-! ### 4. Finite-memory Friedman and Pólya urn specializations -/

section FriedmanUrn

variable {p : FriedmanUrn}

/-- Admissible finite-memory Friedman urns with `δ ≠ φ` yield homogeneously feasible affine
bias parameters `(c₁Friedman p M, c₂Friedman p M)`. -/
theorem isHomogeneousFeasible_friedman (hp : IsFriedmanAdmissible p) (M : ℕ)
    (hne : p.diagAdd ≠ p.offDiagAdd) :
    IsHomogeneousFeasible M (c₁Friedman p M) (c₂Friedman p M) := by
  obtain ⟨hρ0, hρ1, hδ, hφ, hsum⟩ := hp
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set D : ℝ := 1 + (M : ℝ) * (p.diagAdd + p.offDiagAdd)
  have hD_pos : 0 < D := by nlinarith
  rw [isHomogeneousFeasible_iff_cases, c₁Friedman_def, c₂Friedman_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr hlt) hD_pos, ?_, ?_, ?_⟩
    · rw [← neg_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD_pos]; nlinarith
    · rw [div_le_one hD_pos]; nlinarith
    · rw [← neg_div, div_mul_eq_mul_div, div_lt_one hD_pos]; nlinarith
  · left
    refine ⟨div_pos (sub_pos.mpr hgt) hD_pos, div_nonneg (by nlinarith) hD_pos.le, ?_, ?_⟩
    · rw [le_sub_iff_add_le, div_mul_eq_mul_div, ← add_div, div_le_one hD_pos]; nlinarith
    · rw [div_mul_eq_mul_div, div_lt_one hD_pos]; nlinarith

/-- Exact relative-bias ratio formula for a network of finite-memory Friedman urns after
activation (`t > S.activationTime`). -/
theorem relBias_friedman_eq {N : ℕ} (S : MemorySchedule N) (p : FriedmanUrn) (M : ℕ)
    {t : ℕ} (ht : S.activationTime < t) (ω : ℕ → (Fin N → Bool)) (i j : Fin N) :
    relBias S (fun _ ↦ c₁Friedman p M) (fun _ ↦ c₂Friedman p M) p.initRatio t ω i j =
      (p.initRatio + (p.diagAdd - p.offDiagAdd) *
          (∑ n ∈ S.sets j i t, if ω n j then (1 : ℝ) else 0) + (M : ℝ) * p.offDiagAdd) /
        (1 + (M : ℝ) * (p.diagAdd + p.offDiagAdd)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [relBias_succ, c₁Friedman_def, c₂Friedman_def]; ring

/-- Closed-form homogeneous equilibrium `(ρ + M φ) / (1 + 2 M φ)` for a finite-memory Friedman
urn (holding for every admissible urn, even when `δ = φ`). -/
theorem homoFixedPtScalar_friedman (hp : IsFriedmanAdmissible p) (M : ℕ) :
    homoFixedPtScalar M (c₁Friedman p M) (c₂Friedman p M) =
      (p.initRatio + (M : ℝ) * p.offDiagAdd) / (1 + 2 * (M : ℝ) * p.offDiagAdd) := by
  obtain ⟨_, _, hδ, hφ, hsum⟩ := hp
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hD : 1 + (M : ℝ) * (p.diagAdd + p.offDiagAdd) ≠ 0 := by nlinarith
  have h1 : 1 - (p.diagAdd - p.offDiagAdd) / (1 + (M : ℝ) * (p.diagAdd + p.offDiagAdd)) * M =
      (1 + 2 * (M : ℝ) * p.offDiagAdd) / (1 + (M : ℝ) * (p.diagAdd + p.offDiagAdd)) := by
    field_simp [hD]; ring
  rw [homoFixedPtScalar_def, c₁Friedman_def, c₂Friedman_def, h1, div_div_div_cancel_right₀ hD]

/-- Large-memory Friedman-urn limit: whenever `φ > 0`, the homogeneous equilibrium converges to
`1 / 2` as `M → ∞`. -/
theorem tendsto_homoFixedPtScalar_friedman (hp : IsFriedmanAdmissible p) (hφ : 0 < p.offDiagAdd) :
    Tendsto (fun M : ℕ ↦ homoFixedPtScalar M (c₁Friedman p M) (c₂Friedman p M)) atTop
      (𝓝 (1 / 2)) := by
  simp_rw [homoFixedPtScalar_friedman hp]
  have hdiv := ((tendsto_const_div_atTop_nhds_zero_nat p.initRatio).add
      (tendsto_const_nhds (x := p.offDiagAdd))).div
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add
      (tendsto_const_nhds (x := 2 * p.offDiagAdd))) (by linarith)
  rw [show (0 + p.offDiagAdd) / (0 + 2 * p.offDiagAdd) = (1 / 2 : ℝ) by
    field_simp [hφ.ne']; ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hMpos]

/-- Pólya urn specialization (`φ = 0`): the homogeneous equilibrium remains identically equal to
the initial red-ball ratio `ρ`, independent of memory size `M`. -/
theorem homoFixedPtScalar_polya (hp : IsFriedmanAdmissible p) (hφ : p.offDiagAdd = 0) (M : ℕ) :
    homoFixedPtScalar M (c₁Friedman p M) (c₂Friedman p M) = p.initRatio := by
  rw [homoFixedPtScalar_friedman hp, hφ]; simp

end FriedmanUrn

end Papers.arxiv_2608_10491
