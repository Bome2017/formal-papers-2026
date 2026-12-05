module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05828.CombDefs
public import Papers.arxiv_2602_05828.NoGo
public import Papers.arxiv_2602_05828.VirtualConjugation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Virtual Simulation and Sample Complexity of the Petz Recovery Map (`arXiv:2602.05828`, §3.3)

This module formalizes Section 3.3 of `arXiv:2602.05828` (`main.tex:414-504`):

1. The **Petz recovery map** `P_{σ, N}(X) = σ^{1/2} N†(N(σ)^{-1/2} X N(σ)^{-1/2}) σ^{1/2}`
   (`main.tex:415`), proving that `P_{σ, N}` is CPTP when `N(σ) > 0` (`main.tex:422`) and recovers
   `σ` from `N(σ)`.
2. Exact virtual-adjoint + teleportation decomposition of `P_{σ, N}` using the three Werner–Holevo
   branches (`main.tex:426-431`).
3. The triangle/Hölder error budget for estimating `Tr[O P_{σ, N}(ω)]` from an approximate channel
   `P^{ε/2}_{σ, N}` (`main.tex:447-466`).
4. Post-selection success probabilities `p_suc` across the three branches (`main.tex:472-488`),
   including the repaired `d_B ± 1` universal lower bounds, exact `1 / d^2` value for unital
   channels, and a concrete counterexample (`d_A = 2, d_B = 4`) refuting the `d_A + 1` denominator
   printed in `main.tex:474, 479-481, 487`.
5. The multiplicative Chernoff lower-tail bound for binomial acceptance counts (`main.tex:491`),
   quadratic sample threshold (`main.tex:495`), and combined union-bound query complexity
   (`main.tex:489-503`).

## Main definitions

* `Papers.«arxiv-2602.05828».petzRecoveryMap`: the Petz recovery map `P_{σ, N}` (`main.tex:415`).
* `Papers.«arxiv-2602.05828».petzPostSelectProb`: branch post-selection success probability
  (`main.tex:474, 479`).
* `Papers.«arxiv-2602.05828».petzAcceptLowerBound`: universal acceptance lower bound
  `η = min(1 / (d_B (d_B + 1)), (1 - ζ_max) / (d_B (d_B - 1)))`.

## Main results

* `Papers.«arxiv-2602.05828».isCPTP_petzRecoveryMap`,
  `Papers.«arxiv-2602.05828».petzRecoveryMap_self`: CPTP property and exact recovery of `σ`.
* `Papers.«arxiv-2602.05828».petzRecoveryMap_eq_virtual_transpose`: exact 3-branch virtual
  Werner–Holevo + teleportation decomposition (`main.tex:426-431`).
* `Papers.«arxiv-2602.05828».petz_approx_error_bound`,
  `Papers.«arxiv-2602.05828».petz_approx_prob_bound`: Hölder/triangle error budget
  (`main.tex:448-466`).
* `Papers.«arxiv-2602.05828».petzPostSelectProb_plus_plus_ge`,
  `Papers.«arxiv-2602.05828».petzPostSelectProb_minus_ge`,
  `Papers.«arxiv-2602.05828».petzPostSelectProb_unital`,
  `Papers.«arxiv-2602.05828».petzPostSelectProb_counterexample_dA2_dB4`: exact post-selection
  formulas, repaired bounds, unital case, and counterexample to the `d_A + 1` denominator.
* `Papers.«arxiv-2602.05828».binomial_chernoff_lower`,
  `Papers.«arxiv-2602.05828».chernoff_quadratic_threshold`,
  `Papers.«arxiv-2602.05828».petz_sample_complexity`: Chernoff lower tail and end-to-end sample
  complexity (`main.tex:489-503`).
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

section PetzMapProperties

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The **Petz recovery map** `P_{σ, Φ}(X) = σ^{1/2} Φ†(Φ(σ)^{-1/2} X Φ(σ)^{-1/2}) σ^{1/2}`
associated with a reference state `σ` and channel `Φ` (`main.tex:415`). -/
noncomputable def petzRecoveryMap (σ : Matrix α α ℂ) (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun X :=
    CFC.sqrt σ * channelAdjoint Φ ((CFC.sqrt (Φ σ))⁻¹ * X * (CFC.sqrt (Φ σ))⁻¹) * CFC.sqrt σ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

theorem petzRecoveryMap_apply (σ : Matrix α α ℂ) (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (X : Matrix β β ℂ) :
    petzRecoveryMap σ Φ X =
      CFC.sqrt σ * channelAdjoint Φ ((CFC.sqrt (Φ σ))⁻¹ * X * (CFC.sqrt (Φ σ))⁻¹) *
        CFC.sqrt σ := by rfl

private lemma cfc_sqrt_inv_props {A : Matrix β β ℂ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧
    ((CFC.sqrt A)⁻¹).IsHermitian := by
  let hH := hA.isHermitian
  let U : Matrix β β ℂ := (hH.eigenvectorUnitary : Matrix β β ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
  have hB : CFC.sqrt A =
      U * Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ :=
    cfc_sqrt_eq_unitary_diag hA.posSemidef
  let Binv : Matrix β β ℂ :=
    U * Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ
  have hright : CFC.sqrt A * Binv = 1 := by
    rw [hB]
    calc
      U * Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (1 : Matrix β β ℂ) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos : 0 < Real.sqrt (hH.eigenvalues i) :=
                Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
                mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hleft : Binv * CFC.sqrt A = 1 := by
    rw [hB]
    calc
      U * Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
              Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (1 : Matrix β β ℂ) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos : 0 < Real.sqrt (hH.eigenvalues i) :=
                Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
                inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hinv_eq : (CFC.sqrt A)⁻¹ = Binv := Matrix.inv_eq_right_inv hright
  refine ⟨by rwa [hinv_eq], by rwa [hinv_eq], ?_⟩
  rw [hinv_eq]
  have hD_herm :
      (Matrix.diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  simp only [Binv, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]

/-- The Petz recovery map recovers the reference state: `P_{σ, Φ}(Φ(σ)) = σ` (`main.tex:415`). -/
theorem petzRecoveryMap_self {σ : Matrix α α ℂ} {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hΦ : IsCPTP Φ) (hσ : σ.PosSemidef) (hΦσ : (Φ σ).PosDef) :
    petzRecoveryMap σ Φ (Φ σ) = σ := by
  have ⟨_, hinv_mul, _⟩ := cfc_sqrt_inv_props hΦσ
  have hmul_inv : CFC.sqrt (Φ σ) * (CFC.sqrt (Φ σ))⁻¹ = 1 := (cfc_sqrt_inv_props hΦσ).1
  have hsq : CFC.sqrt (Φ σ) * CFC.sqrt (Φ σ) = Φ σ :=
    CFC.sqrt_mul_sqrt_self (Φ σ) hΦσ.posSemidef.nonneg
  have hinner : (CFC.sqrt (Φ σ))⁻¹ * Φ σ * (CFC.sqrt (Φ σ))⁻¹ = 1 := by
    calc
      (CFC.sqrt (Φ σ))⁻¹ * Φ σ * (CFC.sqrt (Φ σ))⁻¹
          = (CFC.sqrt (Φ σ))⁻¹ * (CFC.sqrt (Φ σ) * CFC.sqrt (Φ σ)) * (CFC.sqrt (Φ σ))⁻¹ := by
            congr 2; exact hsq.symm
      _ = ((CFC.sqrt (Φ σ))⁻¹ * CFC.sqrt (Φ σ)) * (CFC.sqrt (Φ σ) * (CFC.sqrt (Φ σ))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one]
  rw [petzRecoveryMap_apply, hinner,
    (isUnital_iff _).mp (isUnital_channelAdjoint_of_tp hΦ.tp), Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self σ hσ.nonneg]

/-- The Petz recovery map is CPTP whenever `Φ` is CPTP, `σ ≥ 0`, and `Φ(σ) > 0`
(`main.tex:422`). -/
theorem isCPTP_petzRecoveryMap {σ : Matrix α α ℂ} {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hΦ : IsCPTP Φ) (hσ : σ.PosSemidef) (hΦσ : (Φ σ).PosDef) :
    IsCPTP (petzRecoveryMap σ Φ) := by
  have ⟨hmul_inv, hinv_mul, hinv_herm⟩ := cfc_sqrt_inv_props hΦσ
  have hsqrtσ_herm : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hdecomp : petzRecoveryMap σ Φ =
      (krausMap ({()} : Finset Unit) (fun _ ↦ CFC.sqrt σ)).comp
        ((channelAdjoint Φ).comp
          (krausMap ({()} : Finset Unit) (fun _ ↦ (CFC.sqrt (Φ σ))⁻¹))) := by
    ext X i j
    simp only [petzRecoveryMap_apply, LinearMap.comp_apply, krausMap_apply, Finset.sum_singleton,
      hsqrtσ_herm.eq, hinv_herm.eq]
  refine ⟨?_, ?_⟩
  · rw [hdecomp, isCompletelyPositive_iff]
    intro γ X hX
    rw [tensorIdMap_comp, tensorIdMap_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 := (isCompletelyPositive_krausMap ({()} : Finset Unit)
      (fun _ ↦ (CFC.sqrt (Φ σ))⁻¹)).map_posSemidef_ancilla hX
    have h2 := (isCompletelyPositive_channelAdjoint hΦ.cp).map_posSemidef_ancilla h1
    exact (isCompletelyPositive_krausMap ({()} : Finset Unit)
      (fun _ ↦ CFC.sqrt σ)).map_posSemidef_ancilla h2
  · rw [isTracePreserving_iff]
    intro X
    rw [petzRecoveryMap_apply]
    let Y : Matrix β β ℂ := (CFC.sqrt (Φ σ))⁻¹ * X * (CFC.sqrt (Φ σ))⁻¹
    have htr1 : (CFC.sqrt σ * channelAdjoint Φ Y * CFC.sqrt σ).trace =
        (channelAdjoint Φ Y * σ).trace := by
      calc
        (CFC.sqrt σ * channelAdjoint Φ Y * CFC.sqrt σ).trace
            = (CFC.sqrt σ * (channelAdjoint Φ Y * CFC.sqrt σ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((channelAdjoint Φ Y * CFC.sqrt σ) * CFC.sqrt σ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (channelAdjoint Φ Y * (CFC.sqrt σ * CFC.sqrt σ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (channelAdjoint Φ Y * σ).trace := by rw [CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
    rw [htr1, ← trace_mul_channel_of_hp hΦ.isHermitianPreserving]
    have hsq : CFC.sqrt (Φ σ) * CFC.sqrt (Φ σ) = Φ σ :=
      CFC.sqrt_mul_sqrt_self (Φ σ) hΦσ.posSemidef.nonneg
    have hinner : (CFC.sqrt (Φ σ))⁻¹ * Φ σ * (CFC.sqrt (Φ σ))⁻¹ = 1 := by
      calc
        (CFC.sqrt (Φ σ))⁻¹ * Φ σ * (CFC.sqrt (Φ σ))⁻¹
            = (CFC.sqrt (Φ σ))⁻¹ * (CFC.sqrt (Φ σ) * CFC.sqrt (Φ σ)) * (CFC.sqrt (Φ σ))⁻¹ := by
              congr 2; exact hsq.symm
        _ = ((CFC.sqrt (Φ σ))⁻¹ * CFC.sqrt (Φ σ)) * (CFC.sqrt (Φ σ) * (CFC.sqrt (Φ σ))⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one]
    calc
      (Y * Φ σ).trace
          = ((CFC.sqrt (Φ σ))⁻¹ * (X * ((CFC.sqrt (Φ σ))⁻¹ * Φ σ))).trace := by
            simp only [Y, Matrix.mul_assoc]
      _ = ((X * ((CFC.sqrt (Φ σ))⁻¹ * Φ σ)) * (CFC.sqrt (Φ σ))⁻¹).trace :=
            Matrix.trace_mul_comm _ _
      _ = (X * ((CFC.sqrt (Φ σ))⁻¹ * Φ σ * (CFC.sqrt (Φ σ))⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
      _ = X.trace := by rw [hinner, Matrix.mul_one]

/-- Exact operational decomposition of the Petz recovery map into the three Werner–Holevo
branches composed with postselected channel teleportation (`main.tex:426-431`). -/
theorem petzRecoveryMap_eq_virtual_transpose [Nonempty α] [Nonempty β]
    {σ : Matrix α α ℂ} {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β) (ω : Matrix β β ℂ) :
    let K : Matrix β β ℂ := (CFC.sqrt (Φ σ))⁻¹ * ω * (CFC.sqrt (Φ σ))⁻¹
    petzRecoveryMap σ Φ ω =
      ∑ i : Fin 3,
        ((conjBranchSign i * conjOverhead α β * conjSampleWeight α β i *
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) : ℝ) : ℂ) •
        (CFC.sqrt σ * teleportTransposeOutput (conjBranchChannel α β Φ i) K * CFC.sqrt σ) := by
  intro K
  have hdA_ne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB_ne : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [petzRecoveryMap_apply, ← channelTranspose_channelConj Φ]
  have hconj_eq : channelConj Φ =
      ∑ i : Fin 3, ((conjBranchSign i * conjOverhead α β * conjSampleWeight α β i : ℝ) : ℂ) •
        conjBranchChannel α β Φ i := by
    ext X p q
    rw [channelConj_eq_sum_branches α β hΦ hdA hdB X]
    simp [LinearMap.sum_apply, Matrix.sum_apply]
  have htr_lin :
      channelTranspose (channelConj Φ) K =
        ∑ i : Fin 3, ((conjBranchSign i * conjOverhead α β * conjSampleWeight α β i : ℝ) : ℂ) •
          channelTranspose (conjBranchChannel α β Φ i) K := by
    rw [hconj_eq]
    ext a₁ a₂
    simp only [channelTranspose_apply, choiMatrix_sum, choiMatrix_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext b₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
  rw [htr_lin, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [teleportTransposeOutput_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  congr 1
  push_cast
  field_simp [hdA_ne, hdB_ne]

end PetzMapProperties

section ErrorBudget

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Matrix Hölder inequality for `‖O‖_∞ ≤ 1` (`-I ≤ O ≤ I`) and Hermitian `Δ`:
`|Re Tr(O Δ)| ≤ ‖Δ‖₁`. -/
theorem abs_re_trace_mul_le_traceNorm_of_opNorm_le_one {O Δ : Matrix α α ℂ}
    (hΔ : Δ.IsHermitian) (hO1 : (1 - O).PosSemidef) (hO2 : (1 + O).PosSemidef) :
    |(O * Δ).trace.re| ≤ Δ.traceNorm := by
  rw [abs_le]
  refine ⟨?_, re_trace_mul_le_traceNorm_of_abs_le_one hΔ hO1 hO2⟩
  have hneg := re_trace_mul_le_traceNorm_of_abs_le_one (M := -O) hΔ
    (by simpa [sub_neg_eq_add] using hO2) (by simpa [sub_eq_add_neg] using hO1)
  simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hneg
  linarith

/-- Triangle + Hölder error budget (`main.tex:450-456`): for any observable `O` with `‖O‖_∞ ≤ 1`,
Hermitian outputs `A, B` (such as `P_{σ, N}(ω)` and `P^{ε/2}_{σ, N}(ω)`), and estimator `ξhat`,
`|Re Tr[O A] - ξhat| ≤ ‖A - B‖₁ + |Re Tr[O B] - ξhat|`. -/
theorem petz_approx_error_bound {O A B : Matrix α α ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO1 : (1 - O).PosSemidef) (hO2 : (1 + O).PosSemidef) (ξhat : ℝ) :
    |(O * A).trace.re - ξhat| ≤ (A - B).traceNorm + |(O * B).trace.re - ξhat| := by
  have hsplit : (O * A).trace.re - ξhat = (O * (A - B)).trace.re + ((O * B).trace.re - ξhat) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_re_trace_mul_le_traceNorm_of_opNorm_le_one (hA.sub hB) hO1 hO2) le_rfl)

/-- Event-inclusion probability guarantee (`main.tex:459-465`): if `‖A - B‖₁ ≤ ε / 2`
deterministically and `Pr(|Re Tr[O B] - ξhat| ≤ ε / 2) ≥ 1 - δ`, then
`Pr(|Re Tr[O A] - ξhat| ≤ ε) ≥ 1 - δ`. -/
theorem petz_approx_prob_bound {Ω : Type*} (p : PMF Ω) (ξhat : Ω → ℝ)
    {O A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hO1 : (1 - O).PosSemidef) (hO2 : (1 + O).PosSemidef) {ε δ : ℝ}
    (hbias : (A - B).traceNorm ≤ ε / 2)
    (hstat : ENNReal.ofReal (1 - δ) ≤
      p.toOuterMeasure { ω | |(O * B).trace.re - ξhat ω| ≤ ε / 2 }) :
    ENNReal.ofReal (1 - δ) ≤
      p.toOuterMeasure { ω | |(O * A).trace.re - ξhat ω| ≤ ε } := by
  refine hstat.trans (p.toOuterMeasure.mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [petz_approx_error_bound hA hB hO1 hO2 (ξhat ω)]

end ErrorBudget

section PostSelectionProbability

variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Post-selection success probability `p_suc` of the teleportation transpose step on branch
`i ∈ {(+,+), (-,-), (+,-)}` with input operator `K = N(σ)^{-1/2} ω N(σ)^{-1/2}`
(`main.tex:474, 479`). -/
noncomputable def petzPostSelectProb (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (i : Fin 3)
    (K : Matrix β β ℂ) : ℝ :=
  (teleportTransposeOutput (conjBranchChannel α β Φ i) K).trace.re / K.trace.re

/-- Universal lower bound `η = min(1 / (d_B (d_B + 1)), (1 - ζ_max) / (d_B (d_B - 1)))` on the
post-selection probability across all three branches (repaired denominator `d_B ± 1` replacing
`d_A ± 1` in `main.tex:474, 479-481, 487`). -/
noncomputable def petzAcceptLowerBound (ζmax : ℝ) : ℝ :=
  min (1 / ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1)))
    ((1 - ζmax) / ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1)))

private lemma conjBranchChannel_one_zero {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) :
    (conjBranchChannel α β Φ 0 1)ᵀ =
      (((Fintype.card β : ℂ) + 1)⁻¹) • ((Fintype.card α : ℂ) • 1 + Φ 1) := by
  rw [conjBranchChannel_zero]
  simp only [LinearMap.comp_apply,
    (isUnital_iff _).mp (isUnital_wernerHolevoPlus (α := α)), wernerHolevoPlus_apply,
    (isTracePreserving_iff _).mp hΦ.tp, Matrix.trace_one, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose]

private lemma conjBranchChannel_one_neg {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) {i : Fin 3} (hi : i = 1 ∨ i = 2) :
    (conjBranchChannel α β Φ i 1)ᵀ =
      (((Fintype.card β : ℂ) - 1)⁻¹) • ((Fintype.card α : ℂ) • 1 - Φ 1) := by
  rcases hi with rfl | rfl
  · rw [conjBranchChannel_one]
    simp only [LinearMap.comp_apply,
      (isUnital_iff _).mp (isUnital_wernerHolevoMinus hdA), wernerHolevoMinus_apply,
      (isTracePreserving_iff _).mp hΦ.tp, Matrix.trace_one, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]
  · rw [conjBranchChannel_two]
    simp only [LinearMap.comp_apply,
      (isUnital_iff _).mp (isUnital_wernerHolevoPlus (α := α)), wernerHolevoMinus_apply,
      (isTracePreserving_iff _).mp hΦ.tp, Matrix.trace_one, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]

/-- Exact post-selection success probability on branch `(+,+)` (`i = 0`):
`p_suc(+,+) = Re Tr[(1 / (d_B + 1)) (I_B + Φ(I_A / d_A)) K] / (d_B Re Tr(K))`. -/
theorem petzPostSelectProb_plus_plus_eq [Nonempty α] [Nonempty β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) (K : Matrix β β ℂ) :
    petzPostSelectProb α β Φ 0 K =
      ((((((Fintype.card β : ℂ) + 1)⁻¹) •
        (1 + ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace.re) /
        ((Fintype.card β : ℝ) * K.trace.re) := by
  have hdA_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hdA : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [petzPostSelectProb]
  rw [teleportTransposeOutput_eq, Matrix.trace_smul, smul_eq_mul, trace_channelTranspose,
    conjBranchChannel_one_zero α β hΦ]
  have hfactor :
      (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) *
        ((((Fintype.card β : ℂ) + 1)⁻¹ • ((Fintype.card α : ℂ) • 1 + Φ 1)) * K).trace =
      ((Fintype.card β : ℂ)⁻¹) *
        ((((Fintype.card β : ℂ) + 1)⁻¹ • (1 + ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace := by
    have hmat :
        ((Fintype.card α : ℂ)⁻¹) • ((Fintype.card α : ℂ) • (1 : Matrix β β ℂ) + Φ 1) =
          1 + ((Fintype.card α : ℂ)⁻¹) • Φ 1 := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hdA, one_smul]
    simp only [← hmat, smul_comm ((Fintype.card β : ℂ) + 1)⁻¹, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, mul_inv]
    ring
  rw [hfactor]
  have hinv_cast : ((Fintype.card β : ℂ)⁻¹) = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hinv_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Universal lower bound on branch `(+,+)` (`i = 0`):
`p_suc(+,+) ≥ 1 / (d_B (d_B + 1))` for every CPTP channel `Φ` and nonzero PSD `K`. -/
theorem petzPostSelectProb_plus_plus_ge [Nonempty α] [Nonempty β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    {K : Matrix β β ℂ} (hK : K.PosSemidef) (hKtr : 0 < K.trace.re) :
    1 / ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1)) ≤ petzPostSelectProb α β Φ 0 K := by
  have hdA_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  rw [petzPostSelectProb_plus_plus_eq α β hΦ K]
  have hΦ1_pos : (Φ 1).PosSemidef := hΦ.cp.map_posSemidef Matrix.PosSemidef.one
  have hterm_nn : 0 ≤ (((Fintype.card α : ℂ)⁻¹ • Φ 1) * K).trace.re := by
    have hnn : (0 : ℂ) ≤ (Fintype.card α : ℂ)⁻¹ := by
      have hcast : (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card α : ℂ)⁻¹ := by
        push_cast; rfl
      rw [← hcast]
      exact Complex.nonneg_iff.mpr
        ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
    exact posSemidef_trace_mul_re_nonneg (hΦ1_pos.smul hnn) hK
  have hnum_ge : K.trace.re / ((Fintype.card β : ℝ) + 1) ≤
      ((((((Fintype.card β : ℂ) + 1)⁻¹) • (1 + ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace.re) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : (((Fintype.card β : ℂ) + 1)⁻¹) = ((((Fintype.card β : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re]
    have hinv_nn : 0 ≤ ((Fintype.card β : ℝ) + 1)⁻¹ := by positivity
    rw [div_eq_inv_mul]
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (Fintype.card β : ℝ) * K.trace.re ≤
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1)) *
        (K.trace.re / ((Fintype.card β : ℝ) + 1)) := by
    field_simp [(show (Fintype.card β : ℝ) + 1 ≠ 0 by positivity)]
    exact le_rfl
  have hpos : 0 ≤ (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnum_ge hpos
  linarith

/-- Exact post-selection success probability on branches `(-,-)` and `(+,-)` (`i = 1, 2`):
`p_suc(x,-) = Re Tr[(1 / (d_B - 1)) (I_B - Φ(I_A / d_A)) K] / (d_B Re Tr(K))`. -/
theorem petzPostSelectProb_minus_eq [Nonempty α]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) {i : Fin 3} (hi : i = 1 ∨ i = 2) (K : Matrix β β ℂ) :
    petzPostSelectProb α β Φ i K =
      ((((((Fintype.card β : ℂ) - 1)⁻¹) •
        (1 - ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace.re) /
        ((Fintype.card β : ℝ) * K.trace.re) := by
  have hdA_ne : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [petzPostSelectProb]
  rw [teleportTransposeOutput_eq, Matrix.trace_smul, smul_eq_mul, trace_channelTranspose,
    conjBranchChannel_one_neg α β hΦ hdA hi]
  have hfactor :
      (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) *
        ((((Fintype.card β : ℂ) - 1)⁻¹ • ((Fintype.card α : ℂ) • 1 - Φ 1)) * K).trace =
      ((Fintype.card β : ℂ)⁻¹) *
        ((((Fintype.card β : ℂ) - 1)⁻¹ • (1 - ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace := by
    have hmat :
        ((Fintype.card α : ℂ)⁻¹) • ((Fintype.card α : ℂ) • (1 : Matrix β β ℂ) - Φ 1) =
          1 - ((Fintype.card α : ℂ)⁻¹) • Φ 1 := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hdA_ne, one_smul]
    simp only [← hmat, smul_comm ((Fintype.card β : ℂ) - 1)⁻¹, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, mul_inv]
    ring
  rw [hfactor]
  have hinv_cast : ((Fintype.card β : ℂ)⁻¹) = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hinv_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Universal lower bound on branches `(-,-)` and `(+,-)` (`i = 1, 2`):
if `Φ(I_A / d_A) ≤ ζmax • I_B` (i.e. `ζmax` upper-bounds the maximum eigenvalue of `Φ(I_A / d_A)`),
then `p_suc(x,-) ≥ (1 - ζmax) / (d_B (d_B - 1))`. -/
theorem petzPostSelectProb_minus_ge [Nonempty α] [Nonempty β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    {i : Fin 3} (hi : i = 1 ∨ i = 2) {K : Matrix β β ℂ}
    (hK : K.PosSemidef) (hKtr : 0 < K.trace.re)
    {ζmax : ℝ}
    (hζ : ((ζmax : ℂ) • (1 : Matrix β β ℂ) - ((Fintype.card α : ℂ)⁻¹) • Φ 1).PosSemidef) :
    (1 - ζmax) / ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1)) ≤
      petzPostSelectProb α β Φ i K := by
  have hdB_R : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hdB_pos : (0 : ℝ) < Fintype.card β := by linarith
  have hdB_sub : (0 : ℝ) < (Fintype.card β : ℝ) - 1 := by linarith
  rw [petzPostSelectProb_minus_eq α β hΦ hdA hi K]
  have hdiff : 0 ≤ (((ζmax : ℂ) • 1 - ((Fintype.card α : ℂ)⁻¹) • Φ 1) * K).trace.re :=
    posSemidef_trace_mul_re_nonneg hζ hK
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at hdiff
  have hnum_ge : (1 - ζmax) * K.trace.re / ((Fintype.card β : ℝ) - 1) ≤
      ((((((Fintype.card β : ℂ) - 1)⁻¹) • (1 - ((Fintype.card α : ℂ)⁻¹) • Φ 1)) * K).trace.re) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : (((Fintype.card β : ℂ) - 1)⁻¹) = ((((Fintype.card β : ℝ) - 1)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    have hinv_nn : 0 ≤ ((Fintype.card β : ℝ) - 1)⁻¹ := by positivity
    rw [div_eq_inv_mul]
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 - ζmax) * ((Fintype.card β : ℝ) * K.trace.re) =
      ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1)) *
        ((1 - ζmax) * K.trace.re / ((Fintype.card β : ℝ) - 1)) := by
    field_simp [hdB_sub.ne']
  have hpos : 0 ≤ (Fintype.card β : ℝ) * ((Fintype.card β : ℝ) - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnum_ge hpos
  linarith

/-- Combined branch lower bound: for every branch `i : Fin 3`,
`petzAcceptLowerBound β ζmax ≤ petzPostSelectProb α β Φ i K`. -/
theorem petzAcceptLowerBound_le [Nonempty α] [Nonempty β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    {K : Matrix β β ℂ} (hK : K.PosSemidef) (hKtr : 0 < K.trace.re)
    {ζmax : ℝ}
    (hζ : ((ζmax : ℂ) • (1 : Matrix β β ℂ) - ((Fintype.card α : ℂ)⁻¹) • Φ 1).PosSemidef)
    (i : Fin 3) :
    petzAcceptLowerBound β ζmax ≤ petzPostSelectProb α β Φ i K := by
  fin_cases i
  · exact (min_le_left _ _).trans (petzPostSelectProb_plus_plus_ge α β hΦ hK hKtr)
  · exact (min_le_right _ _).trans
      (petzPostSelectProb_minus_ge α β hΦ hdA hdB (Or.inl rfl) hK hKtr hζ)
  · exact (min_le_right _ _).trans
      (petzPostSelectProb_minus_ge α β hΦ hdA hdB (Or.inr rfl) hK hKtr hζ)

/-- Unital channel specialization (`main.tex:503`): when `Φ` is CPTP and unital, trace
preservation forces `d_A = d_B`, and all three branches succeed with probability `1 / d_B²`. -/
theorem petzPostSelectProb_unital [Nonempty α] [Nonempty β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsCPTP Φ) (hU : IsUnital Φ)
    (hdA : 2 ≤ Fintype.card α) (hdB : 2 ≤ Fintype.card β)
    {K : Matrix β β ℂ} (hKtr : K.trace.re ≠ 0) (i : Fin 3) :
    petzPostSelectProb α β Φ i K = 1 / ((Fintype.card β : ℝ) ^ 2) := by
  have hΦ1 : Φ 1 = 1 := (isUnital_iff _).mp hU
  have hd_eqC : (Fintype.card α : ℂ) = (Fintype.card β : ℂ) := by
    have htr := (isTracePreserving_iff _).mp hΦ.tp 1
    rw [hΦ1, Matrix.trace_one, Matrix.trace_one] at htr
    exact htr.symm
  have hd_eq : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) := by
    have := congrArg Complex.re hd_eqC; simpa using this
  have hdB_R : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hdB
  have hB1 : (Fintype.card β : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card β)
  have hB_sub : (Fintype.card β : ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hB_ne : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  fin_cases i
  · change petzPostSelectProb α β Φ 0 K = _
    rw [petzPostSelectProb_plus_plus_eq α β hΦ K, hΦ1, hd_eqC]
    have hmat :
        (((Fintype.card β : ℂ) + 1)⁻¹) • (1 + ((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) =
          ((Fintype.card β : ℂ)⁻¹) • 1 := by
      ext p q
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, mul_one]; field_simp [hB_ne, hB1]
      · simp [hpq]
    rw [hmat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : ((Fintype.card β : ℂ)⁻¹) = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hKtr, (show (Fintype.card β : ℝ) ≠ 0 by linarith)]
  · change petzPostSelectProb α β Φ 1 K = _
    rw [petzPostSelectProb_minus_eq α β hΦ hdA (Or.inl rfl) K, hΦ1, hd_eqC]
    have hmat :
        (((Fintype.card β : ℂ) - 1)⁻¹) • (1 - ((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) =
          ((Fintype.card β : ℂ)⁻¹) • 1 := by
      ext p q
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, mul_one]; field_simp [hB_ne, hB_sub]
      · simp [hpq]
    rw [hmat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : ((Fintype.card β : ℂ)⁻¹) = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hKtr, (show (Fintype.card β : ℝ) ≠ 0 by linarith)]
  · change petzPostSelectProb α β Φ 2 K = _
    rw [petzPostSelectProb_minus_eq α β hΦ hdA (Or.inr rfl) K, hΦ1, hd_eqC]
    have hmat :
        (((Fintype.card β : ℂ) - 1)⁻¹) • (1 - ((Fintype.card β : ℂ)⁻¹) • (1 : Matrix β β ℂ)) =
          ((Fintype.card β : ℂ)⁻¹) • 1 := by
      ext p q
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, mul_one]; field_simp [hB_ne, hB_sub]
      · simp [hpq]
    rw [hmat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : ((Fintype.card β : ℂ)⁻¹) = (((Fintype.card β : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hKtr, (show (Fintype.card β : ℝ) ≠ 0 by linarith)]

/-- Concrete counterexample (`d_A = 2, d_B = 4`, isometric embedding `V : ℂ² → ℂ⁴`,
`K = |2⟩⟨2|`) demonstrating that `p_suc(+,+) = 1 / 20 < 1 / 12 = 1 / (d_B (d_A + 1))`, refuting
the `d_A + 1` denominator printed in `main.tex:474, 479-481, 487` and confirming the sharp
repaired denominator `d_B + 1`. -/
theorem petzPostSelectProb_counterexample_dA2_dB4 :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
      (K : Matrix (Fin 4) (Fin 4) ℂ),
      IsCPTP Φ ∧ Cslib.Quantum.IsDensityMatrix K ∧
      petzPostSelectProb (Fin 2) (Fin 4) Φ 0 K = 1 / 20 ∧
      petzPostSelectProb (Fin 2) (Fin 4) Φ 0 K <
        1 / ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1)) := by
  let V : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    krausMap ({()} : Finset Unit) (fun _ ↦ V)
  let K : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single ⟨2, by decide⟩ ⟨2, by decide⟩ 1
  have hVV : Vᴴ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
  have hΦ : IsCPTP Φ := by
    refine ⟨isCompletelyPositive_krausMap _ _, ?_⟩
    rw [isTracePreserving_iff]
    intro X
    simp only [Φ, krausMap_apply, Finset.sum_singleton]
    calc
      (V * X * Vᴴ).trace = (V * (X * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * Vᴴ) * V).trace := Matrix.trace_mul_comm _ _
      _ = (X * (Vᴴ * V)).trace := by simp only [Matrix.mul_assoc]
      _ = X.trace := by rw [hVV, Matrix.mul_one]
  have hK : Cslib.Quantum.IsDensityMatrix K := by
    refine ⟨?_, ?_⟩
    · have heq : K = Matrix.vecMulVec (Pi.single (⟨2, by decide⟩ : Fin 4) (1 : ℂ))
          (star (Pi.single (⟨2, by decide⟩ : Fin 4) (1 : ℂ))) := by
        ext i j
        simp only [K, Matrix.single, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.single_apply]
        fin_cases i <;> fin_cases j <;> simp
      rw [heq]
      exact Matrix.posSemidef_vecMulVec_self_star _
    · simp [K, Matrix.trace, Matrix.diag, Matrix.single]
  have hΦ1K : Φ 1 * K = 0 := by
    ext i j
    simp only [Φ, krausMap_apply, Finset.sum_singleton, Matrix.mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Matrix.of_apply, K, Matrix.single, Matrix.zero_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have hprob : petzPostSelectProb (Fin 2) (Fin 4) Φ 0 K = 1 / 20 := by
    rw [petzPostSelectProb_plus_plus_eq (Fin 2) (Fin 4) hΦ K]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hΦ1K, smul_zero,
      add_zero, Matrix.trace_smul, hK.trace_eq_one, smul_eq_mul, mul_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.one_re, mul_one]
    have h5 : (((4 : ℂ) + 1)⁻¹).re = (5 : ℝ)⁻¹ := by
      have hcast : ((4 : ℂ) + 1)⁻¹ = ((5⁻¹ : ℝ) : ℂ) := by push_cast; norm_num
      rw [hcast, Complex.ofReal_re]
    rw [h5]
    norm_num
  refine ⟨Φ, K, hΦ, hK, hprob, ?_⟩
  rw [hprob]
  norm_num

end PostSelectionProbability

section ChernoffAndSampleComplexity

/-- Bernoulli probability mass function on `Bool` with success probability `η ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal η else ENNReal.ofReal (1 - η)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add hη0 (show 0 ≤ 1 - η by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Multiplicative Chernoff lower-tail bound for binomial counts `N ~ B(M, η)`
(`main.tex:491`): `Pr(N ≤ (1 - β) M η) ≤ exp(-β² M η / 2)` for `β ≥ 0` and `η ∈ [0, 1]`. -/
theorem binomial_chernoff_lower (M : ℕ) {η β : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hβ : 0 ≤ β) :
    let B : PMF Bool := bernoulliPMF η hη0 hη1
    let P : PMF (Fin M → Bool) := Cslib.Probability.PMF.pi (fun _ : Fin M ↦ B)
    let count : (Fin M → Bool) → ℕ := fun ω ↦ (Finset.univ.filter fun m : Fin M ↦ ω m = true).card
    (P.toOuterMeasure { ω | (count ω : ℝ) ≤ (1 - β) * (M : ℝ) * η }).toReal ≤
      Real.exp (-(β ^ 2 * (M : ℝ) * η) / 2) := by
  intro B P count
  have hB_true : (B true).toReal = η := by
    simp [B, bernoulliPMF, ENNReal.toReal_ofReal hη0]
  have hB_false : (B false).toReal = 1 - η := by
    simp [B, bernoulliPMF, ENNReal.toReal_ofReal (show 0 ≤ 1 - η by linarith)]
  let f : Bool → ℝ := fun b ↦ if b = true then Real.exp (-β) else 1
  have hf_sum : ∑ b : Bool, (B b).toReal * f b = 1 - η + η * Real.exp (-β) := by
    simp only [Fintype.sum_bool, hB_true, hB_false, f, ↓reduceIte, Bool.false_eq_true, mul_one]
    ring
  have hmgf :
      ∑ ω : Fin M → Bool, (P ω).toReal * Real.exp (-β * (count ω : ℝ)) =
        (1 - η + η * Real.exp (-β)) ^ M := by
    have hprod_term : ∀ ω : Fin M → Bool,
        (P ω).toReal * Real.exp (-β * (count ω : ℝ)) =
          ∏ m : Fin M, (B (ω m)).toReal * f (ω m) := fun ω ↦ by
      have hP_toReal : (P ω).toReal = ∏ m : Fin M, (B (ω m)).toReal := by
        simp only [P, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hexp_prod : Real.exp (-β * (count ω : ℝ)) = ∏ m : Fin M, f (ω m) := by
        have hsum_ind : (count ω : ℝ) = ∑ m : Fin M, if ω m = true then (1 : ℝ) else 0 := by
          simp [count, Finset.sum_boole]
        rw [hsum_ind, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        cases hω : ω m <;> simp [f]
      rw [hP_toReal, hexp_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod_term]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) ↦ (B b).toReal * f b)]
    simp only [hf_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let E : Set (Fin M → Bool) := { ω | (count ω : ℝ) ≤ (1 - β) * (M : ℝ) * η }
  classical
  have hE_meas : (P.toOuterMeasure E).toReal =
      ∑ ω ∈ Finset.univ.filter (· ∈ E), (P ω).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ ω : Fin M → Bool, Set.indicator E P ω) =
        ∑ ω ∈ Finset.univ.filter (· ∈ E), P ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ω ∈ E <;> simp [Set.indicator, h]
    rw [hsum, ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top P ω)]
  have hmarkov : Real.exp (-β * ((1 - β) * (M : ℝ) * η)) * (P.toOuterMeasure E).toReal ≤
      (1 - η + η * Real.exp (-β)) ^ M := by
    rw [hE_meas, Finset.mul_sum, ← hmgf]
    have h1 : ∑ ω ∈ Finset.univ.filter (· ∈ E),
        Real.exp (-β * ((1 - β) * (M : ℝ) * η)) * (P ω).toReal ≤
        ∑ ω ∈ Finset.univ.filter (· ∈ E), (P ω).toReal * Real.exp (-β * (count ω : ℝ)) := by
      refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hωE : (count ω : ℝ) ≤ (1 - β) * (M : ℝ) * η := (Finset.mem_filter.mp hω).2
      rw [mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      nlinarith
    refine h1.trans (Finset.sum_le_univ_sum_of_nonneg fun ω ↦ ?_)
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hone_le_exp : 1 - η + η * Real.exp (-β) ≤ Real.exp (η * (-β + β ^ 2 / 2)) := by
    have hq := Real.exp_neg_le_one_sub_add_sq_div_two hβ
    have hlin : 1 - η + η * Real.exp (-β) ≤ 1 + η * (-β + β ^ 2 / 2) := by nlinarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (η * (-β + β ^ 2 / 2))])
  have hbase_nn : 0 ≤ 1 - η + η * Real.exp (-β) := by
    have : 0 ≤ η * Real.exp (-β) := mul_nonneg hη0 (Real.exp_pos _).le
    linarith
  have hpow : (1 - η + η * Real.exp (-β)) ^ M ≤
      Real.exp ((M : ℝ) * (η * (-β + β ^ 2 / 2))) := by
    calc
      (1 - η + η * Real.exp (-β)) ^ M
          ≤ (Real.exp (η * (-β + β ^ 2 / 2))) ^ M := pow_le_pow_left₀ hbase_nn hone_le_exp M
      _ = Real.exp ((M : ℝ) * (η * (-β + β ^ 2 / 2))) := (Real.exp_nat_mul _ M).symm
  have hcombine := hmarkov.trans hpow
  have hexp_pos : 0 < Real.exp (-β * ((1 - β) * (M : ℝ) * η)) := Real.exp_pos _
  have hmul_pos := mul_le_mul_of_nonneg_left hcombine
    (Real.exp_pos (β * ((1 - β) * (M : ℝ) * η))).le
  rw [← mul_assoc, ← Real.exp_add, show β * ((1 - β) * (M : ℝ) * η) +
      -β * ((1 - β) * (M : ℝ) * η) = 0 by ring, Real.exp_zero, one_mul, ← Real.exp_add]
    at hmul_pos
  refine hmul_pos.trans_eq ?_
  congr 1
  ring

/-- Quadratic inversion of the Chernoff bound (`main.tex:493-496`):
if `M η ≥ n + log(2/δ) + √(log(2/δ)² + 2 n log(2/δ))`, then `β = 1 - n / (M η) ∈ (0, 1)`
satisfies `(1 - β) M η = n` and `exp(-β² M η / 2) ≤ δ / 2`. -/
theorem chernoff_quadratic_threshold {n M_eta δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hquad : n + Real.log (2 / δ) +
      Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)) ≤ M_eta) :
    let β : ℝ := 1 - n / M_eta
    0 < β ∧ β < 1 ∧ (1 - β) * M_eta = n ∧
      Real.exp (-(β ^ 2 * M_eta) / 2) ≤ δ / 2 := by
  intro β
  have hL_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ2)
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)) :=
    Real.sqrt_nonneg _
  have hM_gt_n : n < M_eta := by linarith
  have hM_pos : 0 < M_eta := hn.trans hM_gt_n
  have hβ_pos : 0 < β := by
    simp only [β]
    rw [sub_pos, div_lt_one hM_pos]
    exact hM_gt_n
  have hβ_lt1 : β < 1 := by
    simp only [β]
    have : 0 < n / M_eta := div_pos hn hM_pos
    linarith
  have h1mβ : (1 - β) * M_eta = n := by
    simp only [β]
    field_simp [hM_pos.ne']
    ring
  refine ⟨hβ_pos, hβ_lt1, h1mβ, ?_⟩
  have hrem_ge : Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)) ≤
      M_eta - n - Real.log (2 / δ) := by linarith
  have hsq_le : Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ) ≤
      (M_eta - n - Real.log (2 / δ)) ^ 2 := by
    have harg_nn : 0 ≤ Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ) := by positivity
    calc
      Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)
          = (Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ))) ^ 2 :=
            (Real.sq_sqrt harg_nn).symm
      _ ≤ (M_eta - n - Real.log (2 / δ)) ^ 2 :=
            pow_le_pow_left₀ hsqrt_nn hrem_ge 2
  have hMn_sq : 2 * Real.log (2 / δ) * M_eta ≤ (M_eta - n) ^ 2 := by nlinarith
  have hexp_ge : Real.log (2 / δ) ≤ β ^ 2 * M_eta / 2 := by
    have hβ_eq : β ^ 2 * M_eta / 2 = (M_eta - n) ^ 2 / (2 * M_eta) := by
      simp only [β]
      field_simp [hM_pos.ne']
    rw [hβ_eq, le_div_iff₀ (by positivity)]
    linarith
  calc
    Real.exp (-(β ^ 2 * M_eta) / 2)
        = Real.exp (-(β ^ 2 * M_eta / 2)) := by ring_nf
    _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
    _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
    _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
    _ = δ / 2 := inv_div 2 δ

/-- End-to-end sample complexity of the Petz recovery estimation protocol (`main.tex:489-503`):
if `M` independent attempts succeed each with probability `η ∈ (0, 1]`, and
`M η ≥ n + log(2/δ) + √(log(2/δ)² + 2 n log(2/δ))` where `n` accepted samples achieve Hoeffding
error probability `≤ δ / 2`, then the acceptance failure probability is `≤ δ / 2`, and by the
union bound the combined failure probability `Pr(A) + Pr(B) ≤ δ`. Moreover,
`M ≥ (2 n + 4 log(2/δ)) / η` always satisfies the quadratic threshold (`main.tex:500`). -/
theorem petz_sample_complexity (M : ℕ) {n η δ : ℝ} (hn : 0 < n) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hM : (2 * n + 4 * Real.log (2 / δ)) / η ≤ (M : ℝ)) :
    let B : PMF Bool := bernoulliPMF η hη0.le hη1
    let P : PMF (Fin M → Bool) := Cslib.Probability.PMF.pi (fun _ : Fin M ↦ B)
    let count : (Fin M → Bool) → ℕ := fun ω ↦ (Finset.univ.filter fun m : Fin M ↦ ω m = true).card
    (P.toOuterMeasure { ω | (count ω : ℝ) ≤ n }).toReal ≤ δ / 2 ∧
    (P.toOuterMeasure { ω | (count ω : ℝ) ≤ n }).toReal + δ / 2 ≤ δ := by
  intro B P count
  have hL_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ2)
  have hMη : 2 * n + 4 * Real.log (2 / δ) ≤ (M : ℝ) * η := by
    rwa [div_le_iff₀ hη0] at hM
  have hsqrt_le : Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)) ≤
      n + 3 * Real.log (2 / δ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hquad : n + Real.log (2 / δ) +
      Real.sqrt (Real.log (2 / δ) ^ 2 + 2 * n * Real.log (2 / δ)) ≤ (M : ℝ) * η := by
    linarith
  have ⟨hβ0, _, h1mβ, hexp⟩ := chernoff_quadratic_threshold hn hδ0 hδ2 hquad
  have hcher := binomial_chernoff_lower M hη0.le hη1 hβ0.le
  have hevent : { ω : Fin M → Bool | (count ω : ℝ) ≤ n } =
      { ω : Fin M → Bool | (count ω : ℝ) ≤ (1 - (1 - n / ((M : ℝ) * η))) * (M : ℝ) * η } := by
    ext ω
    have hmul : (1 - (1 - n / ((M : ℝ) * η))) * (M : ℝ) * η = n := by
      rw [mul_assoc]; exact h1mβ
    simp only [Set.mem_ofPred_eq, hmul]
  have hprob : (P.toOuterMeasure { ω | (count ω : ℝ) ≤ n }).toReal ≤ δ / 2 := by
    rw [hevent]
    refine hcher.trans ?_
    simpa [mul_assoc] using hexp
  exact ⟨hprob, by linarith⟩

/-- Concrete non-degenerate witness for the Petz recovery map on the qubit identity channel
(`Fin 2`) with maximally mixed reference state `σ = (1 / 2) I`. -/
theorem petzRecoveryMap_nonvacuity :
    let σ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • 1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
    IsCPTP (petzRecoveryMap σ Φ) ∧ petzRecoveryMap σ Φ (Φ σ) = σ := by
  let σ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.id
  have h2pos : (0 : ℂ) < (2 : ℂ)⁻¹ := by
    have hnn : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      have hcast : (((2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by push_cast; rfl
      rw [← hcast]
      exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; norm_num, by rw [Complex.ofReal_im]⟩
    exact lt_of_le_of_ne hnn (by intro h; have := congrArg Complex.re h.symm; norm_num at this)
  have hσ_pd : σ.PosDef := Matrix.PosDef.one.smul h2pos
  exact ⟨isCPTP_petzRecoveryMap isCPTP_id hσ_pd.posSemidef hσ_pd,
    petzRecoveryMap_self isCPTP_id hσ_pd.posSemidef hσ_pd⟩

end ChernoffAndSampleComplexity

end Papers.arxiv_2602_05828
