module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.CertifiedPrivacyBase
public import Papers.arxiv_2601_19126.PhaseTransition
public import Papers.arxiv_2601_19126.SpectralContinuity

/-!
# Geometry and Phase Transition of Quantum Local Differential Privacy (Theorem 1)

Formalization of Section 1.1 (`\label{thm-main}`, `main.tex:190-222`) and Section 3.3
(`\label{sec:main}`, `main.tex:494-620`) of `arXiv:2601.19126v2`:
`theorem_main_phase_transition` establishes low-entanglement invariance below
`min(log d_max, log d_min^orth)`, monotonicity and global minimum attainment at maximal
entanglement `s = log (M + 1)`, probe-wise strict decrease of `J_max`, entanglement-induced
privatization of non-private channels, global strict decrease of `ε*(s)` above
`max_φ log d_max(K_φ)`, and the certified privacy budget upper bound `certifiedPrivacyBudget`
(`\overline{ε}(s)`, `main.tex:208-218, 579-618`).

## Main definitions

- `depolReplaceChannel3`, `whKrausMat`, `wernerHolevoKraus3`, `wernerHolevoChannel3`: explicit
  `Fin 3` completely depolarizing and Werner-Holevo quantum channels used in the privatization
  witness; see also `certifiedPrivacyBudget` (`\overline{ε}(s)`, `main.tex:208-218, 579-618`) in
  `CertifiedPrivacyBase`.

## Main results

- `jMin_inducedObsAB_zero_eq`, `certifiedPrivacyBudget_zero_eq`: zero-entanglement equivalence
  `overline{ε}(0) = ε*(0)`.
- `jMinRelaxed_mono`, `jMinRelaxed_inducedObsAB_pos_of_log_dMin_lt`,
  `certifiedPrivacyBudget_lt_top_of_log_dMin_lt`, `certifiedPrivacyBudget_strictAntiOn`:
  monotonicity, positivity, finiteness (`overline{ε}(s) < ⊤ → ε*(s) < ⊤`), and strict
  antitonicity of `certifiedPrivacyBudget` (`\overline{ε}(s)`, `main.tex:208-218, 579-618`).
- `theorem_main_phase_transition`: full phase-transition characterization of `optimalPrivacyBudget`
  (`ε*(s)`) and `certifiedPrivacyBudget` (`\overline{ε}(s)`), together with
  `optimalPrivacyBudget_lt_top_of_jMinRelaxed_uniform_pos` and
  `exists_main_phase_transition_privatization_witness`.

## Formalization Notes

1. **Theorem 1(i) orthogonal-marginal threshold (`main.tex:550-564`)**: `d_min` from
   `main.tex:496` must be replaced by the joint orthogonal-marginal degeneracy `dMinOrth`; see
   `thm1_i_dmin_counterexample` and `thm1_i_global_dmin_counterexample` in
   `Papers/arxiv_2601_19126/PhaseTransitionCounterexamples.lean`, and the non-vacuous `(i)` witness
   `exists_main_phase_transition_low_entanglement_witness` in `BlockDepolarizingBounds.lean`.
2. **Theorem 1(ii) certified upper bound & threshold hypotheses (`main.tex:208-218, 570-619`)**:
   `certifiedPrivacyBudget` (`\overline{ε}(s)`) satisfies `ε*(s) ≤ \overline{ε}(s)` on
   `s ≤ log (M + 1)`, `\overline{ε}(0) = ε*(0)`, finiteness transfer
   `\overline{ε}(s) < ⊤ → ε*(s) < ⊤` under uniform `log d_min(μ̃_φ) < s` (in `(ii-c)`, `0 < α₀`
   at the non-private probe ensures `σ_max(K_a) > 0` so `ε*(0) = ⊤`, while uniform
   `log d_min(μ̃_φ) < s` forces `d_min < M + 1` and uniform `J̃_min > 0`), and strict decrease
   `\overline{ε}(s₂) < \overline{ε}(s₁)` whenever uniform `0 < J̃_min(μ̃_φ, s₂)` and
   `log d_max(μ_φ) < s₂ ∨ log d_min(μ̃_φ) < s₂`; for `ε*(s)` in `(ii-d)`, baseline positivity
   `∀ φA φB, 0 < jMin ... 0` (see `thm1_ii_id_counterexample` for `id ⊗ id`) and
   `max_φ log d_max(K_φ) < s₂` yield `ε*(s₂) < ε*(s₁)`. See `Papers/arxiv_2601_19126/README.md`
   (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2601_19126

private lemma jMinRelaxed_set_nonempty {M : ℕ} (μt : Fin (M + 1) → ℝ) {s : ℝ}
    (hs : s ≤ Real.log (M + 1)) :
    { x : ℝ | ∃ lam : Fin (M + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
      s ≤ shannonEntropyVec lam ∧ x = ∑ j, μt j * lam j }.Nonempty := by
  let u : Fin (M + 1) → ℝ := fun _ ↦ ((M + 1 : ℕ) : ℝ)⁻¹
  have hu1 : ∑ j : Fin (M + 1), u j = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))
  have hu_ent : s ≤ shannonEntropyVec u := by
    rw [shannonEntropyVec_uniform (Nat.succ_pos M)]
    simpa [Nat.cast_succ] using hs
  exact ⟨∑ j, μt j * u j, u, fun _ ↦ by positivity, hu1, hu_ent, rfl⟩

private lemma jMinRelaxed_nonneg {M : ℕ} {μt : Fin (M + 1) → ℝ} (hμt : ∀ j, 0 ≤ μt j)
    {s : ℝ} (hs : s ≤ Real.log (M + 1)) : 0 ≤ jMinRelaxed μt s := by
  rw [jMinRelaxed_def]
  refine le_csInf (jMinRelaxed_set_nonempty μt hs) ?_
  rintro _ ⟨lam, hlam0, _, _, rfl⟩
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμt j) (hlam0 j)

/-- At zero entanglement (`s = 0`), the minimal privacy energy of `K_φ = K_A ⊗ K_B` equals the
lowest relaxed eigenvalue product `μ̃_M = α_M β_M = σ_min(K_φ)`. -/
theorem jMin_inducedObsAB_zero_eq {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
    jMin (inducedObsAB ℰA ℰB φA φB) 0 =
      muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) (Fin.last M) := by
  intro KA KB hKA hKB
  have h0_min : (0 : ℝ) ≤ Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1)
      (sortedEigvals KB hKB.1))) :=
    Real.log_nonneg (by exact_mod_cast one_le_dMin _)
  have hmin_ge := ((theorem_min_product ℰA ℰB hφA hφB).1 0 h0_min).2
  have hmin_le : jMin (inducedObsAB ℰA ℰB φA φB) 0 ≤
      muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) (Fin.last M) := by
    obtain ⟨UA, hUA⟩ := exists_unitary_diagonalize_sortedEigvals hKA.1
    obtain ⟨UB, hUB⟩ := exists_unitary_diagonalize_sortedEigvals hKB.1
    let lamLast : Fin (M + 1) → ℝ := fun j ↦ if j = Fin.last M then 1 else 0
    let ψLast := schmidtVec lamLast UA UB
    have hψLast_unit : IsUnitVec ψLast :=
      isUnitVec_schmidtVec (fun j ↦ by dsimp [lamLast]; split_ifs <;> positivity)
        (by simp [lamLast]) UA UB
    have hψLast_mem : ψLast ∈ entangledPureSet (Fin (M + 1)) (Fin (M + 1)) 0 :=
      ⟨hψLast_unit, hψLast_unit.entanglementEntropy_nonneg⟩
    have hψLast_val : privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψLast =
        muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) (Fin.last M) := by
      rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB,
        hUA, hUB, Matrix.diagonal_transpose]
      have hdiag := schmidtEnergyObj_diagonal_eye
        (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) lamLast
        (fun j ↦ by dsimp [lamLast]; split_ifs <;> positivity)
      simp only [schmidtEnergyObj_def, rotatedObs_def, sqrtDiag_def, Matrix.conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one] at hdiag
      rw [hdiag]
      simp [lamLast, muTildeVec_def]
    rw [← hψLast_val, jMin_def]
    exact csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB 0) ⟨ψLast, hψLast_mem, rfl⟩
  exact le_antisymm hmin_le hmin_ge

/-- At zero entanglement (`s = 0`), the certified privacy budget `overline{ε}(0)` coincides with
the exact optimal privacy budget `ε*(0)`. -/
theorem certifiedPrivacyBudget_zero_eq {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1))) :
    certifiedPrivacyBudget ℰA ℰB 0 = optimalPrivacyBudget ℰA ℰB 0 := by
  have hratio : optimalCertifiedPrivacyRatio ℰA ℰB 0 = optimalPrivacyRatio ℰA ℰB 0 := by
    rw [optimalCertifiedPrivacyRatio_def, optimalPrivacyRatio_def]
    refine iSup_congr fun φA ↦ iSup_congr fun φB ↦ ?_
    rw [certifiedPrivacyRatio_def, privacyRatio_def]
    have hKA := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA.1)
    have hKB := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB.1)
    have hμt_anti : Antitone (muTildeVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1)) :=
      fun _ _ hij ↦ by
        simp only [muTildeVec_def]
        exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hKA.1 hij)
          (sortedEigvals_nonneg_of_posSemidef hKB _)
    have h0_min : (0 : ℝ) ≤ Real.log (dMin (muTildeVec (sortedEigvals _ hKA.1)
        (sortedEigvals _ hKB.1))) :=
      Real.log_nonneg (by exact_mod_cast one_le_dMin _)
    have hrel := jMinRelaxed_of_le_log_dMin hμt_anti h0_min
    have hjmin := jMin_inducedObsAB_zero_eq ℰA ℰB φA.2 φB.2
    dsimp only at hjmin
    rw [hrel, hjmin]
  rw [certifiedPrivacyBudget_def, optimalPrivacyBudget_def, hratio]

/-- Monotonicity of the relaxed minimal privacy energy `J̃_min(μt, s)` for
`s₁ ≤ s₂ ≤ log (M + 1)`. -/
theorem jMinRelaxed_mono {M : ℕ} (μt : Fin (M + 1) → ℝ)
    {s₁ s₂ : ℝ} (hs12 : s₁ ≤ s₂) (hs2_hi : s₂ ≤ Real.log (M + 1)) :
    jMinRelaxed μt s₁ ≤ jMinRelaxed μt s₂ := by
  have hbdd1 : BddBelow { x : ℝ | ∃ lam : Fin (M + 1) → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
      s₁ ≤ shannonEntropyVec lam ∧ x = ∑ j, μt j * lam j } := by
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty μt
    refine ⟨m, ?_⟩
    rintro _ ⟨lam, hlam0, hlam1, _, rfl⟩
    calc m = ∑ j : Fin (M + 1), m * lam j := by rw [← Finset.mul_sum, hlam1, mul_one]
      _ ≤ ∑ j : Fin (M + 1), μt j * lam j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (hlam0 j)
  rw [jMinRelaxed_def, jMinRelaxed_def]
  refine csInf_le_csInf hbdd1 (jMinRelaxed_set_nonempty μt hs2_hi) ?_
  rintro x ⟨lam, hlam0, hlam1, hlent, rfl⟩
  exact ⟨lam, hlam0, hlam1, hs12.trans hlent, rfl⟩

/-- For any unit probe `(φ_A, φ_B)` and `log d_min(μ̃) < s ≤ log (M + 1)`, the relaxed minimal
privacy energy `J̃_min(μ̃, s)` is strictly positive. -/
theorem jMinRelaxed_inducedObsAB_pos_of_log_dMin_lt {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {φA φB : Fin (M + 1) → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {s : ℝ}
    (hs_lo : Real.log (dMin (muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)))
      < s)
    (hs_hi : s ≤ Real.log (M + 1)) :
    let μt : Fin (M + 1) → ℝ := muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)
    0 < jMinRelaxed μt s := by
  have hKA := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  let μt := muTildeVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1)
  have hμt_anti : Antitone μt := fun _ _ hij ↦ by
    simp only [μt, muTildeVec_def]
    exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hKA.1 hij)
      (sortedEigvals_nonneg_of_posSemidef hKB _)
  have hnonneg : 0 ≤ μt (Fin.last M) := by
    simp only [μt, muTildeVec_def]
    exact mul_nonneg (sortedEigvals_nonneg_of_posSemidef hKA _)
      (sortedEigvals_nonneg_of_posSemidef hKB _)
  rw [← jMinRelaxed_of_le_log_dMin hμt_anti le_rfl] at hnonneg
  exact hnonneg.trans_lt (jMinRelaxed_inducedObsAB_strictMonoOn ℰA ℰB hφA hφB le_rfl hs_lo hs_hi)

/-- **Uniform high-entanglement finiteness of `certifiedPrivacyBudget` (`main.tex:216-218,
607-618`)**: if `s ≤ log (M + 1)` and `log d_min(μ̃_φ) < s` uniformly across all unit probes
`(φ_A, φ_B)`, then `certifiedPrivacyBudget ℰA ℰB s < ⊤`. -/
theorem certifiedPrivacyBudget_lt_top_of_log_dMin_lt {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs_hi : s ≤ Real.log (M + 1))
    (hdmin_lt : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s) :
    certifiedPrivacyBudget ℰA ℰB s < ⊤ := by
  have hpos : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      0 < jMinRelaxed (muTildeVec
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1))
        s :=
    fun φA φB hφA hφB ↦
      jMinRelaxed_inducedObsAB_pos_of_log_dMin_lt ℰA ℰB hφA hφB (hdmin_lt φA φB hφA hφB) hs_hi
  obtain ⟨_, _, _, _, _, hbud_eq⟩ := exists_max_certifiedPrivacyRatio_of_pos ℰA ℰB hs_hi hpos
  rw [hbud_eq]
  exact EReal.coe_lt_top _

/-- **Strict antitonicity of `certifiedPrivacyBudget` (`main.tex:209, 605`)**: whenever
`s₁ < s₂ ≤ log (M + 1)`, `0 < J̃_min(μ̃_φ, s₂)` for all unit probes `(φ_A, φ_B)`, and
`log d_max(μ_φ) < s₂ ∨ log d_min(μ̃_φ) < s₂` for all unit probes,
`certifiedPrivacyBudget ℰA ℰB s₂ < certifiedPrivacyBudget ℰA ℰB s₁`. -/
theorem certifiedPrivacyBudget_strictAntiOn {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s₁ s₂ : ℝ} (hs12 : s₁ < s₂) (hs2_hi : s₂ ≤ Real.log (M + 1))
    (hjmin_s2_pos : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      0 < jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s₂)
    (hthresh : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s₂ ∨
        Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s₂) :
    certifiedPrivacyBudget ℰA ℰB s₂ < certifiedPrivacyBudget ℰA ℰB s₁ := by
  obtain ⟨φA, φB, hφA, hφB, _, hbud_s2⟩ :=
    exists_max_certifiedPrivacyRatio_of_pos ℰA ℰB hs2_hi hjmin_s2_pos
  set K := inducedObsAB ℰA ℰB φA φB
  let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
  let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
  have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
  have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
  let μ : Fin (M + 1) → ℝ := muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)
  let μt : Fin (M + 1) → ℝ := muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)
  by_cases htop1 : optimalCertifiedPrivacyRatio ℰA ℰB s₁ = ⊤
  · rw [hbud_s2]
    simp [certifiedPrivacyBudget_def, htop1]
  · have hbud_s1 : certifiedPrivacyBudget ℰA ℰB s₁ =
        (Real.log (optimalCertifiedPrivacyRatio ℰA ℰB s₁).toReal : EReal) := by
      simp [certifiedPrivacyBudget_def, htop1]
    have hs2_cast : s₂ ≤ Real.log ((M + 1 : ℕ) : ℝ) := by simpa [Nat.cast_succ] using hs2_hi
    have hjmin_s2_pos' : 0 < jMinRelaxed μt s₂ := hjmin_s2_pos φA φB hφA hφB
    have hjmax_s2_pos : 0 < jMax K s₂ :=
      lt_of_lt_of_le hjmin_s2_pos'
        ((jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB hs2_hi).trans
          (jMin_inducedObsAB_le_jMax (Nat.succ_pos M) ℰA ℰB hφA hφB hs2_cast))
    have hsub12 : entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂ ⊆
        entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₁ :=
      entangledPureSet_anti (Fin (M + 1)) (Fin (M + 1)) hs12.le
    have hne2 : (entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂).Nonempty :=
      nonempty_entangledPureSet_fin (Nat.succ_pos M) hs2_cast
    have hjmax_le12 : jMax K s₂ ≤ jMax K s₁ :=
      csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s₁)
        (hne2.image _) (Set.image_mono hsub12)
    have hjmax_s1_pos : 0 < jMax K s₁ := lt_of_lt_of_le hjmax_s2_pos hjmax_le12
    have hμt_nonneg : ∀ j, 0 ≤ μt j := fun j ↦ by
      simp only [μt, muTildeVec_def]
      exact mul_nonneg (sortedEigvals_nonneg_of_posSemidef hKA j)
        (sortedEigvals_nonneg_of_posSemidef hKB _)
    have hjmin_s1_nonneg : 0 ≤ jMinRelaxed μt s₁ :=
      jMinRelaxed_nonneg hμt_nonneg (hs12.le.trans hs2_hi)
    have hjmin_s1_pos : 0 < jMinRelaxed μt s₁ := by
      rcases eq_or_lt_of_le hjmin_s1_nonneg with hj0 | hpos
      · exfalso
        have hpr_top : certifiedPrivacyRatio ℰA ℰB s₁ φA φB = ⊤ := by
          rw [certifiedPrivacyRatio_def]
          change ENNReal.ofReal (jMax K s₁) / ENNReal.ofReal (jMinRelaxed μt s₁) = ⊤
          rw [← hj0, ENNReal.ofReal_zero]
          exact ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hjmax_s1_pos)
        have hopt_top : optimalCertifiedPrivacyRatio ℰA ℰB s₁ = ⊤ :=
          top_unique (hpr_top ▸ le_iSup₂ (f := fun (u : {v : Fin (M + 1) → ℂ // IsUnitVec v})
            (w : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ certifiedPrivacyRatio ℰA ℰB s₁ u.1 w.1)
            ⟨φA, hφA⟩ ⟨φB, hφB⟩)
        exact htop1 hopt_top
      · exact hpos
    have hjmin_le12 : jMinRelaxed μt s₁ ≤ jMinRelaxed μt s₂ :=
      jMinRelaxed_mono μt hs12.le hs2_hi
    have hdiv_lt : jMax K s₂ / jMinRelaxed μt s₂ < jMax K s₁ / jMinRelaxed μt s₁ := by
      rcases hthresh φA φB hφA hφB with hs2_max | hs2_min
      · have hjmax_strict : jMax K s₂ < jMax K s₁ := by
          by_cases hs1_le : s₁ ≤ Real.log (dMax μ)
          · rw [(theorem_max_product ℰA ℰB hφA hφB).1 s₁ hs1_le,
              ← (theorem_max_product ℰA ℰB hφA hφB).1 (Real.log (dMax μ)) le_rfl]
            exact jMax_strictAntiOn ℰA ℰB hφA hφB le_rfl hs2_max hs2_hi
          · exact jMax_strictAntiOn ℰA ℰB hφA hφB (le_of_not_ge hs1_le) hs12 hs2_hi
        exact (div_lt_div_of_pos_right hjmax_strict hjmin_s2_pos').trans_le
          (div_le_div_of_nonneg_left hjmax_s1_pos.le hjmin_s1_pos hjmin_le12)
      · have hμt_anti : Antitone μt := fun _ _ hij ↦ by
          simp only [μt, muTildeVec_def]
          exact mul_le_mul_of_nonneg_right (sortedEigvals_antitone hKA.1 hij)
            (sortedEigvals_nonneg_of_posSemidef hKB _)
        have hjmin_strict : jMinRelaxed μt s₁ < jMinRelaxed μt s₂ := by
          by_cases hs1_le : s₁ ≤ Real.log (dMin μt)
          · rw [jMinRelaxed_of_le_log_dMin hμt_anti hs1_le,
              ← jMinRelaxed_of_le_log_dMin hμt_anti le_rfl]
            exact jMinRelaxed_strictMonoOn hμt_anti le_rfl hs2_min hs2_hi
          · exact jMinRelaxed_strictMonoOn hμt_anti (le_of_not_ge hs1_le) hs12 hs2_hi
        exact (div_le_div_of_nonneg_right hjmax_le12 hjmin_s2_pos'.le).trans_lt
          (div_lt_div_of_pos_left hjmax_s1_pos hjmin_s1_pos hjmin_strict)
    rw [hbud_s2, hbud_s1, EReal.coe_lt_coe_iff]
    refine Real.log_lt_log (div_pos hjmax_s2_pos hjmin_s2_pos') ?_
    have hpr_le : certifiedPrivacyRatio ℰA ℰB s₁ φA φB ≤ optimalCertifiedPrivacyRatio ℰA ℰB s₁ :=
      le_iSup₂ (f := fun (u : {v : Fin (M + 1) → ℂ // IsUnitVec v})
        (w : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ certifiedPrivacyRatio ℰA ℰB s₁ u.1 w.1)
        ⟨φA, hφA⟩ ⟨φB, hφB⟩
    have hpr_eq :
        certifiedPrivacyRatio ℰA ℰB s₁ φA φB = ENNReal.ofReal (jMax K s₁ / jMinRelaxed μt s₁) := by
      rw [certifiedPrivacyRatio_def]
      change ENNReal.ofReal (jMax K s₁) / ENNReal.ofReal (jMinRelaxed μt s₁) =
        ENNReal.ofReal (jMax K s₁ / jMinRelaxed μt s₁)
      rw [← ENNReal.ofReal_div_of_pos hjmin_s1_pos]
    rw [hpr_eq] at hpr_le
    have htoReal_le :
        jMax K s₁ / jMinRelaxed μt s₁ ≤ (optimalCertifiedPrivacyRatio ℰA ℰB s₁).toReal := by
      have h1 := ENNReal.toReal_mono htop1 hpr_le
      rwa [ENNReal.toReal_ofReal (div_nonneg hjmax_s1_pos.le hjmin_s1_pos.le)] at h1
    exact lt_of_lt_of_le hdiv_lt htoReal_le

/-- **Theorem 1 (`\label{thm-main}`, Sections 1.1 & 3.3, Geometry and Phase Transition of QLDP)**:
1. **(i) Low-entanglement invariance**: whenever `s ≤ min(log d_max(K_φ), log d_min^orth(K_φ))`
   for all unit probes `(φ_A, φ_B)`, `ε*(s) = ε*(0)`.
2. **(ii-a) Monotonicity & minimum attainment at maximal entanglement**: for `s₁ ≤ s₂ ≤ log(M + 1)`,
   `ε*(s₂) ≤ ε*(s₁)`, attaining its minimum over `(-∞, log(M + 1)]` at `s = log(M + 1)`.
3. **(ii-b) Probe-wise strict decrease above threshold**: for any probe `(φ_A, φ_B)` with
   `log d_max(K_φ) < s ≤ log(M + 1)`, `J_max(K_φ, s) < J_max(K_φ, 0)`.
4. **(ii-c) Entanglement-induced privatization**: if `ℰ_A` is non-private (`α_M = 0 < α_0` at some
   probe with `β_M > 0`), then `ε*(0) = ⊤` (`+∞`); whereas for any `s ≤ log(M + 1)` with
   `log d_min(μ̃(φ_A, φ_B)) < s` for all unit probes `(φ_A, φ_B)`, `ε*(s) < ⊤`.
5. **(ii-d) Global strict decrease above `max_φ log d_max(K_φ)`**: whenever `s₁ < s₂ ≤ log(M + 1)`,
   `J_min(K_φ, 0) > 0` for all unit probes, and `log d_max(K_φ) < s₂` for all unit probes,
   `ε*(s₂) < ε*(s₁)`.
6. **(ii) Certified upper bound `overline{ε}(s)` (`main.tex:208-218, 579-618`)**:
   `overline{ε}(0) = ε*(0)`, `ε*(s) ≤ overline{ε}(s)` and antitonicity on `s ≤ log(M + 1)`,
   finiteness transfer `overline{ε}(s) < ⊤ → ε*(s) < ⊤`, uniform high-entanglement finiteness
   under `log d_min(μ̃_φ) < s`, strict decrease `overline{ε}(s₂) < overline{ε}(s₁)`, and the
   strict sandwich `ε*(s) ≤ overline{ε}(s) < ε*(0)`. -/
theorem theorem_main_phase_transition {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1))) :
    (∀ s : ℝ,
      (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        let α := sortedEigvals KA hKA.1
        let β := sortedEigvals KB hKB.1
        s ≤ Real.log (dMax (muVec α β)) ∧ s ≤ Real.log (dMinOrth α β)) →
      optimalPrivacyBudget ℰA ℰB s = optimalPrivacyBudget ℰA ℰB 0) ∧
    ((∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ≤ Real.log (M + 1) →
        optimalPrivacyBudget ℰA ℰB s₂ ≤ optimalPrivacyBudget ℰA ℰB s₁) ∧
      (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
        optimalPrivacyBudget ℰA ℰB (Real.log (M + 1)) ≤ optimalPrivacyBudget ℰA ℰB s)) ∧
    (∀ {φA φB : Fin (M + 1) → ℂ}, IsUnitVec φA → IsUnitVec φB → ∀ {s : ℝ},
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      let α := sortedEigvals KA hKA.1
      let β := sortedEigvals KB hKB.1
      Real.log (dMax (muVec α β)) < s → s ≤ Real.log (M + 1) →
      jMax (inducedObsAB ℰA ℰB φA φB) s < jMax (inducedObsAB ℰA ℰB φA φB) 0) ∧
    (∀ {φA₀ φB₀ : Fin (M + 1) → ℂ}, IsUnitVec φA₀ → IsUnitVec φB₀ →
      let KA₀ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA₀)
      let KB₀ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB₀)
      have hKA₀ : KA₀.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA₀)
      have hKB₀ : KB₀.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB₀)
      sortedEigvals KA₀ hKA₀.1 (Fin.last M) = 0 →
      0 < sortedEigvals KA₀ hKA₀.1 0 →
      0 < sortedEigvals KB₀ hKB₀.1 (Fin.last M) →
      optimalPrivacyBudget ℰA ℰB 0 = ⊤) ∧
    (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
      (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s) →
      optimalPrivacyBudget ℰA ℰB s < ⊤) ∧
    (∀ {s₁ s₂ : ℝ}, s₁ < s₂ → s₂ ≤ Real.log (M + 1) →
      (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
        0 < jMin (inducedObsAB ℰA ℰB φA φB) 0) →
      (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s₂) →
      optimalPrivacyBudget ℰA ℰB s₂ < optimalPrivacyBudget ℰA ℰB s₁) ∧
    ((certifiedPrivacyBudget ℰA ℰB 0 = optimalPrivacyBudget ℰA ℰB 0) ∧
      (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
        optimalPrivacyBudget ℰA ℰB s ≤ certifiedPrivacyBudget ℰA ℰB s) ∧
      (∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ≤ Real.log (M + 1) →
        certifiedPrivacyBudget ℰA ℰB s₂ ≤ certifiedPrivacyBudget ℰA ℰB s₁) ∧
      (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
        certifiedPrivacyBudget ℰA ℰB s < ⊤ → optimalPrivacyBudget ℰA ℰB s < ⊤) ∧
      (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
        (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
          let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
          let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
          have hKA : KA.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
          have hKB : KB.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
          Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s) →
        certifiedPrivacyBudget ℰA ℰB s < ⊤) ∧
      (∀ {s₁ s₂ : ℝ}, s₁ < s₂ → s₂ ≤ Real.log (M + 1) →
        (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
          let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
          let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
          have hKA : KA.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
          have hKB : KB.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
          0 < jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s₂) →
        (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
          let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
          let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
          have hKA : KA.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
          have hKB : KB.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
          Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s₂ ∨
            Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s₂) →
        certifiedPrivacyBudget ℰA ℰB s₂ < certifiedPrivacyBudget ℰA ℰB s₁) ∧
      (∀ {s : ℝ}, s ≤ Real.log (M + 1) →
        (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
          let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
          let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
          have hKA : KA.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
          have hKB : KB.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
          0 < jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s) →
        (∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
          let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
          let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
          have hKA : KA.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
          have hKB : KB.PosSemidef :=
            CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
          Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s ∨
            Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < s) →
        optimalPrivacyBudget ℰA ℰB s ≤ certifiedPrivacyBudget ℰA ℰB s ∧
          certifiedPrivacyBudget ℰA ℰB s < optimalPrivacyBudget ℰA ℰB 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hlow
    suffices hratio : optimalPrivacyRatio ℰA ℰB s = optimalPrivacyRatio ℰA ℰB 0 by
      simp only [optimalPrivacyBudget_def, hratio]
    simp only [optimalPrivacyRatio_def]
    refine iSup_congr fun φA ↦ iSup_congr fun φB ↦ ?_
    obtain ⟨hs_max, hs_min⟩ := hlow φA.1 φB.1 φA.2 φB.2
    let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA.1)
    let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB.1)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA.1)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB.1)
    let α := sortedEigvals KA hKA.1
    let β := sortedEigvals KB hKB.1
    have hd_orth_le : dMinOrth α β ≤ dMin (muTildeVec α β) := by
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : α (Fin.last M) * β (Fin.last M) ≤ α j * β (Fin.last M) :=
        mul_le_mul_of_nonneg_right (sortedEigvals_antitone hKA.1 (Fin.le_last j))
          (sortedEigvals_nonneg_of_posSemidef hKB _)
      have h2 : α j * β (Fin.last M) ≤ α j * β j :=
        mul_le_mul_of_nonneg_left (sortedEigvals_antitone hKB.1 (Fin.le_last j))
          (sortedEigvals_nonneg_of_posSemidef hKA _)
      simp only [muTildeVec_def]
      linarith [hj.2]
    have h0_max : (0 : ℝ) ≤ Real.log (dMax (muVec α β)) :=
      Real.log_nonneg (by exact_mod_cast one_le_dMax (muVec α β))
    have h0_orth : (0 : ℝ) ≤ Real.log (dMinOrth α β) :=
      Real.log_nonneg (by exact_mod_cast one_le_dMinOrth α β)
    have hlog_orth_le : Real.log (dMinOrth α β) ≤ Real.log (dMin (muTildeVec α β)) :=
      Real.log_le_log (Nat.cast_pos.mpr (one_le_dMinOrth α β)) (by exact_mod_cast hd_orth_le)
    have hmax_s := (theorem_max_product ℰA ℰB φA.2 φB.2).1 s hs_max
    have hmax_0 := (theorem_max_product ℰA ℰB φA.2 φB.2).1 0 h0_max
    have hmin_ge_s := ((theorem_min_product ℰA ℰB φA.2 φB.2).1 s (hs_min.trans hlog_orth_le)).2
    have hmin_ge_0 := ((theorem_min_product ℰA ℰB φA.2 φB.2).1 0 (h0_orth.trans hlog_orth_le)).2
    have hmin_le : ∀ r : ℝ, r ≤ Real.log (dMinOrth α β) →
        jMin (inducedObsAB ℰA ℰB φA.1 φB.1) r ≤ muTildeVec α β (Fin.last M) := by
      intro r hr
      obtain ⟨UA, hUA⟩ := exists_unitary_diagonalize_rev hKA.1
      obtain ⟨UB, hUB⟩ := exists_unitary_diagonalize_rev hKB.1
      let d := dMinOrth α β
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (one_le_dMinOrth α β)
      have hd_le : d ≤ M + 1 := (Finset.card_filter_le _ _).trans (by simp)
      let lamStar : Fin (M + 1) → ℝ := fun j ↦ if (j : ℕ) < d then (1 : ℝ) / (d : ℝ) else 0
      have hlamStar0 : ∀ j, 0 ≤ lamStar j := fun j ↦ by
        dsimp only [lamStar]; split_ifs <;> positivity
      have hlamStar_anti : Antitone lamStar := fun i j hij ↦ by
        dsimp only [lamStar]
        split_ifs with hi hj hj <;> first | exact le_rfl | positivity | omega
      have hcard_lt : (Finset.univ.filter fun j : Fin (M + 1) ↦ (j : ℕ) < d).card = d := by
        have hbij : (Finset.univ.filter fun j : Fin (M + 1) ↦ (j : ℕ) < d).card =
            (Finset.range d).card :=
          Finset.card_nbij Fin.val
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hd_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hlamStar1 : ∑ j : Fin (M + 1), lamStar j = 1 := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, hcard_lt, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hd_pos.ne'
      have hlamStar_ent : shannonEntropyVec lamStar = Real.log (d : ℝ) := by
        simp only [shannonEntropyVec_def, lamStar]
        have hterm (j : Fin (M + 1)) :
            Real.negMulLog (if (j : ℕ) < d then (1 : ℝ) / (d : ℝ) else 0) =
              if (j : ℕ) < d then Real.log (d : ℝ) / (d : ℝ) else 0 := by
          by_cases hj : (j : ℕ) < d
          · simp only [hj, ite_true, Real.negMulLog_def, one_div, Real.log_inv]; ring
          · simp [hj]
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, hcard_lt, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hd_pos.ne'
      have hrev_eq : ∀ j : Fin (M + 1), (j : ℕ) < d →
          α (Fin.rev j) * β (Fin.rev j) = α (Fin.last M) * β (Fin.last M) := by
        intro j hj
        let S_min := Finset.univ.filter
          (fun k : Fin (M + 1) ↦ α k * β k = α (Fin.last M) * β (Fin.last M))
        have hprod_anti : Antitone (fun k : Fin (M + 1) ↦ α k * β k) := fun a b hab ↦
          mul_le_mul (sortedEigvals_antitone hKA.1 hab) (sortedEigvals_antitone hKB.1 hab)
            (sortedEigvals_nonneg_of_posSemidef hKB _) (sortedEigvals_nonneg_of_posSemidef hKA _)
        by_contra hne
        have hgt : α (Fin.last M) * β (Fin.last M) < α (Fin.rev j) * β (Fin.rev j) :=
          lt_of_le_of_ne (hprod_anti (Fin.le_last _)) (Ne.symm hne)
        have hsub : S_min ⊆
            Finset.univ.filter (fun k : Fin (M + 1) ↦ (Fin.rev j : ℕ) < (k : ℕ)) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hle_k
          push Not at hle_k
          have := hprod_anti (Fin.le_def.mpr hle_k)
          linarith [hk.2]
        have hcard_gt :
            (Finset.univ.filter (fun k : Fin (M + 1) ↦ (Fin.rev j : ℕ) < (k : ℕ))).card ≤
              M - (Fin.rev j : ℕ) := by
          have hbij :
              (Finset.univ.filter (fun k : Fin (M + 1) ↦ (Fin.rev j : ℕ) < (k : ℕ))).card =
                (Finset.Ioo (Fin.rev j : ℕ) (M + 1)).card :=
            Finset.card_nbij Fin.val
              (fun k hk ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, (Finset.mem_Ioo.mp hr).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hr).1⟩, rfl⟩)
          rw [hbij, Nat.card_Ioo]
          omega
        have hd_le_sub : d ≤ M - (Fin.rev j : ℕ) := (Finset.card_le_card hsub).trans hcard_gt
        have hval_rev : (Fin.rev j : ℕ) = M + 1 - ((j : ℕ) + 1) := Fin.val_rev j
        omega
      let ψStar := schmidtVec lamStar UA UB
      have hψStar_unit : IsUnitVec ψStar := isUnitVec_schmidtVec hlamStar0 hlamStar1 UA UB
      have hψStar_mem : ψStar ∈ entangledPureSet (Fin (M + 1)) (Fin (M + 1)) r := by
        refine ⟨hψStar_unit, ?_⟩
        rw [entanglementEntropy_schmidtVec hlamStar0 UA UB, hlamStar_ent]
        exact hr
      have hψStar_val : privacyEnergy (inducedObsAB ℰA ℰB φA.1 φB.1) ψStar =
          muTildeVec α β (Fin.last M) := by
        rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA.1 φB.1 UA UB,
          hUA, hUB, Matrix.diagonal_transpose]
        have hdiag := schmidtEnergyObj_diagonal_eye
          (fun j ↦ α (Fin.rev j)) (fun j ↦ β (Fin.rev j)) lamStar hlamStar0
        simp only [schmidtEnergyObj_def, rotatedObs_def, sqrtDiag_def, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.mul_one] at hdiag
        rw [hdiag]
        have hterm (j : Fin (M + 1)) :
            α (Fin.rev j) * β (Fin.rev j) * lamStar j =
              if (j : ℕ) < d then (α (Fin.last M) * β (Fin.last M)) / (d : ℝ) else 0 := by
          dsimp only [lamStar]
          split_ifs with hj
          · rw [hrev_eq j hj]; ring
          · ring
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, hcard_lt, nsmul_eq_mul, muTildeVec_def]
        exact mul_div_cancel₀ _ hd_pos.ne'
      rw [← hψStar_val, jMin_def]
      exact csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φA.1 φB.1 r) ⟨ψStar, hψStar_mem, rfl⟩
    have hmin_s : jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s = muTildeVec α β (Fin.last M) :=
      le_antisymm (hmin_le s hs_min) hmin_ge_s
    have hmin_0 : jMin (inducedObsAB ℰA ℰB φA.1 φB.1) 0 = muTildeVec α β (Fin.last M) :=
      le_antisymm (hmin_le 0 h0_orth) hmin_ge_0
    simp only [privacyRatio_def, hmax_s, hmax_0, hmin_s, hmin_0]
  · have hmono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ≤ Real.log (M + 1) →
        optimalPrivacyBudget ℰA ℰB s₂ ≤ optimalPrivacyBudget ℰA ℰB s₁ := by
      intro s₁ s₂ hs12 hs2_hi
      have hsub : entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂ ⊆
          entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₁ :=
        entangledPureSet_anti (Fin (M + 1)) (Fin (M + 1)) hs12
      have hne2 : (entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂).Nonempty :=
        nonempty_entangledPureSet_fin (Nat.succ_pos M) (by simpa [Nat.cast_succ] using hs2_hi)
      have hratio_le : optimalPrivacyRatio ℰA ℰB s₂ ≤ optimalPrivacyRatio ℰA ℰB s₁ := by
        simp only [optimalPrivacyRatio_def]
        refine iSup_mono fun φA ↦ iSup_mono fun φB ↦ ?_
        have hjmax_le : jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s₂ ≤
            jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s₁ := by
          rw [jMax_def, jMax_def]
          exact csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB φA.2 φB.2 s₁)
            (hne2.image _) (Set.image_mono hsub)
        have hjmin_ge : jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s₁ ≤
            jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s₂ := by
          rw [jMin_def, jMin_def]
          exact csInf_le_csInf (jMin_inducedObsAB_bddBelow ℰA ℰB φA.1 φB.1 s₁)
            (hne2.image _) (Set.image_mono hsub)
        simp only [privacyRatio_def]
        exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hjmax_le)
          (ENNReal.ofReal_le_ofReal hjmin_ge)
      simp only [optimalPrivacyBudget_def]
      by_cases htop1 : optimalPrivacyRatio ℰA ℰB s₁ = ⊤
      · simp [htop1]
      · have htop2 : optimalPrivacyRatio ℰA ℰB s₂ ≠ ⊤ :=
          ne_top_of_le_ne_top htop1 hratio_le
        simp only [htop1, htop2, ↓reduceIte, EReal.coe_le_coe_iff]
        have h1_le2 : (1 : ENNReal) ≤ optimalPrivacyRatio ℰA ℰB s₂ :=
          one_le_optimalPrivacyRatio (Nat.succ_pos M) ℰA ℰB
            (by simpa [Nat.cast_succ] using hs2_hi)
        have hpos2 : 0 < (optimalPrivacyRatio ℰA ℰB s₂).toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le h1_le2).ne' htop2
        exact Real.log_le_log hpos2 (ENNReal.toReal_mono htop1 hratio_le)
    exact ⟨hmono, fun hs ↦ hmono hs le_rfl⟩
  · intro φA φB hφA hφB s KA KB hKA hKB α β hs_lo hs_hi
    have h0_max : (0 : ℝ) ≤ Real.log (dMax (muVec α β)) :=
      Real.log_nonneg (by exact_mod_cast one_le_dMax (muVec α β))
    have hmax_0 := (theorem_max_product ℰA ℰB hφA hφB).1 0 h0_max
    rw [hmax_0]
    rcases lt_or_eq_of_le hs_hi with hlt | rfl
    · obtain ⟨γ, ⟨_, _, hj_eq, hj_lt⟩, _⟩ := (theorem_max_product ℰA ℰB hφA hφB).2.1 s hs_lo hlt
      exact hj_eq ▸ hj_lt
    · rw [(theorem_max_product ℰA ℰB hφA hφB).2.2]
      have hd_lt : dMax (muVec α β) < M + 1 := by
        by_contra hge
        push Not at hge
        have hlog_le : Real.log (M + 1 : ℝ) ≤ Real.log (dMax (muVec α β) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hge)
        linarith
      have hμ_anti : Antitone (muVec α β) := fun i j hij ↦ by
        simp only [muVec_def]
        exact mul_le_mul (sortedEigvals_antitone hKA.1 hij) (sortedEigvals_antitone hKB.1 hij)
          (sortedEigvals_nonneg_of_posSemidef hKB _) (sortedEigvals_nonneg_of_posSemidef hKA _)
      have hμ_last_lt : muVec α β (Fin.last M) < muVec α β 0 := by
        by_contra hge0
        push Not at hge0
        have hd_eq : dMax (muVec α β) = M + 1 := by
          rw [dMax_def, Finset.filter_true_of_mem (fun j _ ↦
            le_antisymm (hμ_anti (Fin.zero_le j)) (hge0.trans (hμ_anti (Fin.le_last j)))),
            Finset.card_univ, Fintype.card_fin]
        omega
      have hsum_lt : ∑ j : Fin (M + 1), muVec α β j < ∑ _ : Fin (M + 1), muVec α β 0 :=
        Finset.sum_lt_sum (fun j _ ↦ hμ_anti (Fin.zero_le j))
          ⟨Fin.last M, Finset.mem_univ _, hμ_last_lt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      push_cast at hsum_lt
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < M + 1)).mpr (by linarith)
  · intro φA₀ φB₀ hφA₀ hφB₀ KA₀ KB₀ hKA₀ hKB₀ hα_last hα_0 hβ_last
    have h0_max : (0 : ℝ) ≤ Real.log (dMax (muVec (sortedEigvals KA₀ hKA₀.1)
        (sortedEigvals KB₀ hKB₀.1))) :=
      Real.log_nonneg (by exact_mod_cast one_le_dMax _)
    have hmax_0 := (theorem_max_product ℰA ℰB hφA₀ hφB₀).1 0 h0_max
    have hmin_0 : jMin (inducedObsAB ℰA ℰB φA₀ φB₀) 0 = 0 := by
      have hj := jMin_inducedObsAB_zero_eq ℰA ℰB hφA₀ hφB₀
      dsimp only at hj
      rw [hj, muTildeVec_def]
      exact mul_eq_zero_of_left hα_last _
    have hmax_pos : 0 < jMax (inducedObsAB ℰA ℰB φA₀ φB₀) 0 := by
      rw [hmax_0, muVec_def]
      exact mul_pos hα_0 (lt_of_lt_of_le hβ_last
        (sortedEigvals_antitone hKB₀.1 (Fin.zero_le _)))
    have hne0 : ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA₀ φB₀) 0) ≠ 0 := by
      simp [hmax_pos]
    have hratio_probe : privacyRatio ℰA ℰB 0 φA₀ φB₀ = ⊤ := by
      simp only [privacyRatio_def, hmin_0, ENNReal.ofReal_zero, ENNReal.div_zero hne0]
    have hopt_top : optimalPrivacyRatio ℰA ℰB 0 = ⊤ := by
      refine top_unique ?_
      rw [← hratio_probe, optimalPrivacyRatio_def]
      exact le_iSup₂ (f := fun (a : {v : Fin (M + 1) → ℂ // IsUnitVec v})
        (b : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB 0 a.1 b.1)
        ⟨φA₀, hφA₀⟩ ⟨φB₀, hφB₀⟩
    simp [optimalPrivacyBudget_def, hopt_top]
  · intro s hs_hi hdmin_lt
    exact certifiedPrivacyBudget_lt_top_imp ℰA ℰB hs_hi
      (certifiedPrivacyBudget_lt_top_of_log_dMin_lt ℰA ℰB hs_hi hdmin_lt)
  · intro s₁ s₂ hs12 hs2_hi hmin0_pos hdmax_lt
    have hs2_cast : s₂ ≤ Real.log ((M + 1 : ℕ) : ℝ) := by simpa [Nat.cast_succ] using hs2_hi
    have hs2_pos : 0 < s₂ := by
      let e₀ : Fin (M + 1) → ℂ := Pi.single 0 1
      have he₀ : IsUnitVec e₀ := isUnitVec_single 0
      have hhd := hdmax_lt e₀ e₀ he₀ he₀
      exact lt_of_le_of_lt (Real.log_nonneg (by exact_mod_cast one_le_dMax _)) hhd
    have hmin_s2_pos : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
        0 < jMin (inducedObsAB ℰA ℰB φA φB) s₂ := by
      intro φA φB hφA hφB
      have hsub0 : entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂ ⊆
          entangledPureSet (Fin (M + 1)) (Fin (M + 1)) 0 :=
        entangledPureSet_anti (Fin (M + 1)) (Fin (M + 1)) hs2_pos.le
      have hne2 : (entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂).Nonempty :=
        nonempty_entangledPureSet_fin (Nat.succ_pos M) hs2_cast
      have hmin_ge : jMin (inducedObsAB ℰA ℰB φA φB) 0 ≤
          jMin (inducedObsAB ℰA ℰB φA φB) s₂ :=
        csInf_le_csInf (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB 0)
          (hne2.image _) (Set.image_mono hsub0)
      exact lt_of_lt_of_le (hmin0_pos φA φB hφA hφB) hmin_ge
    obtain ⟨φA, φB, hφA, hφB, _, hopt_bud_s2⟩ :=
      exists_max_privacyRatio_of_pos (Nat.succ_pos M) ℰA ℰB hs2_cast hmin_s2_pos
    set K := inducedObsAB ℰA ℰB φA φB
    by_cases htop1 : optimalPrivacyRatio ℰA ℰB s₁ = ⊤
    · rw [hopt_bud_s2]
      simp [optimalPrivacyBudget_def, htop1]
    · have hbud_s1 : optimalPrivacyBudget ℰA ℰB s₁ =
          (Real.log (optimalPrivacyRatio ℰA ℰB s₁).toReal : EReal) := by
        simp [optimalPrivacyBudget_def, htop1]
      have hjmin_s2_pos : 0 < jMin K s₂ := hmin_s2_pos φA φB hφA hφB
      have hjmax_s2_pos : 0 < jMax K s₂ :=
        lt_of_lt_of_le hjmin_s2_pos
          (jMin_inducedObsAB_le_jMax (Nat.succ_pos M) ℰA ℰB hφA hφB hs2_cast)
      have hsub12 : entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂ ⊆
          entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₁ :=
        entangledPureSet_anti (Fin (M + 1)) (Fin (M + 1)) hs12.le
      have hne2 : (entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂).Nonempty :=
        nonempty_entangledPureSet_fin (Nat.succ_pos M) hs2_cast
      have hjmax_le12 : jMax K s₂ ≤ jMax K s₁ :=
        csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s₁)
          (hne2.image _) (Set.image_mono hsub12)
      have hjmax_s1_pos : 0 < jMax K s₁ := lt_of_lt_of_le hjmax_s2_pos hjmax_le12
      have hjmin_le12 : jMin K s₁ ≤ jMin K s₂ :=
        csInf_le_csInf (jMin_inducedObsAB_bddBelow ℰA ℰB φA φB s₁)
          (hne2.image _) (Set.image_mono hsub12)
      have hjmin_s1_pos : 0 < jMin K s₁ := by
        rcases eq_or_lt_of_le (jMin_inducedObsAB_nonneg ℰA ℰB φA φB s₁) with hj0 | hpos
        · exfalso
          have hpr_top : privacyRatio ℰA ℰB s₁ φA φB = ⊤ := by
            rw [privacyRatio_def, ← hj0, ENNReal.ofReal_zero]
            exact ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hjmax_s1_pos)
          have hopt_top : optimalPrivacyRatio ℰA ℰB s₁ = ⊤ :=
            top_unique (hpr_top ▸ le_iSup₂ (f := fun (u : {v : Fin (M + 1) → ℂ // IsUnitVec v})
              (w : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s₁ u.1 w.1)
              ⟨φA, hφA⟩ ⟨φB, hφB⟩)
          exact htop1 hopt_top
        · exact hpos
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      let μ : Fin (M + 1) → ℝ := muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)
      have hs2_gt : Real.log (dMax μ) < s₂ := hdmax_lt φA φB hφA hφB
      have hjmax_strict : jMax K s₂ < jMax K s₁ := by
        by_cases hs1_le : s₁ ≤ Real.log (dMax μ)
        · rw [(theorem_max_product ℰA ℰB hφA hφB).1 s₁ hs1_le,
            ← (theorem_max_product ℰA ℰB hφA hφB).1 (Real.log (dMax μ)) le_rfl]
          exact jMax_strictAntiOn ℰA ℰB hφA hφB le_rfl hs2_gt hs2_hi
        · exact jMax_strictAntiOn ℰA ℰB hφA hφB (le_of_not_ge hs1_le) hs12 hs2_hi
      rw [hopt_bud_s2, hbud_s1, EReal.coe_lt_coe_iff]
      refine Real.log_lt_log (div_pos hjmax_s2_pos hjmin_s2_pos) ?_
      have hdiv_lt : jMax K s₂ / jMin K s₂ < jMax K s₁ / jMin K s₁ :=
        (div_lt_div_of_pos_right hjmax_strict hjmin_s2_pos).trans_le
          (div_le_div_of_nonneg_left hjmax_s1_pos.le hjmin_s1_pos hjmin_le12)
      have hpr_le : privacyRatio ℰA ℰB s₁ φA φB ≤ optimalPrivacyRatio ℰA ℰB s₁ :=
        le_iSup₂ (f := fun (u : {v : Fin (M + 1) → ℂ // IsUnitVec v})
          (w : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s₁ u.1 w.1)
          ⟨φA, hφA⟩ ⟨φB, hφB⟩
      have hpr_eq : privacyRatio ℰA ℰB s₁ φA φB = ENNReal.ofReal (jMax K s₁ / jMin K s₁) := by
        rw [privacyRatio_def, ← ENNReal.ofReal_div_of_pos hjmin_s1_pos]
      rw [hpr_eq] at hpr_le
      have htoReal_le : jMax K s₁ / jMin K s₁ ≤ (optimalPrivacyRatio ℰA ℰB s₁).toReal := by
        have h1 := ENNReal.toReal_mono htop1 hpr_le
        rwa [ENNReal.toReal_ofReal (div_nonneg hjmax_s1_pos.le hjmin_s1_pos.le)] at h1
      exact lt_of_lt_of_le hdiv_lt htoReal_le
  · refine ⟨certifiedPrivacyBudget_zero_eq ℰA ℰB,
      fun hs ↦ optimalPrivacyBudget_le_certifiedPrivacyBudget ℰA ℰB hs,
      fun hs12 hs2 ↦ certifiedPrivacyBudget_antiOn ℰA ℰB hs12 hs2,
      fun hs hlt ↦ certifiedPrivacyBudget_lt_top_imp ℰA ℰB hs hlt,
      fun hs hdmin ↦ certifiedPrivacyBudget_lt_top_of_log_dMin_lt ℰA ℰB hs hdmin,
      fun hs12 hs2 hjmin hthresh ↦
        certifiedPrivacyBudget_strictAntiOn ℰA ℰB hs12 hs2 hjmin hthresh,
      fun {s} hs hjmin hthresh ↦ ?_⟩
    have hs_pos : 0 < s := by
      let e₀ : Fin (M + 1) → ℂ := Pi.single 0 1
      have he₀ : IsUnitVec e₀ := isUnitVec_single 0
      rcases hthresh e₀ e₀ he₀ he₀ with hmax | hmin
      · exact lt_of_le_of_lt (Real.log_nonneg (by exact_mod_cast one_le_dMax _)) hmax
      · exact lt_of_le_of_lt (Real.log_nonneg (by exact_mod_cast one_le_dMin _)) hmin
    refine ⟨optimalPrivacyBudget_le_certifiedPrivacyBudget ℰA ℰB hs, ?_⟩
    rw [← certifiedPrivacyBudget_zero_eq ℰA ℰB]
    exact certifiedPrivacyBudget_strictAntiOn ℰA ℰB hs_pos hs hjmin hthresh

/-- A uniform positive lower bound on the relaxed minimal privacy energy `J̃_min(μ̃, s)` across all
unit probe states guarantees finite optimal QLDP budget `ε*(s) < ⊤`. -/
theorem optimalPrivacyBudget_lt_top_of_jMinRelaxed_uniform_pos {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs_hi : s ≤ Real.log (M + 1))
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      c ≤ jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s) :
    optimalPrivacyBudget ℰA ℰB s < ⊤ := by
  obtain ⟨c, hc_pos, hc_bound⟩ := hc
  have hratio_le : optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal (1 / c) := by
    simp only [optimalPrivacyRatio_def]
    refine iSup₂_le fun φA φB ↦ ?_
    have hjmax : jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s ≤ 1 := by
      rw [jMax_def]
      have hne_s := nonempty_entangledPureSet_fin (Nat.succ_pos M)
        (by simpa [Nat.cast_succ] using hs_hi)
      refine csSup_le (hne_s.image _) ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      exact privacyEnergy_inducedObsAB_le_one ℰA ℰB φA.2 φB.2 hψ.1
    have hjmin : c ≤ jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s :=
      (hc_bound φA.1 φB.1 φA.2 φB.2).trans
        (jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA.1 φB.1 hs_hi)
    simp only [privacyRatio_def, one_div]
    calc ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s) /
          ENNReal.ofReal (jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s)
        ≤ ENNReal.ofReal 1 / ENNReal.ofReal c :=
          ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hjmax) (ENNReal.ofReal_le_ofReal hjmin)
      _ = ENNReal.ofReal c⁻¹ := by
          rw [ENNReal.ofReal_one, one_div, ENNReal.ofReal_inv_of_pos hc_pos]
  have hne_top : optimalPrivacyRatio ℰA ℰB s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio_le
  simp only [optimalPrivacyBudget_def, hne_top, ↓reduceIte, EReal.coe_lt_top]

/-! ### Werner-Holevo and Completely Depolarizing Channels on `Fin 3` -/

section WernerHolevoWitness

private lemma ofMatrix_symm_add_wh {n : Type*} (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A + B) = CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_mul_wh {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A * B) = CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_conjTranspose_wh {n : Type*} (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm A.conjTranspose = (CStarMatrix.ofMatrix.symm A)ᴴ :=
  rfl

theorem depolReplaceState3_isDensityMatrix :
    CStarMatrix.IsDensityMatrix (((3 : ℝ)⁻¹ : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ)) := by
  rw [CStarMatrix.isDensityMatrix_def, Matrix.isDensityMatrix_iff]
  have hmat : CStarMatrix.ofMatrix.symm
      (((3 : ℝ)⁻¹ : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ)) =
      (3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    change (((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j =
      ((3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j
    simp [Complex.real_smul]
  rw [hmat]
  refine ⟨Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 3⁻¹), ?_⟩
  simp [Matrix.trace_smul]

/-- Completely depolarizing replacement channel `ℰ_depol(X) = Tr(X) · (I_3 / 3)` on `Fin 3`. -/
@[expose] def depolReplaceChannel3 : QuantumInformation.QuantumChannel (Fin 3) (Fin 3) :=
  QuantumInformation.QuantumChannel.replace
    (((3 : ℝ)⁻¹ : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ))
    depolReplaceState3_isDensityMatrix

theorem depolReplaceChannel3_def :
    depolReplaceChannel3 =
      QuantumInformation.QuantumChannel.replace
        (((3 : ℝ)⁻¹ : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ))
        depolReplaceState3_isDensityMatrix := rfl

/-- Induced observable `ℰ_depol†(|φ⟩⟨φ|) = (1/3) I_3` for any unit probe `φ : Fin 3 → ℂ`. -/
theorem inducedObsA_depolReplaceChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    CStarMatrix.ofMatrix.symm (inducedObsA depolReplaceChannel3 φ) =
      ((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
  let ρ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix X
  have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsA depolReplaceChannel3 φ)).trace =
      CStarMatrix.trace (ρ * inducedObsA depolReplaceChannel3 φ) := by
    rw [CStarMatrix.trace_def]; rfl
  have happly : depolReplaceChannel3.toCP ρ = depolReplaceChannel3 ρ := rfl
  rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, happly,
    depolReplaceChannel3_def, QuantumInformation.QuantumChannel.replace_apply]
  have htr_pure : CStarMatrix.trace (CStarMatrix.pureState φ) = 1 :=
    hφ.isDensityMatrix_pureState.trace_eq_one
  have htr_smul :
      CStarMatrix.trace
          ((ρ.trace • (((3 : ℝ)⁻¹ : ℂ) • (1 : CStarMatrix (Fin 3) (Fin 3) ℂ))) *
            CStarMatrix.pureState φ) =
        ρ.trace * ((3 : ℝ)⁻¹ : ℂ) := by
    rw [smul_mul_assoc, CStarMatrix.trace_smul, smul_mul_assoc, CStarMatrix.trace_smul,
      one_mul, htr_pure, smul_eq_mul, smul_eq_mul, mul_one]
  rw [htr_smul]
  have htr_ρ : ρ.trace = X.trace := by rw [CStarMatrix.trace_def]; rfl
  have htr_R : (X * (((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))).trace =
      X.trace * ((3 : ℝ)⁻¹ : ℂ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [htr_ρ, htr_R]

/-- Induced B-side observable `ℰ_depol†(|φ⟩⟨φ|) = (1/3) I_3` for any unit probe `φ : Fin 3 → ℂ`. -/
theorem inducedObsB_depolReplaceChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    CStarMatrix.ofMatrix.symm (inducedObsB depolReplaceChannel3 φ) =
      ((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  inducedObsA_depolReplaceChannel3 hφ

/-- Sorted eigenvalues of `inducedObsA depolReplaceChannel3 φ` are `![1 / 3, 1 / 3, 1 / 3]`. -/
theorem sortedEigvals_inducedObsA_depolReplaceChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA depolReplaceChannel3 φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depolReplaceChannel3 φ)).1 =
      ![1 / 3, 1 / 3, 1 / 3] := by
  have hanti : Antitone (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hmat : CStarMatrix.ofMatrix.symm (inducedObsA depolReplaceChannel3 φ) =
      Matrix.diagonal fun i : Fin 3 ↦ (((![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i : ℝ) : ℂ) := by
    rw [inducedObsA_depolReplaceChannel3 hφ]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  convert sortedEigvals_diagonal_of_antitone hanti using 2

/-- Sorted eigenvalues of `inducedObsB depolReplaceChannel3 φ` are `![1 / 3, 1 / 3, 1 / 3]`. -/
theorem sortedEigvals_inducedObsB_depolReplaceChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB depolReplaceChannel3 φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depolReplaceChannel3 φ)).1 =
      ![1 / 3, 1 / 3, 1 / 3] :=
  sortedEigvals_inducedObsA_depolReplaceChannel3 hφ

/-- Antisymmetric Kraus matrices `K_0, K_1, K_2` on `Fin 3` for `wernerHolevoChannel3`. -/
@[expose] def whKrausMat (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  match k with
  | 0 => !![0, 0, 0; 0, 0, c; 0, -c, 0]
  | 1 => !![0, 0, -c; 0, 0, 0; c, 0, 0]
  | 2 => !![0, c, 0; -c, 0, 0; 0, 0, 0]

/-- Antisymmetric Kraus operators `K_0, K_1, K_2` for the `N = 3` Werner-Holevo channel. -/
@[expose] def wernerHolevoKraus3 (k : Fin 3) : CStarMatrix (Fin 3) (Fin 3) ℂ :=
  CStarMatrix.ofMatrix (whKrausMat k)

/-- CPTP completeness relation `∑ k, K_kᴴ K_k = 1` for `wernerHolevoKraus3`. -/
theorem wernerHolevoKraus3_cptp :
    ∑ k : Fin 3, (wernerHolevoKraus3 k).conjTranspose * wernerHolevoKraus3 k = 1 := by
  have hinv_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply CStarMatrix.ofMatrix.symm.injective
  simp only [Fin.sum_univ_three, wernerHolevoKraus3, ofMatrix_symm_add_wh, ofMatrix_symm_mul_wh,
    ofMatrix_symm_conjTranspose_wh, CStarMatrix.ofMatrix.symm_apply_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [whKrausMat, Matrix.mul_apply, Fin.sum_univ_three, hinv_mul] <;> norm_num

/-- Canonical `N = 3` Werner-Holevo quantum channel `𝒲(X) = (1 / 2) (Tr(X) I_3 - Xᵀ)`. -/
@[expose] def wernerHolevoChannel3 : QuantumInformation.QuantumChannel (Fin 3) (Fin 3) :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus wernerHolevoKraus3 wernerHolevoKraus3_cptp

theorem wernerHolevoChannel3_def :
    wernerHolevoChannel3 =
      QuantumInformation.QuantumChannel.ofSchrodingerKraus
        wernerHolevoKraus3 wernerHolevoKraus3_cptp := rfl

/-- Induced observable `𝒲†(|φ⟩⟨φ|) = (1 / 2) (I_3 - φ* φᵀ)` for any unit probe `φ : Fin 3 → ℂ`. -/
theorem inducedObsA_wernerHolevoChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ) =
      ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (fun i ↦ star (φ i)) φ) := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
  let ρ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix X
  have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ)).trace =
      CStarMatrix.trace (ρ * inducedObsA wernerHolevoChannel3 φ) := by
    rw [CStarMatrix.trace_def]; rfl
  have happly : wernerHolevoChannel3.toCP ρ = wernerHolevoChannel3 ρ := rfl
  rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
    ofMatrix_symm_mul_wh, happly]
  let A0 : Matrix (Fin 3) (Fin 3) ℂ := whKrausMat 0
  let A1 : Matrix (Fin 3) (Fin 3) ℂ := whKrausMat 1
  let A2 : Matrix (Fin 3) (Fin 3) ℂ := whKrausMat 2
  let P : Matrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ)
  have hpure : ∀ i j : Fin 3, P i j = φ i * star (φ j) := fun _ _ ↦ rfl
  have hsum_norm : φ 0 * (starRingEnd ℂ) (φ 0) + φ 1 * (starRingEnd ℂ) (φ 1) +
      φ 2 * (starRingEnd ℂ) (φ 2) = 1 := by
    simpa [Fin.sum_univ_three, Complex.star_def] using hφ.sum_mul_star_eq_one
  have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdual : A0ᴴ * P * A0 + A1ᴴ * P * A1 + A2ᴴ * P * A2 =
      ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (fun i ↦ star (φ i)) φ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [A0, A1, A2, whKrausMat, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Fin.sum_univ_three, hpure]; ring_nf; rw [hinv_sq])
    · linear_combination (1 / 2 : ℂ) * hsum_norm
    · ring
    · ring
    · ring
    · linear_combination (1 / 2 : ℂ) * hsum_norm
    · ring
    · ring
    · ring
    · linear_combination (1 / 2 : ℂ) * hsum_norm
  have h_act : CStarMatrix.ofMatrix.symm (wernerHolevoChannel3 ρ) =
      A0 * X * A0ᴴ + A1 * X * A1ᴴ + A2 * X * A2ᴴ := by
    simp only [wernerHolevoChannel3_def, ρ,
      QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply,
      Fin.sum_univ_three, wernerHolevoKraus3, ofMatrix_symm_add_wh, ofMatrix_symm_mul_wh,
      ofMatrix_symm_conjTranspose_wh, CStarMatrix.ofMatrix.symm_apply_apply]
    rfl
  rw [h_act, ← hdual]
  calc ((A0 * X * A0ᴴ + A1 * X * A1ᴴ + A2 * X * A2ᴴ) * P).trace
      = (A0 * (X * (A0ᴴ * P))).trace + (A1 * (X * (A1ᴴ * P))).trace +
          (A2 * (X * (A2ᴴ * P))).trace := by
        simp only [add_mul, Matrix.trace_add, Matrix.mul_assoc]
    _ = (X * (A0ᴴ * P) * A0).trace + (X * (A1ᴴ * P) * A1).trace +
          (X * (A2ᴴ * P) * A2).trace := by
        rw [Matrix.trace_mul_comm A0, Matrix.trace_mul_comm A1, Matrix.trace_mul_comm A2]
    _ = (X * (A0ᴴ * P * A0 + A1ᴴ * P * A1 + A2ᴴ * P * A2)).trace := by
        simp only [mul_add, Matrix.trace_add, Matrix.mul_assoc]

/-- Induced B-side observable `𝒲†(|φ⟩⟨φ|) = (1 / 2) (I_3 - φ* φᵀ)` for any unit probe `φ`. -/
theorem inducedObsB_wernerHolevoChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    CStarMatrix.ofMatrix.symm (inducedObsB wernerHolevoChannel3 φ) =
      ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (fun i ↦ star (φ i)) φ) :=
  inducedObsA_wernerHolevoChannel3 hφ

private lemma exists_unitary_conj_vecMulVec_single {v : Fin 3 → ℂ} (hv : IsUnitVec v)
    (idx : Fin 3) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      U.1 * Matrix.vecMulVec v (star v) * U.1ᴴ = Matrix.diagonal (Pi.single idx (1 : ℂ)) := by
  let e : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1 := by
      simpa [Complex.normSq_eq_norm_sq] using hv
    simp [e, hsum]
  let s : Set (Fin 3) := {idx}
  have hs_ortho : Orthonormal ℂ (s.domRestrict (fun _ : Fin 3 ↦ e)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = idx := i.2
    have hj : j.1 = idx := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [inner_self_eq_norm_sq_to_K, he_norm]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = Fintype.card (Fin 3) := by
    simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hs_ortho
  have hb_idx : b idx = e := hb idx (Set.mem_singleton idx)
  let U_mat : Matrix (Fin 3) (Fin 3) ℂ := fun j i ↦ star ((b j).ofLp i)
  have hU_inner (j k : Fin 3) :
      ∑ i : Fin 3, U_mat j i * star (U_mat k i) = if j = k then 1 else 0 := by
    have hor := orthonormal_iff_ite.mp b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hor
    simpa [U_mat, dotProduct, mul_comm] using hor
  have hU_unit : U_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hU_inner j k
  refine ⟨⟨U_mat, hU_unit⟩, ?_⟩
  ext j k
  have hL : ∑ a : Fin 3, U_mat j a * v a = if j = idx then 1 else 0 := by
    have hor := orthonormal_iff_ite.mp b.orthonormal j idx
    rw [hb_idx, EuclideanSpace.inner_eq_star_dotProduct] at hor
    simpa [U_mat, e, dotProduct, mul_comm] using hor
  have hR : ∑ c : Fin 3, star (v c) * star (U_mat k c) = if idx = k then 1 else 0 := by
    have hor := orthonormal_iff_ite.mp b.orthonormal idx k
    rw [hb_idx, EuclideanSpace.inner_eq_star_dotProduct] at hor
    simpa [U_mat, e, dotProduct, mul_comm] using hor
  have hmul : (U_mat * Matrix.vecMulVec v (star v) * U_matᴴ) j k =
      (∑ a : Fin 3, U_mat j a * v a) * (∑ c : Fin 3, star (v c) * star (U_mat k c)) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hmul, hL, hR, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases hji : j = idx <;> simp [hji]
  · simp only [hjk, ↓reduceIte]
    by_cases hji : j = idx
    · subst hji; simp [hjk]
    · simp [hji]

/-- Sorted eigenvalues of `v vᴴ` for a unit vector `v : Fin 3 → ℂ` are `![1, 0, 0]`. -/
theorem sortedEigvals_vecMulVec_self_star {v : Fin 3 → ℂ} (hv : IsUnitVec v) :
    sortedEigvals (Matrix.vecMulVec v (star v)) (Matrix.posSemidef_vecMulVec_self_star v).1 =
      ![1, 0, 0] := by
  obtain ⟨U, hU⟩ := exists_unitary_conj_vecMulVec_single hv 0
  have hanti : Antitone (![1, 0, 0] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hdiag : U.1 * Matrix.vecMulVec v (star v) * U.1ᴴ =
      Matrix.diagonal fun j : Fin 3 ↦ (((![1, 0, 0] : Fin 3 → ℝ) j : ℝ) : ℂ) := by
    rw [hU]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← sortedEigvals_mul_mul_conjTranspose (Matrix.posSemidef_vecMulVec_self_star v).1 U]
  convert sortedEigvals_diagonal_of_antitone hanti using 2

/-- Sorted eigenvalues of `inducedObsA wernerHolevoChannel3 φ` are `![1 / 2, 1 / 2, 0]` for every
unit probe `φ : Fin 3 → ℂ`. -/
theorem sortedEigvals_inducedObsA_wernerHolevoChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg wernerHolevoChannel3 φ)).1 =
      ![1 / 2, 1 / 2, 0] := by
  let v : Fin 3 → ℂ := fun i ↦ star (φ i)
  have hv : IsUnitVec v := by
    simpa [v, isUnitVec_iff, Complex.normSq_conj] using hφ
  obtain ⟨U, hU⟩ := exists_unitary_conj_vecMulVec_single hv 2
  have hv_star : star v = φ := funext fun i ↦ star_star (φ i)
  have hK : CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ) =
      ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec v (star v)) := by
    rw [hv_star]
    exact inducedObsA_wernerHolevoChannel3 hφ
  have hUU : U.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hconj : U.1 * CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ) * U.1ᴴ =
      Matrix.diagonal fun j : Fin 3 ↦ (((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j : ℝ) : ℂ) := by
    rw [hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hUU, hU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hanti : Antitone (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hKA_herm : (CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ)).IsHermitian :=
    (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg wernerHolevoChannel3 φ)).1
  rw [← sortedEigvals_mul_mul_conjTranspose hKA_herm U]
  convert sortedEigvals_diagonal_of_antitone hanti using 2

/-- Sorted eigenvalues of `inducedObsB wernerHolevoChannel3 φ` are `![1 / 2, 1 / 2, 0]` for every
unit probe `φ : Fin 3 → ℂ`. -/
theorem sortedEigvals_inducedObsB_wernerHolevoChannel3 {φ : Fin 3 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB wernerHolevoChannel3 φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg wernerHolevoChannel3 φ)).1 =
      ![1 / 2, 1 / 2, 0] :=
  sortedEigvals_inducedObsA_wernerHolevoChannel3 hφ

/-- Exact privacy-energy identity for `depolReplaceChannel3 ⊗ wernerHolevoChannel3`:
`⟨ψ| (1/3) I_3 ⊗ 𝒲†(|φ_B⟩⟨φ_B|) |ψ⟩ = (1 / 6) * (1 - Re(vᴴ ρ_B v))` with `v = φ_B*`. -/
theorem privacyEnergy_replace_wernerHolevo3
    {φA φB : Fin 3 → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB)
    {ψ : Fin 3 × Fin 3 → ℂ} (hψ : IsUnitVec ψ) :
    let v : Fin 3 → ℂ := fun i ↦ star (φB i)
    privacyEnergy (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA φB) ψ =
      (1 / 6 : ℝ) * (1 - (star v ⬝ᵥ (reducedRight ψ).mulVec v).re) := by
  intro v
  have hA := inducedObsA_depolReplaceChannel3 hφA
  have hv_star : star v = φB := funext fun i ↦ star_star (φB i)
  have hB : CStarMatrix.ofMatrix.symm (inducedObsB wernerHolevoChannel3 φB) =
      ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec v (star v)) := by
    rw [hv_star]
    exact inducedObsB_wernerHolevoChannel3 hφB
  have hobs : CStarMatrix.ofMatrix.symm
      (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA φB) =
      (((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ
        (((1 / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec v (star v))) := by
    rw [inducedObsAB_def, CStarMatrix.ofMatrix.symm_apply_apply, hA, hB]
  let B : Matrix (Fin 3) (Fin 3) ℂ := 1 - Matrix.vecMulVec v (star v)
  have htr_pure :
      (CStarMatrix.ofMatrix.symm
          (CStarMatrix.pureState ψ *
            inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA φB)).trace =
        ((1 / 6 : ℝ) : ℂ) * (reducedRight ψ * B).trace := by
    rw [ofMatrix_symm_mul_wh, hobs]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm (a b : Fin 3) :
        (∑ x : Fin 3, ∑ y : Fin 3,
          (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)) (a, b) (x, y) *
            ((((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ
              (((1 / 2 : ℝ) : ℂ) • B)) (x, y) (a, b)) =
          ((1 / 6 : ℝ) : ℂ) *
            ∑ y : Fin 3, (ψ (a, b) * star (ψ (a, y))) * B y b := by
      rw [Fintype.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [CStarMatrix.pureState_def, CStarMatrix.ofMatrix.symm_apply_apply,
          Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one]
        push_cast
        ring
      · intro x hx
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
    have hsum_ab :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
          (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)) (a, b) (x, y) *
            ((((3 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ
              (((1 / 2 : ℝ) : ℂ) • B)) (x, y) (a, b)) =
          ((1 / 6 : ℝ) : ℂ) *
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ y : Fin 3, (ψ (a, b) * star (ψ (a, y))) * B y b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ hterm a b
    rw [hsum_ab]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [reducedRight_apply, Finset.sum_mul]
  have htr_B : (reducedRight ψ * B).trace = 1 - (star v ⬝ᵥ (reducedRight ψ).mulVec v) := by
    have htr_ρB : (reducedRight ψ).trace = 1 := hψ.isDensityMatrix_reducedRight.trace
    have htr_proj :
        (reducedRight ψ * Matrix.vecMulVec v (star v)).trace =
          star v ⬝ᵥ (reducedRight ψ).mulVec v := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [show B = 1 - Matrix.vecMulVec v (star v) from rfl, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, htr_ρB, htr_proj]
  rw [privacyEnergy_def, CStarMatrix.trace_def, htr_pure, htr_B]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.one_re]

/-- Rayleigh quotient upper bound `Re(vᴴ ρ v) ≤ σ_0(ρ)` for PSD `ρ : Matrix (Fin 3) (Fin 3) ℂ`
and any unit vector `v : Fin 3 → ℂ`. -/
theorem re_star_dotProduct_mulVec_le_sortedEigvals_zero
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef)
    {v : Fin 3 → ℂ} (hv : IsUnitVec v) :
    (star v ⬝ᵥ ρ.mulVec v).re ≤ sortedEigvals ρ hρ.1 0 := by
  have htr : (ρ * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ ρ.mulVec v := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hvn := re_trace_mul_le_sum_sortedEigvals hρ (Matrix.posSemidef_vecMulVec_self_star v)
  rw [htr, sortedEigvals_vecMulVec_self_star hv] at hvn
  simpa [Fin.sum_univ_three] using hvn

/-- Non-vacuous joint-hypothesis witness for Theorem 1(ii-c) (`theorem_main_phase_transition`):
the `N = 3` Werner-Holevo channel `ℰA = wernerHolevoChannel3` and completely depolarizing
channel `ℰB = depolReplaceChannel3` satisfy all hypotheses of part `(ii-c)` at `M = 2` and
`s = Real.log 2`, yielding `optimalPrivacyBudget ℰA ℰB 0 = ⊤`,
`optimalPrivacyBudget ℰA ℰB (Real.log 2) < ⊤`,
`optimalPrivacyBudget ℰA ℰB (Real.log 2) ≤ certifiedPrivacyBudget ℰA ℰB (Real.log 2)`, and
`certifiedPrivacyBudget ℰA ℰB (Real.log 2) < ⊤`. -/
theorem exists_main_phase_transition_privatization_witness :
    ∃ (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 3) (Fin 3))
      (φA₀ φB₀ : Fin 3 → ℂ),
      IsUnitVec φA₀ ∧ IsUnitVec φB₀ ∧
      (let KA₀ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA₀)
       let KB₀ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB₀)
       have hKA₀ : KA₀.PosSemidef :=
         CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA₀)
       have hKB₀ : KB₀.PosSemidef :=
         CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB₀)
       sortedEigvals KA₀ hKA₀.1 (Fin.last 2) = 0 ∧
       0 < sortedEigvals KA₀ hKA₀.1 0 ∧
       0 < sortedEigvals KB₀ hKB₀.1 (Fin.last 2)) ∧
      Real.log 2 ≤ Real.log ((2 : ℕ) + 1 : ℝ) ∧
      (∀ (φA φB : Fin 3 → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) <
          Real.log 2) ∧
      optimalPrivacyBudget ℰA ℰB 0 = ⊤ ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) < ⊤ ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) ≤ certifiedPrivacyBudget ℰA ℰB (Real.log 2) ∧
      certifiedPrivacyBudget ℰA ℰB (Real.log 2) < ⊤ := by
  let φ0 : Fin 3 → ℂ := Pi.single 0 1
  have hφ0 : IsUnitVec φ0 := isUnitVec_single 0
  have hdmin_eq : ∀ (φA φB : Fin 3 → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB depolReplaceChannel3 φB)
      have hKA : KA.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg wernerHolevoChannel3 φA)
      have hKB : KB.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depolReplaceChannel3 φB)
      dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) = 1 := by
    intro φA φB hφA hφB KA KB hKA hKB
    rw [dMin_def, sortedEigvals_inducedObsA_wernerHolevoChannel3 hφA,
      sortedEigvals_inducedObsB_depolReplaceChannel3 hφB]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦
        muTildeVec (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j =
        muTildeVec (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ)
          (Fin.last 2)) = {2} := by
      ext j
      fin_cases j <;> simp [muTildeVec_def]
    rw [hfilt]
    decide
  have hs_hi : Real.log 2 ≤ Real.log ((2 : ℕ) + 1 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h0_spec :
      let KA₀ := CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φ0)
      let KB₀ := CStarMatrix.ofMatrix.symm (inducedObsB depolReplaceChannel3 φ0)
      have hKA₀ : KA₀.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg wernerHolevoChannel3 φ0)
      have hKB₀ : KB₀.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depolReplaceChannel3 φ0)
      sortedEigvals KA₀ hKA₀.1 (Fin.last 2) = 0 ∧
      0 < sortedEigvals KA₀ hKA₀.1 0 ∧
      0 < sortedEigvals KB₀ hKB₀.1 (Fin.last 2) := by
    intro KA₀ KB₀ hKA₀ hKB₀
    rw [sortedEigvals_inducedObsA_wernerHolevoChannel3 hφ0,
      sortedEigvals_inducedObsB_depolReplaceChannel3 hφ0]
    norm_num
  have hlog_lt : ∀ (φA φB : Fin 3 → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA wernerHolevoChannel3 φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB depolReplaceChannel3 φB)
      have hKA : KA.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg wernerHolevoChannel3 φA)
      have hKB : KB.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depolReplaceChannel3 φB)
      Real.log (dMin (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) <
        Real.log 2 := by
    intro φA φB hφA hφB KA KB hKA hKB
    rw [hdmin_eq φA φB hφA hφB]
    simp only [Nat.cast_one, Real.log_one]
    exact Real.log_pos (by norm_num)
  have hmain := theorem_main_phase_transition (M := 2) wernerHolevoChannel3 depolReplaceChannel3
  have htop : optimalPrivacyBudget wernerHolevoChannel3 depolReplaceChannel3 0 = ⊤ :=
    hmain.2.2.2.1 hφ0 hφ0 h0_spec.1 h0_spec.2.1 h0_spec.2.2
  have hfin : optimalPrivacyBudget wernerHolevoChannel3 depolReplaceChannel3 (Real.log 2) < ⊤ :=
    hmain.2.2.2.2.1 (by simpa using hs_hi) hlog_lt
  have hcert := hmain.2.2.2.2.2.2
  have hcert_le :
      optimalPrivacyBudget wernerHolevoChannel3 depolReplaceChannel3 (Real.log 2) ≤
        certifiedPrivacyBudget wernerHolevoChannel3 depolReplaceChannel3 (Real.log 2) :=
    hcert.2.1 (by simpa using hs_hi)
  have hcert_fin :
      certifiedPrivacyBudget wernerHolevoChannel3 depolReplaceChannel3 (Real.log 2) < ⊤ :=
    hcert.2.2.2.2.1 (by simpa using hs_hi) hlog_lt
  exact ⟨wernerHolevoChannel3, depolReplaceChannel3, φ0, φ0, hφ0, hφ0, h0_spec, hs_hi,
    hlog_lt, htop, hfin, hcert_le, hcert_fin⟩

end WernerHolevoWitness

end Papers.arxiv_2601_19126
