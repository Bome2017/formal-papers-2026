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

public import Papers.arxiv_2601_19126.BlockDepolarizing
public import Papers.arxiv_2601_19126.MainPhaseTransition

/-!
# Privacy Bounds for Two-Qubit Block-Depolarizing Mechanisms (Section 4)

Formalization of Section 4 (`\label{sec:exp}`, `main.tex:628-720`: Propositions 1–2) and
Appendix F (`main.tex:1212-1256`) of
`arXiv:2601.19126v2`, together with non-vacuous joint-hypothesis witnesses for Theorem 1 and an
explicit $N = 2$ witness documenting the strict relaxation gap
$\widetilde{J}_{\min}(\mathcal{K}_\phi, \log N) < J_{\min}(\mathcal{K}_\phi, \log N)$ at
$s = \log N$ (`Section 3.3`, `main.tex:533-541`).

## Main declarations

- `proposition_qldp_exp_1`: Proposition 1 (`\label{prop:qldp-exp-1}`, Section 4.2,
  `main.tex:655-693` & Appendix F, `main.tex:1212-1256`), bounding $\varepsilon^*(s)$ for the
  symmetric two-qubit block-depolarizing mechanism $\mathcal{E}_a = \mathcal{E}_b =
  \mathcal{N}_{1/2}$ on $s \le \log 2$ and $\log 2 < s \le \log 4$.
- `proposition_qldp_exp_2`: Proposition 2 (`\label{prop:qldp-exp-2}`, Section 4.3,
  `main.tex:694-720`), establishing $\varepsilon^*(s) = +\infty$ for $s \le \log 2$ and finite
  privacy leakage $\varepsilon^*(s) \le \log(3\tau/(1-\tau))$ for $\log 2 < s \le \log 4$ under the
  asymmetric mechanism $\mathcal{E}'_a = \mathcal{N}_0$, $\mathcal{E}'_b = \mathcal{N}_{1/2}$.
- `proposition_qldp_exp_tau_strictAnti`: strict decrease of $\tau(s)$ in $s \in (\log 2, \log 4]$
  (`main.tex:675, 716`).
- `exists_main_phase_transition_low_entanglement_witness`: non-vacuous joint-hypothesis witness for
  Theorem 1(i) (`theorem_main_phase_transition`).
- `exists_main_phase_transition_strict_decrease_witness`: non-vacuous joint-hypothesis witness for
  Theorem 1(ii-d) and the certified privacy budget sandwich
  $\varepsilon^*(\log 2) \le \overline{\varepsilon}(\log 2) < \varepsilon^*(0)$
  (`theorem_main_phase_transition`).
- `thm5_iii_counterexample`: explicit $N = 2$ diagonal CPTP channel witness showing the strict
  relaxation gap $\widetilde{J}_{\min}(\mathcal{K}_\phi, \log 2) = 1/6 < 2/9 =
  J_{\min}(\mathcal{K}_\phi, \log 2)$ at $s = \log 2$ (`Section 3.3`, `main.tex:533-541`).

## Formalization Notes

See `Papers/arxiv_2601_19126/README.md` (`## Formalization Notes`) and
`thm5_iii_counterexample` (`Section 3.3`, `main.tex:533-541`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2601_19126

/-! ### Propositions 1 and 2 (Sections 4.2–4.3) -/

section NumericalExperiments

/-- **Proposition 1 (`\label{prop:qldp-exp-1}`, Section 4.2 & Appendix F,
`main.tex:655-693, 1212-1256`)**: for the symmetric two-qubit block-depolarizing mechanism
`ℰ = 𝒩_{1/2}`:
1. For `s ≤ log 2`: `ε*(s) ≤ 2 log 3`.
2. For `log 2 < s ≤ log 4`: for the unique `τ ∈ [1/2, 1)` with `binaryPairEntropy τ = s`,
   `ε*(s) ≤ log ((8 τ + 1) / (3 - 2 τ))`. -/
theorem proposition_qldp_exp_1 :
    let ℰ := blockDepolarizingChannel
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (∀ s : ℝ, s ≤ Real.log 2 → optimalPrivacyBudget ℰ ℰ s ≤ ((2 * Real.log 3 : ℝ) : EReal)) ∧
    (∀ s : ℝ, Real.log 2 < s → s ≤ Real.log 4 →
      ∃! τ : ℝ, 1 / 2 ≤ τ ∧ τ < 1 ∧ binaryPairEntropy τ = s ∧
        optimalPrivacyBudget ℰ ℰ s ≤ (Real.log ((8 * τ + 1) / (3 - 2 * τ)) : EReal)) := by
  intro ℰ
  refine ⟨?_, ?_⟩
  · intro s hs
    have hratio_le : optimalPrivacyRatio ℰ ℰ s ≤ ENNReal.ofReal 9 := by
      refine iSup₂_le fun φA φB ↦ ?_
      obtain ⟨a₁, b₁, hb₁0, hb₁a₁, hab₁, ha₁_lo, ha₁_hi, heigA⟩ :=
        sortedEigvals_inducedObsA_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) φA.2
      obtain ⟨a₂, b₂, hb₂0, hb₂a₂, hab₂, ha₂_lo, ha₂_hi, heigB⟩ :=
        sortedEigvals_inducedObsB_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) φB.2
      have hmax_le : jMax (inducedObsAB ℰ ℰ φA.1 φB.1) s ≤ 9 / 64 := by
        have hanti : jMax (inducedObsAB ℰ ℰ φA.1 φB.1) s ≤
            jMax (inducedObsAB ℰ ℰ φA.1 φB.1) 0 := by
          have hs_fin : s ≤ Real.log ((3 + 1 : ℕ) : ℝ) :=
            hs.trans (Real.log_le_log (by norm_num) (by norm_num))
          rw [jMax_def, jMax_def]
          exact csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰ ℰ φA.2 φB.2 0)
            ((nonempty_entangledPureSet_fin (Nat.succ_pos 3) hs_fin).image _)
            (Set.image_mono fun ψ hψ ↦ ⟨hψ.1, IsUnitVec.entanglementEntropy_nonneg hψ.1⟩)
        have h0 := (theorem_max_product ℰ ℰ φA.2 φB.2).1 0 (by positivity)
        rw [h0, heigA _, heigB _] at hanti
        have hμ0 : muVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] 0 = a₁ * a₂ := by simp [muVec_def]
        rw [hμ0] at hanti
        refine hanti.trans ?_
        nlinarith
      have hmin_ge : 1 / 64 ≤ jMin (inducedObsAB ℰ ℰ φA.1 φB.1) s := by
        have hlow := ((theorem_min_product ℰ ℰ φA.2 φB.2).1 s ?_).2
        · rw [heigA _, heigB _] at hlow
          have hμt3 : muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] (Fin.last 3) = b₁ * b₂ := by
            simp [muTildeVec_def]
          rw [hμt3] at hlow
          refine le_trans ?_ hlow
          nlinarith
        · rw [heigA _, heigB _]
          have hd2 : 2 ≤ dMin (muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂]) := by
            have hsub : ({2, 3} : Finset (Fin 4)) ⊆
                Finset.univ.filter (fun j ↦
                  muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] j =
                    muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] (Fin.last 3)) := by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl <;> simp [muTildeVec_def]
            calc 2 = ({2, 3} : Finset (Fin 4)).card := by decide
              _ ≤ dMin (muTildeVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂]) := Finset.card_le_card hsub
          exact hs.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hd2))
      rw [privacyRatio_def]
      calc ENNReal.ofReal (jMax (inducedObsAB ℰ ℰ φA.1 φB.1) s) /
              ENNReal.ofReal (jMin (inducedObsAB ℰ ℰ φA.1 φB.1) s)
          ≤ ENNReal.ofReal (9 / 64) / ENNReal.ofReal (1 / 64) :=
            ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hmax_le) (ENNReal.ofReal_le_ofReal hmin_ge)
        _ = ENNReal.ofReal ((9 / 64) / (1 / 64)) :=
            (ENNReal.ofReal_div_of_pos (by positivity)).symm
        _ = ENNReal.ofReal 9 := by norm_num
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      have h9 : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
      rw [h9, Real.log_pow]
      norm_num
    have hne_top : optimalPrivacyRatio ℰ ℰ s ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio_le
    simp only [optimalPrivacyBudget_def, hne_top, ite_false, ← hlog9]
    exact EReal.coe_le_coe_iff.mpr
      (Real.log_le_log
        (lt_of_lt_of_le zero_lt_one
          (ENNReal.toReal_mono hne_top
            (one_le_optimalPrivacyRatio (by decide : 0 < 4) ℰ ℰ
              (hs.trans (Real.log_le_log (by norm_num) (by norm_num))))))
        (ENNReal.toReal_le_of_le_ofReal (by norm_num) hratio_le))
  · intro s hs_lo hs_hi
    obtain ⟨τ, ⟨hτ_lo, hτ_hi, hτ_eq⟩, hτ_uniq⟩ := exists_unique_binaryPairEntropy_Icc hs_lo hs_hi
    have hratio_le : optimalPrivacyRatio ℰ ℰ s ≤ ENNReal.ofReal ((8 * τ + 1) / (3 - 2 * τ)) := by
      refine iSup₂_le fun φA φB ↦ ?_
      obtain ⟨a₁, b₁, hb₁0, hb₁a₁, hab₁, ha₁_lo, ha₁_hi, heigA⟩ :=
        sortedEigvals_inducedObsA_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) φA.2
      obtain ⟨a₂, b₂, hb₂0, hb₂a₂, hab₂, ha₂_lo, ha₂_hi, heigB⟩ :=
        sortedEigvals_inducedObsB_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) φB.2
      have hmax := jMax_le_of_pair_weights_Icc ℰ ℰ φA.2 φB.2 hb₁0 hb₁a₁ hb₂0 hb₂a₂
        hτ_lo hτ_hi heigA heigB
      have hmin := jMin_ge_of_pair_weights_Icc ℰ ℰ φA.2 φB.2 hb₁0 hb₁a₁ hb₂0 hb₂a₂
        hτ_lo hτ_hi heigA heigB
      rw [hτ_eq] at hmax hmin
      have hb1 : b₁ = 1 / 2 - a₁ := by linarith
      have hb2 : b₂ = 1 / 2 - a₂ := by linarith
      have hnum : τ * (a₁ * a₂) + (1 - τ) * (b₁ * b₂) ≤ (8 * τ + 1) / 64 := by
        rw [hb1, hb2]
        nlinarith
      have hden : (3 - 2 * τ) / 64 ≤ (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) := by
        have h1 : (3 - 2 * τ) / 8 ≤ (1 - τ) * a₁ + τ * b₁ := by
          rw [hb1]; nlinarith
        have hb2_ge : (1 / 8 : ℝ) ≤ b₂ := by linarith
        calc (3 - 2 * τ) / 64 = ((3 - 2 * τ) / 8) * (1 / 8) := by ring
          _ ≤ ((1 - τ) * a₁ + τ * b₁) * b₂ := by nlinarith
          _ = (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) := by ring
      have hden_pos : (0 : ℝ) < (3 - 2 * τ) / 64 := by linarith
      rw [privacyRatio_def]
      calc ENNReal.ofReal (jMax (inducedObsAB ℰ ℰ φA.1 φB.1) s) /
              ENNReal.ofReal (jMin (inducedObsAB ℰ ℰ φA.1 φB.1) s)
          ≤ ENNReal.ofReal ((8 * τ + 1) / 64) / ENNReal.ofReal ((3 - 2 * τ) / 64) :=
            ENNReal.div_le_div (ENNReal.ofReal_le_ofReal (hmax.trans hnum))
              (ENNReal.ofReal_le_ofReal (hden.trans hmin))
        _ = ENNReal.ofReal (((8 * τ + 1) / 64) / ((3 - 2 * τ) / 64)) :=
            (ENNReal.ofReal_div_of_pos hden_pos).symm
        _ = ENNReal.ofReal ((8 * τ + 1) / (3 - 2 * τ)) := by
            congr 1; exact div_div_div_cancel_right₀ (by norm_num : (64 : ℝ) ≠ 0) _ _
    refine ⟨τ, ⟨hτ_lo, hτ_hi, hτ_eq, ?_⟩, ?_⟩
    · have hne_top : optimalPrivacyRatio ℰ ℰ s ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio_le
      simp only [optimalPrivacyBudget_def, hne_top, ite_false]
      exact EReal.coe_le_coe_iff.mpr
        (Real.log_le_log
          (lt_of_lt_of_le zero_lt_one
            (ENNReal.toReal_mono hne_top
              (one_le_optimalPrivacyRatio (by decide : 0 < 4) ℰ ℰ
                (by simpa [Nat.cast_ofNat] using hs_hi))))
          (ENNReal.toReal_le_of_le_ofReal (div_nonneg (by linarith) (by linarith)) hratio_le))
    · rintro τ' ⟨hτ'lo, hτ'hi, hτ'eq, _⟩
      exact hτ_uniq τ' ⟨hτ'lo, hτ'hi, hτ'eq⟩

/-- **Proposition 2 (`\label{prop:qldp-exp-2}`, Section 4.3, `main.tex:694-720`)**:
for the asymmetric mechanism `ℰ'_A = 𝒩_0` (non-private) and `ℰ'_B = 𝒩_{1/2}`:
1. For `s ≤ log 2`: `ε*(s) = ⊤` (`+∞`, non-private).
2. For `log 2 < s ≤ log 4`: for the unique `τ ∈ [1/2, 1)` with `binaryPairEntropy τ = s`,
   `ε*(s) ≤ log ((3 τ) / (1 - τ)) < ⊤`. -/
theorem proposition_qldp_exp_2 :
    let ℰA := blockDepolarizingChannel (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
    let ℰB := blockDepolarizingChannel
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (∀ s : ℝ, s ≤ Real.log 2 → optimalPrivacyBudget ℰA ℰB s = ⊤) ∧
    (∀ s : ℝ, Real.log 2 < s → s ≤ Real.log 4 →
      ∃! τ : ℝ, 1 / 2 ≤ τ ∧ τ < 1 ∧ binaryPairEntropy τ = s ∧
        optimalPrivacyBudget ℰA ℰB s ≤ (Real.log ((3 * τ) / (1 - τ)) : EReal)) := by
  intro ℰA ℰB
  refine ⟨?_, ?_⟩
  · intro s hs
    let φ0 : Fin 4 → ℂ := ![1, 0, 0, 0]
    have hφ0 : IsUnitVec φ0 := by
      rw [isUnitVec_iff]
      simp [φ0, Fin.sum_univ_four]
    let P_perm : Matrix (Fin 4) (Fin 4) ℂ :=
      fun i j ↦ if j = (![0, 3, 1, 2] : Fin 4 → Fin 4) i then 1 else 0
    have hP_perm : P_perm ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      refine Matrix.mem_unitaryGroup_iff.mpr ?_
      ext i j
      rw [Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [P_perm]
    let U_perm : Matrix.unitaryGroup (Fin 4) ℂ := ⟨P_perm, hP_perm⟩
    have heigA0 : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0)).IsHermitian,
        sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0)) hH =
          ![1 / 2, 1 / 2, 0, 0] := by
      intro hH
      have hdiag := inducedObsA_blockDepolarizingChannel
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) hφ0
      dsimp only at hdiag
      have hconj :
          U_perm.1 * CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) * U_perm.1ᴴ =
            Matrix.diagonal fun j : Fin 4 ↦ ((![1 / 2, 1 / 2, 0, 0] j : ℝ) : ℂ) := by
        rw [hdiag]; ext i j
        simp only [U_perm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          simp [P_perm, φ0, Complex.normSq_one, Complex.normSq_zero]
      have hantiA : Antitone (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      rw [← sortedEigvals_mul_mul_conjTranspose hH U_perm]
      have hdiag_eig := sortedEigvals_diagonal_of_antitone hantiA
      convert hdiag_eig using 2
    have heigB0 : ∀ hH : (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0)).IsHermitian,
        sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0)) hH =
          ![3 / 8, 3 / 8, 1 / 8, 1 / 8] := by
      intro hH
      have hdiag := inducedObsA_blockDepolarizingChannel
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hφ0
      dsimp only at hdiag
      have hconj :
          U_perm.1 * CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) * U_perm.1ᴴ =
            Matrix.diagonal fun j : Fin 4 ↦ ((![3 / 8, 3 / 8, 1 / 8, 1 / 8] j : ℝ) : ℂ) := by
        change U_perm.1 * CStarMatrix.ofMatrix.symm (inducedObsA ℰB φ0) * U_perm.1ᴴ = _
        rw [hdiag]; ext i j
        simp only [U_perm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          simp [P_perm, φ0, Complex.normSq_one, Complex.normSq_zero] <;> norm_num
      have hantiB : Antitone (![3 / 8, 3 / 8, 1 / 8, 1 / 8] : Fin 4 → ℝ) := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
      rw [← sortedEigvals_mul_mul_conjTranspose hH U_perm]
      have hdiag_eig := sortedEigvals_diagonal_of_antitone hantiB
      convert hdiag_eig using 2
    have hs_fin : s ≤ Real.log ((3 + 1 : ℕ) : ℝ) :=
      hs.trans (Real.log_le_log (by norm_num) (by norm_num))
    have hmin_ge := ((theorem_min_product ℰA ℰB hφ0 hφ0).1 s ?_).2
    · rw [heigA0 _, heigB0 _] at hmin_ge
      have hμt3 : muTildeVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] (Fin.last 3) =
          0 := by simp [muTildeVec_def]
      rw [hμt3] at hmin_ge
      have hmin_le : jMin (inducedObsAB ℰA ℰB φ0 φ0) s ≤ 0 := by
        have hHA := (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φ0)).1
        have hHB := (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φ0)).1
        obtain ⟨UA0, hUA0⟩ := exists_unitary_diagonalize_sortedEigvals hHA
        obtain ⟨UB0, hUB0⟩ := exists_unitary_diagonalize_sortedEigvals hHB
        let P_rev : Matrix (Fin 4) (Fin 4) ℂ :=
          fun i j ↦ if j = Fin.rev i then 1 else 0
        have hP_rev : P_rev ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
          refine Matrix.mem_unitaryGroup_iff.mpr ?_
          ext i j
          rw [Matrix.star_eq_conjTranspose]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Fin.sum_univ_four]
          fin_cases i <;> fin_cases j <;> simp [P_rev]
        let U_rev : Matrix.unitaryGroup (Fin 4) ℂ := ⟨P_rev, hP_rev⟩
        let UA : Matrix.unitaryGroup (Fin 4) ℂ := U_rev * UA0
        let UB : Matrix.unitaryGroup (Fin 4) ℂ := U_rev * UB0
        have hUA :
            UA.1 * CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) * UA.1ᴴ =
              Matrix.diagonal fun j : Fin 4 ↦ ((![0, 0, 1 / 2, 1 / 2] j : ℝ) : ℂ) := by
          have h1 :
              UA.1 * CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) * UA.1ᴴ =
                U_rev.1 *
                  (UA0.1 * CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) * UA0.1ᴴ) *
                  U_rev.1ᴴ := by
            simp only [UA, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [h1, hUA0, heigA0 hHA]
          ext i j
          simp only [U_rev, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_four]
          fin_cases i <;> fin_cases j <;> simp [P_rev]
        have hUB :
            UB.1 * CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) * UB.1ᴴ =
              Matrix.diagonal fun j : Fin 4 ↦ ((![1 / 8, 1 / 8, 3 / 8, 3 / 8] j : ℝ) : ℂ) := by
          have h1 :
              UB.1 * CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) * UB.1ᴴ =
                U_rev.1 *
                  (UB0.1 * CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) * UB0.1ᴴ) *
                  U_rev.1ᴴ := by
            simp only [UB, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [h1, hUB0, heigB0 hHB]
          ext i j
          simp only [U_rev, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Fin.sum_univ_four]
          fin_cases i <;> fin_cases j <;> simp [P_rev]
        let lam1 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
        have hlam1_nonneg : ∀ j : Fin 4, 0 ≤ lam1 j := fun j ↦ by
          fin_cases j <;> norm_num [lam1]
        let ψ1 := schmidtVec lam1 UA UB
        have hψ1_mem : ψ1 ∈ entangledPureSet (Fin 4) (Fin 4) s := by
          refine ⟨isUnitVec_schmidtVec hlam1_nonneg
            (by simp [lam1, Fin.sum_univ_four]; norm_num) UA UB, ?_⟩
          have hent1 : shannonEntropyVec lam1 = Real.log 2 := by
            have h1 := binaryPairEntropy_eq_shannonEntropyVec
              (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
            have hlam1_eq : (![(1 : ℝ) / 2, 1 / 2, (1 - 1) / 2, (1 - 1) / 2] : Fin 4 → ℝ) =
                lam1 := by ext j; fin_cases j <;> norm_num [lam1]
            rw [← hlam1_eq, h1, binaryPairEntropy_one]
          rw [entanglementEntropy_schmidtVec hlam1_nonneg UA UB, hent1]
          exact hs
        have hψ1_val : privacyEnergy (inducedObsAB ℰA ℰB φ0 φ0) ψ1 = 0 := by
          rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φ0 φ0 UA UB,
            hUA, hUB, Matrix.diagonal_transpose]
          simp [lam1, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
        rw [← hψ1_val, jMin_def]
        exact csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φ0 φ0 s) ⟨ψ1, hψ1_mem, rfl⟩
      have hmin_0 : jMin (inducedObsAB ℰA ℰB φ0 φ0) s = 0 := le_antisymm hmin_le hmin_ge
      have hmax_pos : 0 < jMax (inducedObsAB ℰA ℰB φ0 φ0) s := by
        have hle0 : jMax (inducedObsAB ℰA ℰB φ0 φ0) 0 ≤ jMax (inducedObsAB ℰA ℰB φ0 φ0) s := by
          by_cases hs0 : s ≤ 0
          · rw [jMax_def, jMax_def]
            exact csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφ0 hφ0 s)
              ((nonempty_entangledPureSet_fin (Nat.succ_pos 3) (by positivity)).image _)
              (Set.image_mono (entangledPureSet_anti (Fin 4) (Fin 4) hs0))
          · push Not at hs0
            have h0 := (theorem_max_product ℰA ℰB hφ0 hφ0).1 s ?_
            · have h0' := (theorem_max_product ℰA ℰB hφ0 hφ0).1 0 (by positivity)
              rw [h0, h0']
            · rw [heigA0 _, heigB0 _]
              have hd2 : 2 ≤ dMax (muVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8]) := by
                have hsub : ({0, 1} : Finset (Fin 4)) ⊆
                    Finset.univ.filter (fun j ↦
                      muVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] j =
                        muVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] 0) := by
                  intro j hj
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                  rcases hj with rfl | rfl <;> simp [muVec_def]
                exact le_trans (by decide) (Finset.card_le_card hsub)
              exact hs.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hd2))
        have h0' := (theorem_max_product ℰA ℰB hφ0 hφ0).1 0 (by positivity)
        rw [h0', heigA0 _, heigB0 _] at hle0
        have hpos : (0 : ℝ) < muVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] 0 := by
          simp [muVec_def]
        exact hpos.trans_le hle0
      have hne0 : ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φ0 φ0) s) ≠ 0 := by simp [hmax_pos]
      have hratio_probe : privacyRatio ℰA ℰB s φ0 φ0 = ⊤ := by
        simp only [privacyRatio_def, hmin_0, ENNReal.ofReal_zero, ENNReal.div_zero hne0]
      have hopt_top : optimalPrivacyRatio ℰA ℰB s = ⊤ := by
        refine top_unique ?_
        rw [← hratio_probe, optimalPrivacyRatio_def]
        exact le_iSup₂ (f := fun (a : {v : Fin 4 → ℂ // IsUnitVec v})
          (b : {v : Fin 4 → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s a.1 b.1)
          ⟨φ0, hφ0⟩ ⟨φ0, hφ0⟩
      simp [optimalPrivacyBudget_def, hopt_top]
    · rw [heigA0 _, heigB0 _]
      have hd2 : 2 ≤ dMin (muTildeVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8]) := by
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun j ↦
              muTildeVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] j =
                muTildeVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8] (Fin.last 3)) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [muTildeVec_def]
        calc 2 = ({2, 3} : Finset (Fin 4)).card := by decide
          _ ≤ dMin (muTildeVec ![1 / 2, 1 / 2, 0, 0] ![3 / 8, 3 / 8, 1 / 8, 1 / 8]) :=
            Finset.card_le_card hsub
      exact hs.trans (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hd2))
  · intro s hs_lo hs_hi
    obtain ⟨τ, ⟨hτ_lo, hτ_hi, hτ_eq⟩, hτ_uniq⟩ := exists_unique_binaryPairEntropy_Icc hs_lo hs_hi
    have hratio_le : optimalPrivacyRatio ℰA ℰB s ≤ ENNReal.ofReal ((3 * τ) / (1 - τ)) := by
      refine iSup₂_le fun φA φB ↦ ?_
      obtain ⟨a₁, b₁, hb₁0, hb₁a₁, hab₁, ha₁_lo, ha₁_hi, heigA⟩ :=
        sortedEigvals_inducedObsA_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) φA.2
      obtain ⟨a₂, b₂, hb₂0, hb₂a₂, hab₂, ha₂_lo, ha₂_hi, heigB⟩ :=
        sortedEigvals_inducedObsB_blockDepolarizingChannel
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) φB.2
      have hmax := jMax_le_of_pair_weights_Icc ℰA ℰB φA.2 φB.2 hb₁0 hb₁a₁ hb₂0 hb₂a₂
        hτ_lo hτ_hi heigA heigB
      have hmin := jMin_ge_of_pair_weights_Icc ℰA ℰB φA.2 φB.2 hb₁0 hb₁a₁ hb₂0 hb₂a₂
        hτ_lo hτ_hi heigA heigB
      rw [hτ_eq] at hmax hmin
      have hb1 : b₁ = 1 / 2 - a₁ := by linarith
      have hb2 : b₂ = 1 / 2 - a₂ := by linarith
      have hnum : τ * (a₁ * a₂) + (1 - τ) * (b₁ * b₂) ≤ (3 * τ) / 16 := by
        rw [hb1, hb2]
        nlinarith
      have hden : (1 - τ) / 16 ≤ (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) := by
        have hmix : (1 - τ) / 2 ≤ (1 - τ) * a₁ + τ * b₁ := by
          rw [hb1]
          nlinarith
        have hb2_ge : (1 / 8 : ℝ) ≤ b₂ := by linarith
        calc (1 - τ) / 16 = ((1 - τ) / 2) * (1 / 8) := by ring
          _ ≤ ((1 - τ) * a₁ + τ * b₁) * b₂ := by nlinarith
          _ = (1 - τ) * (a₁ * b₂) + τ * (b₁ * b₂) := by ring
      have hden_pos : (0 : ℝ) < (1 - τ) / 16 := by linarith
      rw [privacyRatio_def]
      calc ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s) /
              ENNReal.ofReal (jMin (inducedObsAB ℰA ℰB φA.1 φB.1) s)
          ≤ ENNReal.ofReal ((3 * τ) / 16) / ENNReal.ofReal ((1 - τ) / 16) :=
            ENNReal.div_le_div (ENNReal.ofReal_le_ofReal (hmax.trans hnum))
              (ENNReal.ofReal_le_ofReal (hden.trans hmin))
        _ = ENNReal.ofReal (((3 * τ) / 16) / ((1 - τ) / 16)) :=
            (ENNReal.ofReal_div_of_pos hden_pos).symm
        _ = ENNReal.ofReal ((3 * τ) / (1 - τ)) := by
            congr 1; exact div_div_div_cancel_right₀ (by norm_num : (16 : ℝ) ≠ 0) _ _
    refine ⟨τ, ⟨hτ_lo, hτ_hi, hτ_eq, ?_⟩, ?_⟩
    · have hne_top : optimalPrivacyRatio ℰA ℰB s ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio_le
      simp only [optimalPrivacyBudget_def, hne_top, ite_false]
      exact EReal.coe_le_coe_iff.mpr
        (Real.log_le_log
          (lt_of_lt_of_le zero_lt_one
            (ENNReal.toReal_mono hne_top
              (one_le_optimalPrivacyRatio (by decide : 0 < 4) ℰA ℰB
                (by simpa [Nat.cast_ofNat] using hs_hi))))
          (ENNReal.toReal_le_of_le_ofReal (div_nonneg (by linarith) (by linarith)) hratio_le))
    · rintro τ' ⟨hτ'lo, hτ'hi, hτ'eq, _⟩
      exact hτ_uniq τ' ⟨hτ'lo, hτ'hi, hτ'eq⟩

/-- **Monotonic decrease of `τ(s)`** (`main.tex:675, 716`): for any `s₁ < s₂` in
`(log 2, log 4]`, the unique parameters `τ₁, τ₂ ∈ [1/2, 1)` solving `binaryPairEntropy τᵢ = sᵢ`
satisfy `τ₂ < τ₁`. -/
theorem proposition_qldp_exp_tau_strictAnti {s₁ s₂ τ₁ τ₂ : ℝ}
    (h1_lo : 1 / 2 ≤ τ₁) (h1_hi : τ₁ < 1) (h2_lo : 1 / 2 ≤ τ₂) (h2_hi : τ₂ < 1)
    (heq₁ : binaryPairEntropy τ₁ = s₁) (heq₂ : binaryPairEntropy τ₂ = s₂) (hs : s₁ < s₂) :
    τ₂ < τ₁ :=
  binaryPairEntropy_inv_strictAnti h1_lo h1_hi h2_lo h2_hi (by rw [heq₁, heq₂]; exact hs)

end NumericalExperiments

/-! ### Non-Vacuous Joint-Hypothesis Witness for Theorem 1(i) -/

section LowEntanglementWitness

/-- **Non-vacuous joint-hypothesis witness for Theorem 1(i)** (`theorem_main_phase_transition`):
the symmetric two-qubit block-depolarizing channel `ℰ = 𝒩_{1/2}` on `Fin 4` satisfies all
hypotheses of part `(i)` at `s = Real.log 2 > 0`, with non-trivial finite baseline privacy
`0 < ε*(0) < ⊤` (`ε*(0) = 2 log 3`) and low-entanglement invariance `ε*(log 2) = ε*(0)`. -/
theorem exists_main_phase_transition_low_entanglement_witness :
    ∃ (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 4) (Fin 4)) (s : ℝ),
      0 < s ∧
      (∀ (φA φB : Fin 4 → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        let α := sortedEigvals KA hKA.1
        let β := sortedEigvals KB hKB.1
        s ≤ Real.log (dMax (muVec α β)) ∧ s ≤ Real.log (dMinOrth α β)) ∧
      (0 < optimalPrivacyBudget ℰA ℰB 0 ∧ optimalPrivacyBudget ℰA ℰB 0 < ⊤) ∧
      optimalPrivacyBudget ℰA ℰB s = optimalPrivacyBudget ℰA ℰB 0 := by
  let ℰ := blockDepolarizingChannel
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hs_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : ∀ (φA φB : Fin 4 → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰ φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰ φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰ φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰ φB)
      let α := sortedEigvals KA hKA.1
      let β := sortedEigvals KB hKB.1
      Real.log 2 ≤ Real.log (dMax (muVec α β)) ∧ Real.log 2 ≤ Real.log (dMinOrth α β) := by
    intro φA φB hφA hφB KA KB hKA hKB α β
    obtain ⟨a₁, b₁, _, _, _, _, _, heigA⟩ :=
      sortedEigvals_inducedObsA_blockDepolarizingChannel
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hφA
    obtain ⟨a₂, b₂, _, _, _, _, _, heigB⟩ :=
      sortedEigvals_inducedObsB_blockDepolarizingChannel
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hφB
    have hα : α = ![a₁, a₁, b₁, b₁] := heigA hKA.1
    have hβ : β = ![a₂, a₂, b₂, b₂] := heigB hKB.1
    rw [hα, hβ]
    refine ⟨?_, ?_⟩
    · have hdmax : 2 ≤ dMax (muVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂]) := by
        have hsub : ({0, 1} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun j ↦
              muVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] j =
                muVec ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] 0) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [muVec_def]⟩
        rw [dMax_def]
        exact le_trans (by decide) (Finset.card_le_card hsub)
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hdmax)
    · have hdmin : 2 ≤ dMinOrth ![a₁, a₁, b₁, b₁] ![a₂, a₂, b₂, b₂] := by
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun j ↦
              (![a₁, a₁, b₁, b₁] : Fin 4 → ℝ) j * (![a₂, a₂, b₂, b₂] : Fin 4 → ℝ) j =
                (![a₁, a₁, b₁, b₁] : Fin 4 → ℝ) (Fin.last 3) *
                  (![a₂, a₂, b₂, b₂] : Fin 4 → ℝ) (Fin.last 3)) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        rw [dMinOrth_def]
        exact le_trans (by decide) (Finset.card_le_card hsub)
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hdmin)
  have hlt_top : optimalPrivacyBudget ℰ ℰ 0 < ⊤ :=
    lt_of_le_of_lt
      (proposition_qldp_exp_1.1 0 (Real.log_nonneg (by norm_num)))
      (EReal.coe_lt_top _)
  have hne_top : optimalPrivacyRatio ℰ ℰ 0 ≠ ⊤ := by
    intro htop
    have hbud : optimalPrivacyBudget ℰ ℰ 0 = ⊤ := by
      simp [optimalPrivacyBudget_def, htop]
    exact (ne_of_lt hlt_top) hbud
  have hpos_bud : 0 < optimalPrivacyBudget ℰ ℰ 0 := by
    let φ0 : Fin 4 → ℂ := ![1, 0, 0, 0]
    have hφ0 : IsUnitVec φ0 := by
      rw [isUnitVec_iff]
      simp [φ0, Fin.sum_univ_four]
    have hdiagA : CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ0) =
        Matrix.diagonal ![((3 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ),
          ((1 / 8 : ℝ) : ℂ), ((3 / 8 : ℝ) : ℂ)] := by
      have h := inducedObsA_blockDepolarizingChannel
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hφ0
      dsimp only at h
      rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [φ0, Complex.normSq_one, Complex.normSq_zero] <;> norm_num
    have hdiagB : CStarMatrix.ofMatrix.symm (inducedObsB ℰ φ0) =
        Matrix.diagonal ![((3 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ),
          ((1 / 8 : ℝ) : ℂ), ((3 / 8 : ℝ) : ℂ)] :=
      hdiagA
    have henergy_single (p : Fin 4 × Fin 4) :
        privacyEnergy (inducedObsAB ℰ ℰ φ0 φ0) (Pi.single p (1 : ℂ)) =
          ((CStarMatrix.ofMatrix.symm (inducedObsAB ℰ ℰ φ0 φ0)) p p).re := by
      rw [privacyEnergy_def, CStarMatrix.trace_def]
      congr 1
      change (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState (Pi.single p (1 : ℂ))) *
        CStarMatrix.ofMatrix.symm (inducedObsAB ℰ ℰ φ0 φ0)).trace = _
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Fintype.sum_eq_single p]
      · rw [Fintype.sum_eq_single p]
        · simp [CStarMatrix.pureState_def]
        · intro r hr
          simp [CStarMatrix.pureState_def, Pi.single_eq_of_ne hr]
      · intro q hq
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [CStarMatrix.pureState_def, Pi.single_eq_of_ne hq]
    have hmax_ge : (9 / 64 : ℝ) ≤ jMax (inducedObsAB ℰ ℰ φ0 φ0) 0 := by
      have hunit : IsUnitVec (Pi.single ((0, 0) : Fin 4 × Fin 4) (1 : ℂ)) :=
        isUnitVec_single (0, 0)
      have hmem : Pi.single ((0, 0) : Fin 4 × Fin 4) (1 : ℂ) ∈
          entangledPureSet (Fin 4) (Fin 4) 0 :=
        ⟨hunit, IsUnitVec.entanglementEntropy_nonneg hunit⟩
      have hval : privacyEnergy (inducedObsAB ℰ ℰ φ0 φ0) (Pi.single (0, 0) (1 : ℂ)) = 9 / 64 := by
        rw [henergy_single, inducedObsAB_def, CStarMatrix.ofMatrix.symm_apply_apply,
          Matrix.kroneckerMap_apply, hdiagA, hdiagB]
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        norm_num
      rw [← hval, jMax_def]
      exact le_csSup (jMax_inducedObsAB_bddAbove ℰ ℰ hφ0 hφ0 0) ⟨_, hmem, rfl⟩
    have hmin_le : jMin (inducedObsAB ℰ ℰ φ0 φ0) 0 ≤ 1 / 64 := by
      have hunit : IsUnitVec (Pi.single ((1, 1) : Fin 4 × Fin 4) (1 : ℂ)) :=
        isUnitVec_single (1, 1)
      have hmem : Pi.single ((1, 1) : Fin 4 × Fin 4) (1 : ℂ) ∈
          entangledPureSet (Fin 4) (Fin 4) 0 :=
        ⟨hunit, IsUnitVec.entanglementEntropy_nonneg hunit⟩
      have hval : privacyEnergy (inducedObsAB ℰ ℰ φ0 φ0) (Pi.single (1, 1) (1 : ℂ)) = 1 / 64 := by
        rw [henergy_single, inducedObsAB_def, CStarMatrix.ofMatrix.symm_apply_apply,
          Matrix.kroneckerMap_apply, hdiagA, hdiagB]
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
      rw [← hval, jMin_def]
      exact csInf_le (jMin_inducedObsAB_bddBelow ℰ ℰ φ0 φ0 0) ⟨_, hmem, rfl⟩
    have hratio_ge : ENNReal.ofReal 9 ≤ optimalPrivacyRatio ℰ ℰ 0 := by
      calc ENNReal.ofReal 9
          = ENNReal.ofReal ((9 / 64) / (1 / 64)) := by norm_num
        _ = ENNReal.ofReal (9 / 64) / ENNReal.ofReal (1 / 64) :=
            ENNReal.ofReal_div_of_pos (by positivity)
        _ ≤ ENNReal.ofReal (jMax (inducedObsAB ℰ ℰ φ0 φ0) 0) /
              ENNReal.ofReal (jMin (inducedObsAB ℰ ℰ φ0 φ0) 0) :=
            ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hmax_ge)
              (ENNReal.ofReal_le_ofReal hmin_le)
        _ = privacyRatio ℰ ℰ 0 φ0 φ0 := (privacyRatio_def ℰ ℰ 0 φ0 φ0).symm
        _ ≤ optimalPrivacyRatio ℰ ℰ 0 := by
            rw [optimalPrivacyRatio_def]
            exact le_iSup₂ (f := fun (a : {v : Fin 4 → ℂ // IsUnitVec v})
              (b : {v : Fin 4 → ℂ // IsUnitVec v}) ↦ privacyRatio ℰ ℰ 0 a.1 b.1)
              ⟨φ0, hφ0⟩ ⟨φ0, hφ0⟩
    have h9_le : (9 : ℝ) ≤ (optimalPrivacyRatio ℰ ℰ 0).toReal := by
      have h := ENNReal.toReal_mono hne_top hratio_ge
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    simp only [optimalPrivacyBudget_def, hne_top, ite_false]
    change ((0 : ℝ) : EReal) < (Real.log (optimalPrivacyRatio ℰ ℰ 0).toReal : EReal)
    rw [EReal.coe_lt_coe_iff]
    exact Real.log_pos (by linarith)
  have heq : optimalPrivacyBudget ℰ ℰ (Real.log 2) = optimalPrivacyBudget ℰ ℰ 0 :=
    (theorem_main_phase_transition (M := 3) ℰ ℰ).1 (Real.log 2) hlow
  exact ⟨ℰ, ℰ, Real.log 2, hs_pos, hlow, ⟨hpos_bud, hlt_top⟩, heq⟩

end LowEntanglementWitness

/-! ### Non-Vacuous Joint-Hypothesis Witness for Theorem 1(ii-d) -/

section StrictDecreaseWitness

private lemma ofMatrix_symm_add_sd {n : Type*} (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A + B) = CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_smul_sd {n : Type*} (c : ℂ) (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (c • A) = c • CStarMatrix.ofMatrix.symm A :=
  rfl

private lemma ofMatrix_symm_mul_sd {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A * B) = CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_conjTranspose_sd {n : Type*} (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm A.conjTranspose = (CStarMatrix.ofMatrix.symm A)ᴴ :=
  rfl

private def depol2Kraus : Unit ⊕ (Fin 2 × Fin 2) → CStarMatrix (Fin 2) (Fin 2) ℂ
  | Sum.inl () => ((1 / Real.sqrt 2 : ℝ) : ℂ) • 1
  | Sum.inr (i, j) => ((1 / 2 : ℝ) : ℂ) • CStarMatrix.ofMatrix (Matrix.single i j 1)

private theorem depol2Kraus_sum_sq :
    ∑ k, (depol2Kraus k).conjTranspose * depol2Kraus k = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  have hsum : ∀ (s : Finset (Unit ⊕ (Fin 2 × Fin 2)))
      (f : Unit ⊕ (Fin 2 × Fin 2) → CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.ofMatrix.symm (∑ k ∈ s, f k) = ∑ k ∈ s, CStarMatrix.ofMatrix.symm (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [hsum]
  have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext a b
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, depol2Kraus,
    ofMatrix_symm_mul_sd, ofMatrix_symm_conjTranspose_sd, ofMatrix_symm_smul_sd,
    CStarMatrix.ofMatrix.symm_apply_apply, Complex.star_def, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  fin_cases a <;> fin_cases b <;> simp [hinv_sq, map_inv₀, map_ofNat] <;> norm_num

private def depol2Channel : QuantumInformation.QuantumChannel (Fin 2) (Fin 2) :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus depol2Kraus depol2Kraus_sum_sq

private theorem inducedObsA_depol2Channel {φ : Fin 2 → ℂ} (hφ : IsUnitVec φ) :
    CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φ) =
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec φ (star φ) + ((1 / 4 : ℝ) : ℂ) • 1 := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
  let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix X
  have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φ)).trace =
      CStarMatrix.trace (ρ * inducedObsA depol2Channel φ) := by
    rw [CStarMatrix.trace_def, ofMatrix_symm_mul_sd, CStarMatrix.ofMatrix.symm_apply_apply]
  have happly : depol2Channel.toCP ρ = depol2Channel ρ := rfl
  rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
    ofMatrix_symm_mul_sd, happly]
  have hsum : ∀ (s : Finset (Unit ⊕ (Fin 2 × Fin 2)))
      (f : Unit ⊕ (Fin 2 × Fin 2) → CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.ofMatrix.symm (∑ k ∈ s, f k) = ∑ k ∈ s, CStarMatrix.ofMatrix.symm (f k) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  have h_act : CStarMatrix.ofMatrix.symm (depol2Channel ρ) =
      ((1 / 2 : ℝ) : ℂ) • X + ((1 / 4 : ℝ) : ℂ) • (X.trace • 1) := by
    rw [depol2Channel, QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply, hsum]
    have hinv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    ext a b
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, depol2Kraus,
      ofMatrix_symm_mul_sd, ofMatrix_symm_conjTranspose_sd, ofMatrix_symm_smul_sd,
      CStarMatrix.ofMatrix.symm_apply_apply, Complex.star_def, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.trace, Matrix.diag, ρ]
    fin_cases a <;> fin_cases b <;>
      (simp [map_inv₀, map_ofNat, Complex.conj_ofReal]; ring_nf; rw [hinv_sq]; ring)
  have htr_pure : (Matrix.vecMulVec φ (star φ)).trace = 1 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fin.sum_univ_two] using
      hφ.sum_mul_star_eq_one
  have hpure : CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ) =
      Matrix.vecMulVec φ (star φ) := rfl
  rw [h_act, hpure]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.one_mul, Matrix.mul_one, htr_pure, smul_eq_mul]
  ring

private theorem sortedEigvals_inducedObsA_depol2Channel {φ : Fin 2 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depol2Channel φ)).1 =
      ![3 / 4, 1 / 4] := by
  let U_mat : Matrix (Fin 2) (Fin 2) ℂ := !![star (φ 0), star (φ 1); -(φ 1), φ 0]
  have hsum : (starRingEnd ℂ) (φ 0) * φ 0 + (starRingEnd ℂ) (φ 1) * φ 1 = 1 := by
    have h1 := hφ.sum_mul_star_eq_one
    rw [Fin.sum_univ_two, Complex.star_def] at h1
    linear_combination h1
  have hU_unit : U_mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, RCLike.star_def, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.star_apply, Fin.sum_univ_two, RingHomCompTriple.comp_apply, RingHom.id_apply,
        map_neg, mul_neg, neg_mul, neg_neg, zero_ne_one, one_ne_zero, ↓reduceIte, U_mat]
    · exact hsum
    · ring
    · ring
    · linear_combination hsum
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨U_mat, hU_unit⟩
  have hUU : U.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hU_proj : U.1 * Matrix.vecMulVec φ (star φ) * U.1ᴴ = Matrix.diagonal ![1, 0] := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, U_mat]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, RCLike.star_def, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Pi.star_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, star_neg, mul_neg, neg_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, zero_ne_one, one_ne_zero, ↓reduceIte]
    · calc ((starRingEnd ℂ) (φ 0) * (φ 0 * (starRingEnd ℂ) (φ 0)) +
            (starRingEnd ℂ) (φ 1) * (φ 1 * (starRingEnd ℂ) (φ 0))) * φ 0 +
            ((starRingEnd ℂ) (φ 0) * (φ 0 * (starRingEnd ℂ) (φ 1)) +
            (starRingEnd ℂ) (φ 1) * (φ 1 * (starRingEnd ℂ) (φ 1))) * φ 1
          = ((starRingEnd ℂ) (φ 0) * φ 0 + (starRingEnd ℂ) (φ 1) * φ 1) ^ 2 := by ring
        _ = 1 := by rw [hsum, one_pow]
    · ring
    · ring
    · ring
  have hconj :
      U.1 * CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φ) * U.1ᴴ =
        Matrix.diagonal fun j : Fin 2 ↦ (((![3 / 4, 1 / 4] : Fin 2 → ℝ) j : ℝ) : ℂ) := by
    rw [inducedObsA_depol2Channel hφ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hU_proj, hUU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; norm_num
  have hanti : Antitone (![3 / 4, 1 / 4] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hKA_herm := (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depol2Channel φ)).1
  rw [← sortedEigvals_mul_mul_conjTranspose hKA_herm U]
  convert sortedEigvals_diagonal_of_antitone hanti using 2

private theorem sortedEigvals_inducedObsB_depol2Channel {φ : Fin 2 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB depol2Channel φ))
      (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depol2Channel φ)).1 =
      ![3 / 4, 1 / 4] :=
  sortedEigvals_inducedObsA_depol2Channel hφ

/-- **Non-vacuous joint-hypothesis witness for Theorem 1(ii-d)** (`theorem_main_phase_transition`):
the qubit depolarizing channel `depol2Channel(X) = (1 / 2) X + (1 / 4) Tr(X) I_2` on `Fin 2`
satisfies all hypotheses of part `(ii-d)` uniformly across every unit probe `(φA, φB)` at
`s₁ = 0 < s₂ = Real.log 2 ≤ Real.log 2`:
1. `0 < 1 / 16 ≤ jMin (inducedObsAB ℰ ℰ φA φB) 0`;
2. `dMax μ = 1`, so `Real.log (dMax μ) = 0 < Real.log 2`;
3. instantiating `theorem_main_phase_transition` yields both
   `optimalPrivacyBudget ℰ ℰ (Real.log 2) < optimalPrivacyBudget ℰ ℰ 0` and the certified
   privacy budget sandwich
   `optimalPrivacyBudget ℰ ℰ (Real.log 2) ≤ certifiedPrivacyBudget ℰ ℰ (Real.log 2) <`
   `optimalPrivacyBudget ℰ ℰ 0`.

Note: `blockDepolarizingChannel (1 / 2)` attains `dMax μ = 4` at balanced block-weight probes
(`|φ₀|² + |φ₃|² = 1 / 2`), so Theorem 1(ii-d)'s uniform hypothesis `log (dMax μ) < s₂` does
not hold on `(log 2, log 4]` for `blockDepolarizingChannel (1 / 2)`; the qubit depolarizing
channel `depol2Channel` satisfies `dMax μ = 1` for every unit probe. -/
theorem exists_main_phase_transition_strict_decrease_witness :
    ∃ (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 2) (Fin 2)),
      (0 : ℝ) < Real.log 2 ∧
      Real.log 2 ≤ Real.log ((1 : ℕ) + 1 : ℝ) ∧
      (∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
        0 < jMin (inducedObsAB ℰA ℰB φA φB) 0) ∧
      (∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) <
          Real.log 2) ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) < optimalPrivacyBudget ℰA ℰB 0 ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) ≤ certifiedPrivacyBudget ℰA ℰB (Real.log 2) ∧
      certifiedPrivacyBudget ℰA ℰB (Real.log 2) < optimalPrivacyBudget ℰA ℰB 0 := by
  have hs_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs_hi : Real.log 2 ≤ Real.log ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hjmin_pos : ∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
      0 < jMin (inducedObsAB depol2Channel depol2Channel φA φB) 0 := by
    intro φA φB hφA hφB
    have hlow := ((theorem_min_product depol2Channel depol2Channel hφA hφB).1 0
      (Real.log_nonneg (by exact_mod_cast one_le_dMin _))).2
    rw [sortedEigvals_inducedObsA_depol2Channel hφA,
      sortedEigvals_inducedObsB_depol2Channel hφB] at hlow
    have hμt1 : muTildeVec (![3 / 4, 1 / 4] : Fin 2 → ℝ) (![3 / 4, 1 / 4] : Fin 2 → ℝ)
        (Fin.last 1) = 1 / 16 := by
      simp [muTildeVec_def]; norm_num
    rw [hμt1] at hlow
    linarith
  have hdmax_lt : ∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB depol2Channel φB)
      have hKA : KA.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depol2Channel φA)
      have hKB : KB.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depol2Channel φB)
      Real.log (dMax (muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1))) < Real.log 2 := by
    intro φA φB hφA hφB KA KB hKA hKB
    rw [sortedEigvals_inducedObsA_depol2Channel hφA,
      sortedEigvals_inducedObsB_depol2Channel hφB]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦
        muVec (![3 / 4, 1 / 4] : Fin 2 → ℝ) (![3 / 4, 1 / 4] : Fin 2 → ℝ) j =
        muVec (![3 / 4, 1 / 4] : Fin 2 → ℝ) (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0) = {0} := by
      ext j; fin_cases j <;> simp [muVec_def]; norm_num
    rw [dMax_def, hfilt]
    simp [hs_pos]
  have hmain := theorem_main_phase_transition (M := 1) depol2Channel depol2Channel
  have hdec : optimalPrivacyBudget depol2Channel depol2Channel (Real.log 2) <
      optimalPrivacyBudget depol2Channel depol2Channel 0 :=
    hmain.2.2.2.2.2.1 hs_pos (by simpa using hs_hi) hjmin_pos hdmax_lt
  have hjminRel_pos : ∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA depol2Channel φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB depol2Channel φB)
      have hKA : KA.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depol2Channel φA)
      have hKB : KB.PosSemidef :=
        CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg depol2Channel φB)
      0 < jMinRelaxed
        (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) (Real.log 2) := by
    intro φA φB hφA hφB KA KB hKA hKB
    have h0 := (theorem_min_product depol2Channel depol2Channel hφA hφB).1 0
      (Real.log_nonneg (by exact_mod_cast one_le_dMin _))
    have hz := jMin_inducedObsAB_zero_eq depol2Channel depol2Channel hφA hφB
    dsimp only at hz
    have hpos0 :
        0 < jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) 0 := by
      rw [h0.1, ← hz]
      exact hjmin_pos φA φB hφA hφB
    exact lt_of_lt_of_le hpos0 (jMinRelaxed_mono _ hs_pos.le (by simpa using hs_hi))
  have hsand : optimalPrivacyBudget depol2Channel depol2Channel (Real.log 2) ≤
        certifiedPrivacyBudget depol2Channel depol2Channel (Real.log 2) ∧
      certifiedPrivacyBudget depol2Channel depol2Channel (Real.log 2) <
        optimalPrivacyBudget depol2Channel depol2Channel 0 :=
    hmain.2.2.2.2.2.2.2.2.2.2.2.2 (by simpa using hs_hi) hjminRel_pos
      (fun φA φB hφA hφB ↦ Or.inl (hdmax_lt φA φB hφA hφB))
  exact ⟨depol2Channel, depol2Channel, hs_pos, hs_hi, hjmin_pos, hdmax_lt,
    hdec, hsand.1, hsand.2⟩

end StrictDecreaseWitness

/-! ### Strict Relaxation-Gap Witness at Maximal Entanglement (`main.tex:533-541`) -/

section Counterexamples

private lemma ofMatrix_symm_add {n : Type*} (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A + B) = CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_mul {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A * B) = CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_conjTranspose {n : Type*} (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm A.conjTranspose = (CStarMatrix.ofMatrix.symm A)ᴴ :=
  rfl

/-- **Witness of the strict relaxation gap at $s = \log N$** (`Section 3.3`, `main.tex:533-541`,
`arXiv:2601.19126v2`): for $N = 2$ and the genuine CPTP bit-flip quantum channel
$\mathcal{E}(\rho) = K_0 \rho K_0^\dagger + K_1 \rho K_1^\dagger$ with
$K_0 = \sqrt{2/3}\, I_2$ and $K_1 = \sqrt{1/3}\, \sigma_x$ evaluated on
$\phi_a = \phi_b = |0\rangle$, the induced observables have sorted eigenvalues
$\alpha = \beta = (2/3, 1/3)$, witnessing the strict relaxation gap
$\widetilde{J}_{\min}(\mathcal{K}_\phi, \log 2) = 1/6 < 2/9 = J_{\min}(\mathcal{K}_\phi, \log 2)$
documented in `main.tex:533-541` (which an earlier preprint draft had conjectured to be an
equality, now resolved in `arXiv:2601.19126v2`). -/
theorem thm5_iii_counterexample :
    ∃ (ℰ : QuantumInformation.QuantumChannel (Fin 2) (Fin 2)) (φ : Fin 2 → ℂ),
      IsUnitVec φ ∧
      let K := CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ)
      have hK : K.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰ φ)
      let α := sortedEigvals K hK.1
      jMin (inducedObsAB ℰ ℰ φ φ) (Real.log 2) = 2 / 9 ∧
      jMinRelaxed (muTildeVec α α) (Real.log 2) = 1 / 6 ∧
      jMinRelaxed (muTildeVec α α) (Real.log 2) ≠ jMin (inducedObsAB ℰ ℰ φ φ) (Real.log 2) := by
  let s23 : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ)
  let s13 : ℂ := ((Real.sqrt (1 / 3) : ℝ) : ℂ)
  have hs23_star : (starRingEnd ℂ) s23 = s23 := Complex.conj_ofReal _
  have hs13_star : (starRingEnd ℂ) s13 = s13 := Complex.conj_ofReal _
  let K_op : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ
    | 0 => CStarMatrix.ofMatrix !![s23, 0; 0, s23]
    | 1 => CStarMatrix.ofMatrix !![0, s13; s13, 0]
  have hsq1 : s23 * s23 = (((2 / 3 : ℝ) : ℂ)) := by
    dsimp only [s23]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hsq2 : s13 * s13 = (((1 / 3 : ℝ) : ℂ)) := by
    dsimp only [s13]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hK_sum : ∑ i : Fin 2, (K_op i).conjTranspose * K_op i = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [Fin.sum_univ_two, K_op, ofMatrix_symm_add, ofMatrix_symm_mul,
      ofMatrix_symm_conjTranspose, CStarMatrix.ofMatrix.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs23_star, hs13_star, hsq1, hsq2] <;>
      norm_num
  let ℰ := QuantumInformation.QuantumChannel.ofSchrodingerKraus K_op hK_sum
  let φ : Fin 2 → ℂ := ![1, 0]
  have hφ : IsUnitVec φ := by rw [isUnitVec_iff]; simp [φ, Fin.sum_univ_two]
  have hK_diag : CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ) =
      Matrix.diagonal ![((2 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
    let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix X
    have htr_L :
        (X * CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ)).trace =
          CStarMatrix.trace (ρ * inducedObsA ℰ φ) := by
      rw [CStarMatrix.trace_def, ofMatrix_symm_mul, CStarMatrix.ofMatrix.symm_apply_apply]
    have happly : ℰ.toCP ρ = ℰ ρ := rfl
    rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
      ofMatrix_symm_mul, happly]
    let K0 : Matrix (Fin 2) (Fin 2) ℂ := !![s23, 0; 0, s23]
    let K1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, s13; s13, 0]
    let P : Matrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ)
    have hdual : K0ᴴ * P * K0 + K1ᴴ * P * K1 =
        Matrix.diagonal ![((2 / 3 : ℝ) : ℂ), ((1 / 3 : ℝ) : ℂ)] := by
      have hpure : ∀ i j : Fin 2, P i j = φ i * star (φ j) := fun _ _ ↦ rfl
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [K0, K1, hpure, φ, Matrix.mul_apply, Fin.sum_univ_two,
        hs23_star, hs13_star, hsq1, hsq2]
    have h_act : CStarMatrix.ofMatrix.symm (ℰ ρ) = K0 * X * K0ᴴ + K1 * X * K1ᴴ := by
      simp only [ℰ, ρ, QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply,
        Fin.sum_univ_two, K_op, ofMatrix_symm_add, ofMatrix_symm_mul,
        ofMatrix_symm_conjTranspose, CStarMatrix.ofMatrix.symm_apply_apply]
      rfl
    rw [h_act, ← hdual]
    calc ((K0 * X * K0ᴴ + K1 * X * K1ᴴ) * P).trace
        = (K0 * (X * (K0ᴴ * P))).trace + (K1 * (X * (K1ᴴ * P))).trace := by
          simp only [add_mul, Matrix.trace_add, Matrix.mul_assoc]
      _ = (X * (K0ᴴ * P) * K0).trace + (X * (K1ᴴ * P) * K1).trace := by
          rw [Matrix.trace_mul_comm K0, Matrix.trace_mul_comm K1]
      _ = (X * (K0ᴴ * P * K0 + K1ᴴ * P * K1)).trace := by
          simp only [mul_add, Matrix.trace_add, Matrix.mul_assoc]
  refine ⟨ℰ, φ, hφ, ?_⟩
  intro K hK α
  have hα_eq : α = ![2 / 3, 1 / 3] := by
    have hanti : Antitone (![2 / 3, 1 / 3] : Fin 2 → ℝ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
    have hK_diag' :
        K = Matrix.diagonal fun i : Fin 2 ↦ (((![2 / 3, 1 / 3] : Fin 2 → ℝ) i : ℝ) : ℂ) := by
      rw [show K = CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ) from rfl, hK_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdiag := sortedEigvals_diagonal_of_antitone hanti
    dsimp only [α]
    convert hdiag using 2
  have hKB_eq : CStarMatrix.ofMatrix.symm (inducedObsB ℰ φ) = K := rfl
  have hμt_eq : muTildeVec α α = ![2 / 9, 1 / 9] := by
    rw [hα_eq]; ext j; fin_cases j <;> simp [muTildeVec_def] <;> norm_num
  have h_jmin : jMin (inducedObsAB ℰ ℰ φ φ) (Real.log 2) = 2 / 9 := by
    have h3 := (theorem_min_product ℰ ℰ hφ hφ).2.2.2
    have hlog2 : Real.log (((1 : ℕ) : ℝ) + 1) = Real.log 2 := by norm_num
    rw [hlog2] at h3
    rw [h3]
    change (∑ j : Fin 2, α j * α (Fin.rev j)) / (((1 : ℕ) : ℝ) + 1) = 2 / 9
    rw [hα_eq, Fin.sum_univ_two]
    norm_num
  have h_rel : jMinRelaxed (muTildeVec α α) (Real.log 2) = 1 / 6 := by
    rw [hμt_eq, jMinRelaxed_def]
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ?_
      · rintro _ ⟨l, hl0, _, _, rfl⟩
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (by fin_cases j <;> norm_num) (hl0 j)
      · refine ⟨![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num,
          by simp; norm_num, ?_, by simp; norm_num⟩
        have hu : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) = fun _ ↦ ((1 + 1 : ℕ) : ℝ)⁻¹ := by
          ext j; fin_cases j <;> norm_num
        rw [hu, shannonEntropyVec_uniform (Nat.succ_pos 1)]
        norm_num
    · refine le_csInf ⟨1 / 6, ⟨![1 / 2, 1 / 2], fun j ↦ by fin_cases j <;> norm_num,
          by simp; norm_num, ?_, by simp; norm_num⟩⟩ ?_
      · have hu : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) = fun _ ↦ ((1 + 1 : ℕ) : ℝ)⁻¹ := by
          ext j; fin_cases j <;> norm_num
        rw [hu, shannonEntropyVec_uniform (Nat.succ_pos 1)]
        norm_num
      · rintro _ ⟨l, hl0, hl1, hent, rfl⟩
        have hl_half := eq_unif_of_log_le_shannonEntropyVec (M := 1) hl0 hl1
          (by norm_num at hent ⊢; exact hent)
        simp [hl_half, Fin.sum_univ_two]
        norm_num
  exact ⟨h_jmin, h_rel, by rw [h_jmin, h_rel]; norm_num⟩

end Counterexamples

end Papers.arxiv_2601_19126
