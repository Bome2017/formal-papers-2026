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

public import Papers.arxiv_2601_19126.MainPhaseTransition

/-!
# Counterexamples for Theorem 1 and Theorem 5(ii) (`arXiv:2601.19126v2`)

Formal counterexamples documenting:
1. The probe-wise and global low-entanglement threshold discrepancy in Theorem 1(i)
   (`main.tex:494-506, 548-566`, Section 3.3), resolved in `theorem_main_phase_transition` by
   replacing $d_{\min}$ (`main.tex:494-499`) with `dMinOrth`, via `thm1_i_dmin_counterexample` and
   `thm1_i_global_dmin_counterexample`.
2. The necessity of finite baseline leakage (`∀ φA φB, 0 < jMin ... 0`) for strict decrease in
   Theorem 1(ii) (`main.tex:568-620`, Section 3.3), via `thm1_ii_id_counterexample`.
3. Refutation of the literal positive-exponent Gibbs formula
   ($\exp(+\widetilde{\gamma}\widetilde{\mu}_j) / \widetilde{Z}(\widetilde{\gamma})$ with
   $\widetilde{Z}(\widetilde{\gamma}) = \sum_k \exp(-\widetilde{\gamma}\widetilde{\mu}_k)$) from an
   earlier preprint draft, resolved in `arXiv:2601.19126v2` (`main.tex:510-523`, Section 3.3) via
   the negative-exponent formula formalized in `theorem_min_product`, via
   `thm5_ii_sign_counterexample`.

## Formalization Notes

See `Papers/arxiv_2601_19126/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2601_19126

/-! ### Theorem 1(i) `d_min` Threshold Counterexamples

See `Papers/arxiv_2601_19126/README.md` (`## Formalization Notes`, item 1; `main.tex:494-506,
548-566`, Section 3.3, `arXiv:2601.19126v2`). -/

section Thm1DminCounterexample

private lemma ofMatrix_symm_add_ce {n : Type*} (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A + B) = CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_mul_ce {n : Type*} [Fintype n] (A B : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (A * B) = CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B :=
  rfl

private lemma ofMatrix_symm_conjTranspose_ce {n : Type*} (A : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm A.conjTranspose = (CStarMatrix.ofMatrix.symm A)ᴴ :=
  rfl

private lemma negMulLog_le_affine {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Real.negMulLog x ≤ a - (1 + Real.log a) * x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [ha.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ha hxpos)
    rw [Real.log_div ha.ne' hxpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have hdiv : x * (a / x - 1) = a - x := by field_simp [hxpos.ne']
    rw [hdiv] at hmul
    rw [Real.negMulLog_def]
    dsimp only
    linarith

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : Real.log (1 / 2 : ℝ) < 1 / 2 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

private lemma thm1_dmin_diag_privacyEnergy_eq (ψ : Fin 3 × Fin 3 → ℂ) :
    privacyEnergy
      (CStarMatrix.ofMatrix
        ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
          (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]))) ψ =
      (1 / 4 : ℝ) * ((reducedRight ψ 0 0).re + (reducedRight ψ 1 1).re) +
        (1 / 8 : ℝ) * (reducedRight ψ 2 2).re := by
  rw [privacyEnergy_def, CStarMatrix.trace_def]
  have hterm (p : Fin 3 × Fin 3) :
      ((CStarMatrix.ofMatrix.symm
          (CStarMatrix.pureState ψ *
            CStarMatrix.ofMatrix
              ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
                (Matrix.diagonal
                  ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)])))) p p).re =
        Complex.normSq (ψ p) * (if p.2 = 2 then (1 / 8 : ℝ) else (1 / 4 : ℝ)) := by
    change (∑ q : Fin 3 × Fin 3, (ψ p * star (ψ q)) *
      ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
        (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)])) q p).re = _
    rw [Fintype.sum_eq_single p]
    · rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.kroneckerMap_apply, Complex.mul_conj] <;> norm_num
    · intro q hq
      have hne : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
        by_contra h
        push Not at h
        exact hq (Prod.ext h.1 h.2)
      rcases hne with h | h <;> simp [Matrix.kroneckerMap_apply, h]
  have htr_eq :
      (CStarMatrix.ofMatrix.symm
        (CStarMatrix.pureState ψ *
          CStarMatrix.ofMatrix
            ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
              (Matrix.diagonal
                ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)])))).trace.re =
        ∑ p : Fin 3 × Fin 3,
          Complex.normSq (ψ p) * (if p.2 = 2 then (1 / 8 : ℝ) else (1 / 4 : ℝ)) := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p
  rw [htr_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, reducedRight_apply]
  have hdiag (j : Fin 3) :
      (ψ (0, j) * star (ψ (0, j)) + ψ (1, j) * star (ψ (1, j)) +
        ψ (2, j) * star (ψ (2, j))).re =
        Complex.normSq (ψ (0, j)) + Complex.normSq (ψ (1, j)) + Complex.normSq (ψ (2, j)) := by
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hdiag 0, hdiag 1, hdiag 2]
  simp
  ring

private lemma max_eigval_reducedRight_lt_seven_eighths
    {ψ : Fin 3 × Fin 3 → ℂ} (hψ : ψ ∈ entangledPureSet (Fin 3) (Fin 3) (Real.log 2)) :
    sortedEigvals (reducedRight ψ) hψ.1.isDensityMatrix_reducedRight.posSemidef.1 0 < 7 / 8 := by
  let ρB := reducedRight ψ
  have hρB_dm : ρB.IsDensityMatrix := hψ.1.isDensityMatrix_reducedRight
  have hρB_herm : ρB.IsHermitian := hρB_dm.posSemidef.1
  let lam : Fin 3 → ℝ := sortedEigvals ρB hρB_herm
  have hlam0 : ∀ k : Fin 3, 0 ≤ lam k := sortedEigvals_nonneg_of_posSemidef hρB_dm.posSemidef
  have hlam_sum : lam 0 + lam 1 + lam 2 = 1 := by
    have htr : ρB.trace.re = 1 := by rw [hρB_dm.trace, Complex.one_re]
    rw [hρB_herm.trace_eq_sum_eigenvalues, Complex.re_sum] at htr
    have hlist : List.ofFn lam = List.ofFn hρB_herm.eigenvalues₀ := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [lam, sortedEigvals_def]
    have hsum1 : ∑ j : Fin 3, lam j =
        ∑ i : Fin (Fintype.card (Fin 3)), hρB_herm.eigenvalues₀ i := by
      rw [← List.sum_ofFn, hlist, List.sum_ofFn]
    have hsum2 : ∑ i : Fin (Fintype.card (Fin 3)), hρB_herm.eigenvalues₀ i =
        ∑ i : Fin 3, ((hρB_herm.eigenvalues i : ℝ) : ℂ).re := by
      simp only [Matrix.IsHermitian.eigenvalues, Complex.ofReal_re]
      exact (Equiv.sum_comp _ hρB_herm.eigenvalues₀).symm
    have hsum3 : ∑ j : Fin 3, lam j = 1 := (hsum1.trans hsum2).trans htr
    simpa [Fin.sum_univ_three] using hsum3
  by_contra hge
  push Not at hge
  have hS_eq : entanglementEntropy ψ =
      Real.negMulLog (lam 0) + Real.negMulLog (lam 1) + Real.negMulLog (lam 2) := by
    rw [entanglementEntropy_eq_reducedRight, hρB_herm.vonNeumannEntropy_eq_sum_negMulLog]
    have hlist : List.ofFn (fun j : Fin 3 ↦ Real.negMulLog (lam j)) =
        List.ofFn (fun i ↦ Real.negMulLog (hρB_herm.eigenvalues₀ i)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [lam, sortedEigvals_def]
    have h1 : ∑ j : Fin 3, Real.negMulLog (lam j) =
        ∑ i : Fin (Fintype.card (Fin 3)), Real.negMulLog (hρB_herm.eigenvalues₀ i) := by
      rw [← List.sum_ofFn, hlist, List.sum_ofFn]
    have h2 : ∑ i : Fin (Fintype.card (Fin 3)), Real.negMulLog (hρB_herm.eigenvalues₀ i) =
        ∑ i : Fin 3, Real.negMulLog (hρB_herm.eigenvalues i) := by
      simp only [Matrix.IsHermitian.eigenvalues]
      exact (Equiv.sum_comp _ (fun x ↦ Real.negMulLog (hρB_herm.eigenvalues₀ x))).symm
    rw [← h2, ← h1, Fin.sum_univ_three]
  have hb0 : Real.negMulLog (lam 0) ≤ 1 - lam 0 := by
    simpa using negMulLog_le_affine (hlam0 0) zero_lt_one
  have hb1 : Real.negMulLog (lam 1) ≤ 1 / 16 - (1 + Real.log (1 / 16)) * lam 1 :=
    negMulLog_le_affine (hlam0 1) (by positivity)
  have hb2 : Real.negMulLog (lam 2) ≤ 1 / 16 - (1 + Real.log (1 / 16)) * lam 2 :=
    negMulLog_le_affine (hlam0 2) (by positivity)
  have hlog16 : Real.log (1 / 16 : ℝ) = -(4 * Real.log 2) := by
    have heq : (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ := by norm_num
    rw [heq, Real.log_inv, Real.log_pow]
    norm_num
  rw [hlog16] at hb1 hb2
  have hS_le : entanglementEntropy ψ ≤ 1 / 8 + (1 / 2) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum12 : lam 1 + lam 2 ≤ 1 / 8 := by linarith
    calc entanglementEntropy ψ
        = Real.negMulLog (lam 0) + Real.negMulLog (lam 1) + Real.negMulLog (lam 2) := hS_eq
      _ ≤ (1 - lam 0) + (1 / 16 - (1 - 4 * Real.log 2) * lam 1) +
            (1 / 16 - (1 - 4 * Real.log 2) * lam 2) := by linarith [hb0, hb1, hb2]
      _ = 1 / 8 + 4 * Real.log 2 * (lam 1 + lam 2) := by linarith [hlam_sum]
      _ ≤ 1 / 8 + 4 * Real.log 2 * (1 / 8) := by gcongr
      _ = 1 / 8 + (1 / 2) * Real.log 2 := by ring
  linarith [hψ.2, half_lt_log_two]

private lemma thm1_dmin_jMin_log2_ge :
    (9 / 64 : ℝ) ≤
      jMin
        (CStarMatrix.ofMatrix
          ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
            (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)])))
        (Real.log 2) := by
  rw [jMin_def]
  have hlog3 : Real.log 2 ≤ Real.log ((3 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  refine le_csInf ((nonempty_entangledPureSet_fin (by decide : 0 < 3) hlog3).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  let ρB := reducedRight ψ
  have hρB_dm : ρB.IsDensityMatrix := hψ.1.isDensityMatrix_reducedRight
  have hq_sum : (ρB 0 0).re + (ρB 1 1).re + (ρB 2 2).re = 1 := by
    have htr : ρB.trace.re = 1 := by rw [hρB_dm.trace, Complex.one_re]
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum, Fin.sum_univ_three] using htr
  let e2 : Fin 3 → ℂ := Pi.single 2 1
  have he2 : IsUnitVec e2 := isUnitVec_single 2
  have hq2_le_lam0 : (ρB 2 2).re ≤ sortedEigvals ρB hρB_dm.posSemidef.1 0 := by
    have hray := re_star_dotProduct_mulVec_le_sortedEigvals_zero hρB_dm.posSemidef he2
    have hdot : (star e2 ⬝ᵥ ρB.mulVec e2).re = (ρB 2 2).re := by
      simp [e2, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    linarith
  have hq2_lt : (ρB 2 2).re < 7 / 8 :=
    hq2_le_lam0.trans_lt (max_eigval_reducedRight_lt_seven_eighths hψ)
  rw [thm1_dmin_diag_privacyEnergy_eq]
  change (1 / 4 : ℝ) * ((ρB 0 0).re + (ρB 1 1).re) + (1 / 8 : ℝ) * (ρB 2 2).re ≥ 9 / 64
  linarith

/-- **Counterexample to the Theorem 1(i) `d_min` threshold claim** (`main.tex:494-506, 548-566`,
Section 3.3, `arXiv:2601.19126v2`; `Papers/arxiv_2601_19126/README.md`, `## Formalization Notes`,
item 1; $d_{\min}$ in `main.tex:494-499` is resolved in `theorem_main_phase_transition` by
`dMinOrth`): for $N = 3$ and genuine CPTP channels $\mathcal{E}_A, \mathcal{E}_B$ on
$\mathbb{C}^3$ whose induced observables at $\phi_A = \phi_B = |0\rangle$ have sorted eigenvalues
$\alpha = (1/2, 1/2, 1/2)$ and $\beta = (1/2, 1/2, 1/4)$, one has $d_{\max}(\mu) = 2$ and
$d_{\min}(\widetilde{\mu}) = 3$, so
$s = \log 2 \le \min\{\log d_{\max}(\mu), \log d_{\min}(\widetilde{\mu})\}$ and
$d_{\min}^{\mathrm{orth}}(\alpha, \beta) = 1 < d_{\min}(\widetilde{\mu})$, yet
$J_{\min}(\mathcal{K}_\phi, 0) = 1/8 < 9/64 \le J_{\min}(\mathcal{K}_\phi, \log 2)$. -/
theorem thm1_i_dmin_counterexample :
    ∃ (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 3) (Fin 3))
      (φA φB : Fin 3 → ℂ),
      IsUnitVec φA ∧ IsUnitVec φB ∧
      let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
      let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
      have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
      have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
      let α := sortedEigvals KA hKA.1
      let β := sortedEigvals KB hKB.1
      Real.log 2 ≤ min (Real.log (dMax (muVec α β))) (Real.log (dMin (muTildeVec α β))) ∧
      dMinOrth α β = 1 ∧
      dMinOrth α β < dMin (muTildeVec α β) ∧
      jMin (inducedObsAB ℰA ℰB φA φB) 0 < jMin (inducedObsAB ℰA ℰB φA φB) (Real.log 2) := by
  let s12 : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ)
  let s34 : ℂ := ((Real.sqrt (3 / 4) : ℝ) : ℂ)
  have hs12_star : (starRingEnd ℂ) s12 = s12 := Complex.conj_ofReal _
  have hs34_star : (starRingEnd ℂ) s34 = s34 := Complex.conj_ofReal _
  have hsq12 : s12 * s12 = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [s12]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsq34 : s34 * s34 = ((3 / 4 : ℝ) : ℂ) := by
    dsimp only [s34]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)
  let KA_op : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ
    | 0 => CStarMatrix.ofMatrix !![s12, 0, 0; 0, s12, 0; 0, 0, s12]
    | 1 => CStarMatrix.ofMatrix !![0, s12, 0; s12, 0, 0; 0, 0, 0]
    | 2 => CStarMatrix.ofMatrix !![0, 0, s12; 0, 0, 0; 0, 0, 0]
  have hKA_sum : ∑ i : Fin 3, (KA_op i).conjTranspose * KA_op i = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [Fin.sum_univ_three, KA_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
      ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hs12_star, hsq12] <;> norm_num
  let KB_op : Fin 3 → CStarMatrix (Fin 3) (Fin 3) ℂ
    | 0 => CStarMatrix.ofMatrix !![s12, 0, 0; 0, s12, 0; 0, 0, s34]
    | 1 => CStarMatrix.ofMatrix !![0, s12, 0; s12, 0, 0; 0, 0, 0]
    | 2 => CStarMatrix.ofMatrix !![0, 0, 1 / 2; 0, 0, 0; 0, 0, 0]
  have hKB_sum : ∑ i : Fin 3, (KB_op i).conjTranspose * KB_op i = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [Fin.sum_univ_three, KB_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
      ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hs12_star, hs34_star, hsq12, hsq34,
        Complex.conj_ofNat] <;> norm_num
  let ℰA := QuantumInformation.QuantumChannel.ofSchrodingerKraus KA_op hKA_sum
  let ℰB := QuantumInformation.QuantumChannel.ofSchrodingerKraus KB_op hKB_sum
  let φ0 : Fin 3 → ℂ := ![1, 0, 0]
  have hφ0 : IsUnitVec φ0 := by rw [isUnitVec_iff]; simp [φ0, Fin.sum_univ_three]
  have hKA_diag : CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
    let ρ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix X
    have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0)).trace =
        CStarMatrix.trace (ρ * inducedObsA ℰA φ0) := by
      rw [CStarMatrix.trace_def, ofMatrix_symm_mul_ce, CStarMatrix.ofMatrix.symm_apply_apply]
    have happly : ℰA.toCP ρ = ℰA ρ := rfl
    rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
      ofMatrix_symm_mul_ce, happly]
    let A0 : Matrix (Fin 3) (Fin 3) ℂ := !![s12, 0, 0; 0, s12, 0; 0, 0, s12]
    let A1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, s12, 0; s12, 0, 0; 0, 0, 0]
    let A2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, s12; 0, 0, 0; 0, 0, 0]
    let P : Matrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ0)
    have hdual : A0ᴴ * P * A0 + A1ᴴ * P * A1 + A2ᴴ * P * A2 =
        Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      have hpure : ∀ i j : Fin 3, P i j = φ0 i * star (φ0 j) := fun _ _ ↦ rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A0, A1, A2, hpure, φ0, Matrix.mul_apply, Fin.sum_univ_three, hs12_star, hsq12]
    have h_act : CStarMatrix.ofMatrix.symm (ℰA ρ) =
        A0 * X * A0ᴴ + A1 * X * A1ᴴ + A2 * X * A2ᴴ := by
      simp only [ℰA, ρ, QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply,
        Fin.sum_univ_three, KA_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
        ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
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
  have hKB_diag : CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)] := by
    refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
    let ρ : CStarMatrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix X
    have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0)).trace =
        CStarMatrix.trace (ρ * inducedObsB ℰB φ0) := by
      rw [CStarMatrix.trace_def, ofMatrix_symm_mul_ce, CStarMatrix.ofMatrix.symm_apply_apply]
    have happly : ℰB.toCP ρ = ℰB ρ := rfl
    rw [htr_L, inducedObsB_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
      ofMatrix_symm_mul_ce, happly]
    let B0 : Matrix (Fin 3) (Fin 3) ℂ := !![s12, 0, 0; 0, s12, 0; 0, 0, s34]
    let B1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, s12, 0; s12, 0, 0; 0, 0, 0]
    let B2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1 / 2; 0, 0, 0; 0, 0, 0]
    let P : Matrix (Fin 3) (Fin 3) ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ0)
    have hdual : B0ᴴ * P * B0 + B1ᴴ * P * B1 + B2ᴴ * P * B2 =
        Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)] := by
      have hpure : ∀ i j : Fin 3, P i j = φ0 i * star (φ0 j) := fun _ _ ↦ rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B0, B1, B2, hpure, φ0, Matrix.mul_apply, Fin.sum_univ_three,
          hs12_star, hs34_star, hsq12, Complex.conj_ofNat]
      norm_num
    have h_act : CStarMatrix.ofMatrix.symm (ℰB ρ) =
        B0 * X * B0ᴴ + B1 * X * B1ᴴ + B2 * X * B2ᴴ := by
      simp only [ℰB, ρ, QuantumInformation.QuantumChannel.ofSchrodingerKraus_apply,
        Fin.sum_univ_three, KB_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
        ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
      rfl
    rw [h_act, ← hdual]
    calc ((B0 * X * B0ᴴ + B1 * X * B1ᴴ + B2 * X * B2ᴴ) * P).trace
        = (B0 * (X * (B0ᴴ * P))).trace + (B1 * (X * (B1ᴴ * P))).trace +
            (B2 * (X * (B2ᴴ * P))).trace := by
          simp only [add_mul, Matrix.trace_add, Matrix.mul_assoc]
      _ = (X * (B0ᴴ * P) * B0).trace + (X * (B1ᴴ * P) * B1).trace +
            (X * (B2ᴴ * P) * B2).trace := by
          rw [Matrix.trace_mul_comm B0, Matrix.trace_mul_comm B1, Matrix.trace_mul_comm B2]
      _ = (X * (B0ᴴ * P * B0 + B1ᴴ * P * B1 + B2ᴴ * P * B2)).trace := by
          simp only [mul_add, Matrix.trace_add, Matrix.mul_assoc]
  refine ⟨ℰA, ℰB, φ0, φ0, hφ0, hφ0, ?_⟩
  intro KA KB hKA hKB α β
  have hα_eq : α = ![1 / 2, 1 / 2, 1 / 2] := by
    have hanti : Antitone (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hKA' : KA = Matrix.diagonal
        fun i : Fin 3 ↦ (((![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i : ℝ) : ℂ) := by
      rw [show KA = CStarMatrix.ofMatrix.symm (inducedObsA ℰA φ0) from rfl, hKA_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hα_def : α = sortedEigvals KA hKA.1 := rfl
    rw [hα_def]
    convert sortedEigvals_diagonal_of_antitone hanti using 2
  have hβ_eq : β = ![1 / 2, 1 / 2, 1 / 4] := by
    have hanti : Antitone (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hKB' : KB = Matrix.diagonal
        fun i : Fin 3 ↦ (((![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) i : ℝ) : ℂ) := by
      rw [show KB = CStarMatrix.ofMatrix.symm (inducedObsB ℰB φ0) from rfl, hKB_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hβ_def : β = sortedEigvals KB hKB.1 := rfl
    rw [hβ_def]
    convert sortedEigvals_diagonal_of_antitone hanti using 2
  have hdmax_eq : dMax (muVec α β) = 2 := by
    rw [dMax_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        muVec (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) j =
        muVec (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) 0) =
        {0, 1} := by
      ext j; fin_cases j <;> simp [muVec_def]
    rw [hset]; decide
  have hdmin_eq : dMin (muTildeVec α β) = 3 := by
    rw [dMin_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        muTildeVec (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) j =
        muTildeVec (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ)
          (Fin.last 2)) = Finset.univ := by
      ext j; fin_cases j <;> simp [muTildeVec_def]
    rw [hset]; decide
  have hdorth_eq : dMinOrth α β = 1 := by
    rw [dMinOrth_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) j * (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) j =
        (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) (Fin.last 2) *
          (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) (Fin.last 2)) = {2} := by
      ext j; fin_cases j <;> simp
    rw [hset]; decide
  have hobs_eq : inducedObsAB ℰA ℰB φ0 φ0 =
      CStarMatrix.ofMatrix
        ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) ⊗ₖ
          (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)])) := by
    rw [inducedObsAB_def, hKA_diag, hKB_diag]
  have hjmin0 : jMin (inducedObsAB ℰA ℰB φ0 φ0) 0 = 1 / 8 := by
    have h1 := ((theorem_min_product ℰA ℰB hφ0 hφ0).1 0
      (Real.log_nonneg (by exact_mod_cast one_le_dMin _))).2
    have hμt_last : muTildeVec α β (Fin.last 2) = 1 / 8 := by
      rw [hα_eq, hβ_eq]; simp [muTildeVec_def]; norm_num
    rw [hμt_last] at h1
    let ψ22 : Fin 3 × Fin 3 → ℂ := Pi.single (2, 2) 1
    have hψ22_mem : ψ22 ∈ entangledPureSet (Fin 3) (Fin 3) 0 :=
      ⟨isUnitVec_single (2, 2), (entanglementEntropy_single (2 : Fin 3) (2 : Fin 3)).ge⟩
    have hψ22_val : privacyEnergy (inducedObsAB ℰA ℰB φ0 φ0) ψ22 = 1 / 8 := by
      rw [hobs_eq, thm1_dmin_diag_privacyEnergy_eq]
      simp [ψ22, reducedRight_apply, Pi.single_apply]
    have hle : jMin (inducedObsAB ℰA ℰB φ0 φ0) 0 ≤ 1 / 8 := by
      rw [← hψ22_val, jMin_def]
      exact csInf_le (jMin_inducedObsAB_bddBelow ℰA ℰB φ0 φ0 0) ⟨ψ22, hψ22_mem, rfl⟩
    exact le_antisymm hle h1
  have hjmin_log2 : (9 / 64 : ℝ) ≤ jMin (inducedObsAB ℰA ℰB φ0 φ0) (Real.log 2) := by
    rw [hobs_eq]
    exact thm1_dmin_jMin_log2_ge
  refine ⟨?_, hdorth_eq, ?_, ?_⟩
  · rw [hdmax_eq, hdmin_eq]
    exact le_min le_rfl (Real.log_le_log (by norm_num) (by norm_num))
  · omega
  · linarith

private lemma jMin_replace_wernerHolevo3_log2_ge
    {φA φB : Fin 3 → ℂ} (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    (1 / 48 : ℝ) ≤
      jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA φB) (Real.log 2) := by
  rw [jMin_def]
  have hlog3 : Real.log 2 ≤ Real.log ((3 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  refine le_csInf ((nonempty_entangledPureSet_fin (by decide : 0 < 3) hlog3).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  let v : Fin 3 → ℂ := fun i ↦ star (φB i)
  have hv : IsUnitVec v := by
    simpa [v, isUnitVec_iff, Complex.normSq_conj] using hφB
  have hpe := privacyEnergy_replace_wernerHolevo3 hφA hφB hψ.1
  dsimp only at hpe
  have hray := re_star_dotProduct_mulVec_le_sortedEigvals_zero
    hψ.1.isDensityMatrix_reducedRight.posSemidef hv
  have hlam0 := max_eigval_reducedRight_lt_seven_eighths hψ
  have hdot_lt : (star v ⬝ᵥ (reducedRight ψ).mulVec v).re < 7 / 8 :=
    hray.trans_lt hlam0
  rw [hpe]
  linarith

/-- **Global counterexample to the Theorem 1(i) `d_min` threshold claim** (`main.tex:494-506,
548-566`, Section 3.3, `arXiv:2601.19126v2`; `Papers/arxiv_2601_19126/README.md`,
`## Formalization Notes`, item 1; $d_{\min}$ in `main.tex:494-499` is resolved in
`theorem_main_phase_transition` by `dMinOrth`): for $N = 3$ with
$\mathcal{E}_A = \mathcal{E}_{\mathrm{depol}}$ (`depolReplaceChannel3`) and
$\mathcal{E}_B = \mathcal{W}$ (`wernerHolevoChannel3`), **every** unit probe pair
$(\phi_A, \phi_B)$ on $\mathbb{C}^3$ simultaneously has sorted eigenvalues
$\alpha = (1/3, 1/3, 1/3)$ and $\beta = (1/2, 1/2, 0)$, so $d_{\max}(\mu) = 2$,
$d_{\min}(\widetilde{\mu}) = 3$, and $d_{\min}^{\mathrm{orth}}(\alpha, \beta) = 1 < 3$,
meaning $s = \log 2 \le \min\{\log d_{\max}(\mu), \log d_{\min}(\widetilde{\mu})\}$ holds
globally across all probes; nevertheless, $\varepsilon^*(0) = +\infty$ whereas
$J_{\min}(\mathcal{K}_\phi, \log 2) \ge 1/48$ uniformly across all unit probes, yielding
$\varepsilon^*(\log 2) \le \log 8 < +\infty = \varepsilon^*(0)$. -/
theorem thm1_i_global_dmin_counterexample :
    ∃ (ℰA ℰB : QuantumInformation.QuantumChannel (Fin 3) (Fin 3)),
      (∀ (φA φB : Fin 3 → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
        have hKA : KA.PosSemidef :=
          CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
        have hKB : KB.PosSemidef :=
          CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
        let α := sortedEigvals KA hKA.1
        let β := sortedEigvals KB hKB.1
        Real.log 2 ≤ min (Real.log (dMax (muVec α β))) (Real.log (dMin (muTildeVec α β))) ∧
        dMinOrth α β = 1 ∧
        dMinOrth α β < dMin (muTildeVec α β)) ∧
      optimalPrivacyBudget ℰA ℰB 0 = ⊤ ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) ≤ (Real.log 8 : EReal) ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) < ⊤ ∧
      optimalPrivacyBudget ℰA ℰB (Real.log 2) < optimalPrivacyBudget ℰA ℰB 0 := by
  let φ0 : Fin 3 → ℂ := Pi.single 0 1
  have hφ0 : IsUnitVec φ0 := isUnitVec_single 0
  have hjmax0 :
      jMax (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) 0 = 1 / 6 := by
    have h1 := (theorem_max_product depolReplaceChannel3 wernerHolevoChannel3 hφ0 hφ0).1
      0 (Real.log_nonneg (by exact_mod_cast one_le_dMax _))
    rw [h1, muVec_def, sortedEigvals_inducedObsA_depolReplaceChannel3 hφ0,
      sortedEigvals_inducedObsB_wernerHolevoChannel3 hφ0]
    norm_num
  have hjmin0 :
      jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) 0 = 0 := by
    have hge := jMin_inducedObsAB_nonneg depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0 0
    let ψ00 : Fin 3 × Fin 3 → ℂ := Pi.single (0, 0) 1
    have hψ00_unit : IsUnitVec ψ00 := isUnitVec_single (0, 0)
    have hψ00_mem : ψ00 ∈ entangledPureSet (Fin 3) (Fin 3) 0 :=
      ⟨hψ00_unit, (entanglementEntropy_single (0 : Fin 3) (0 : Fin 3)).ge⟩
    have hψ00_val :
        privacyEnergy (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) ψ00 = 0 := by
      have hpe := privacyEnergy_replace_wernerHolevo3 hφ0 hφ0 hψ00_unit
      dsimp only at hpe
      have hdot :
          (star (fun i ↦ star (φ0 i)) ⬝ᵥ
            (reducedRight ψ00).mulVec (fun i ↦ star (φ0 i))).re = 1 := by
        simp [φ0, ψ00, reducedRight_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      rw [hpe, hdot]
      norm_num
    have hle : jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) 0 ≤ 0 := by
      rw [jMin_def]
      exact (csInf_le
        (jMin_inducedObsAB_bddBelow depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0 0)
        ⟨ψ00, hψ00_mem, rfl⟩).trans_eq hψ00_val
    exact le_antisymm hle hge
  have hpr_top :
      privacyRatio depolReplaceChannel3 wernerHolevoChannel3 0 φ0 φ0 = ⊤ := by
    rw [privacyRatio_def, hjmax0, hjmin0, ENNReal.ofReal_zero]
    exact ENNReal.div_zero (by simp)
  have hopt_top :
      optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 0 = ⊤ :=
    top_unique (hpr_top ▸ le_iSup₂ (f := fun (u : {v : Fin 3 → ℂ // IsUnitVec v})
      (w : {v : Fin 3 → ℂ // IsUnitVec v}) ↦
        privacyRatio depolReplaceChannel3 wernerHolevoChannel3 0 u.1 w.1)
      ⟨φ0, hφ0⟩ ⟨φ0, hφ0⟩)
  have hbud_0_top :
      optimalPrivacyBudget depolReplaceChannel3 wernerHolevoChannel3 0 = ⊤ := by
    simp [optimalPrivacyBudget_def, hopt_top]
  have hjmax_eq : ∀ (φA φB : Fin 3 → ℂ), IsUnitVec φA → IsUnitVec φB →
      jMax (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA φB) (Real.log 2) =
        1 / 6 := by
    intro φA φB hφA hφB
    have hKA :=
      CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg depolReplaceChannel3 φA)
    have hKB :=
      CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg wernerHolevoChannel3 φB)
    have hα : sortedEigvals _ hKA.1 = ![1 / 3, 1 / 3, 1 / 3] :=
      sortedEigvals_inducedObsA_depolReplaceChannel3 hφA
    have hβ : sortedEigvals _ hKB.1 = ![1 / 2, 1 / 2, 0] :=
      sortedEigvals_inducedObsB_wernerHolevoChannel3 hφB
    have hdmax : dMax (muVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1)) = 2 := by
      rw [dMax_def, hα, hβ]
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦
          muVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j =
          muVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0) =
          {0, 1} := by
        ext j; fin_cases j <;> simp [muVec_def]
      rw [hfilt]; decide
    have hs_le : Real.log 2 ≤
        Real.log (dMax (muVec (sortedEigvals _ hKA.1) (sortedEigvals _ hKB.1))) := by
      rw [hdmax]
      norm_num
    rw [(theorem_max_product depolReplaceChannel3 wernerHolevoChannel3 hφA hφB).1
      (Real.log 2) hs_le, muVec_def, hα, hβ]
    norm_num
  have hratio_le :
      optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) ≤
        ENNReal.ofReal 8 := by
    simp only [optimalPrivacyRatio_def]
    refine iSup₂_le fun φA φB ↦ ?_
    rw [privacyRatio_def, hjmax_eq φA.1 φB.1 φA.2 φB.2]
    have hjmin := jMin_replace_wernerHolevo3_log2_ge φA.2 φB.2
    calc ENNReal.ofReal (1 / 6) /
          ENNReal.ofReal
            (jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φA.1 φB.1)
              (Real.log 2))
        ≤ ENNReal.ofReal (1 / 6) / ENNReal.ofReal (1 / 48) :=
          ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal hjmin)
      _ = ENNReal.ofReal ((1 / 6) / (1 / 48)) := by
          rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 48)]
      _ = ENNReal.ofReal 8 := by norm_num
  have hratio_ge_one :
      1 ≤ optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) := by
    have hlog3 : Real.log 2 ≤ Real.log ((3 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hjmin_le :
        jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) (Real.log 2) ≤
          1 / 6 := by
      rw [← hjmax_eq φ0 φ0 hφ0 hφ0]
      exact jMin_inducedObsAB_le_jMax (by decide : 0 < 3)
        depolReplaceChannel3 wernerHolevoChannel3 hφ0 hφ0 hlog3
    have hjmin_pos :
        0 < jMin (inducedObsAB depolReplaceChannel3 wernerHolevoChannel3 φ0 φ0) (Real.log 2) :=
      lt_of_lt_of_le (by norm_num) (jMin_replace_wernerHolevo3_log2_ge hφ0 hφ0)
    have hpr_ge :
        1 ≤ privacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) φ0 φ0 := by
      rw [privacyRatio_def, hjmax_eq φ0 φ0 hφ0 hφ0,
        ← ENNReal.ofReal_div_of_pos hjmin_pos, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div hjmin_pos).mpr hjmin_le)
    exact hpr_ge.trans (le_iSup₂ (f := fun (u : {v : Fin 3 → ℂ // IsUnitVec v})
      (w : {v : Fin 3 → ℂ // IsUnitVec v}) ↦
        privacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) u.1 w.1)
      ⟨φ0, hφ0⟩ ⟨φ0, hφ0⟩)
  have hne_top :
      optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hratio_le
  have htoReal_ge :
      1 ≤ (optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2)).toReal := by
    simpa using ENNReal.toReal_mono hne_top hratio_ge_one
  have htoReal_le :
      (optimalPrivacyRatio depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2)).toReal ≤ 8 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hratio_le
  have hbud_log2_le :
      optimalPrivacyBudget depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) ≤
        (Real.log 8 : EReal) := by
    rw [optimalPrivacyBudget_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_top),
      EReal.coe_le_coe_iff]
    exact Real.log_le_log (by linarith) htoReal_le
  have hbud_log2_lt_top :
      optimalPrivacyBudget depolReplaceChannel3 wernerHolevoChannel3 (Real.log 2) < ⊤ :=
    lt_of_le_of_lt hbud_log2_le (EReal.coe_lt_top _)
  refine ⟨depolReplaceChannel3, wernerHolevoChannel3, ?_, hbud_0_top, hbud_log2_le,
    hbud_log2_lt_top, hbud_0_top ▸ hbud_log2_lt_top⟩
  intro φA φB hφA hφB KA KB hKA hKB α β
  have hα_eq : α = ![1 / 3, 1 / 3, 1 / 3] :=
    sortedEigvals_inducedObsA_depolReplaceChannel3 hφA
  have hβ_eq : β = ![1 / 2, 1 / 2, 0] :=
    sortedEigvals_inducedObsB_wernerHolevoChannel3 hφB
  have hdmax_eq : dMax (muVec α β) = 2 := by
    rw [dMax_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        muVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j =
        muVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0) =
        {0, 1} := by
      ext j; fin_cases j <;> simp [muVec_def]
    rw [hset]; decide
  have hdmin_eq : dMin (muTildeVec α β) = 3 := by
    rw [dMin_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        muTildeVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j =
        muTildeVec (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)
          (Fin.last 2)) = Finset.univ := by
      ext j; fin_cases j <;> simp [muTildeVec_def]
    rw [hset]; decide
  have hdorth_eq : dMinOrth α β = 1 := by
    rw [dMinOrth_def, hα_eq, hβ_eq]
    have hset : (Finset.univ.filter fun j : Fin 3 ↦
        (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) j * (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) j =
        (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) (Fin.last 2) *
          (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (Fin.last 2)) = {2} := by
      ext j; fin_cases j <;> simp
    rw [hset]; decide
  refine ⟨?_, hdorth_eq, ?_⟩
  · rw [hdmax_eq, hdmin_eq]
    exact le_min le_rfl (Real.log_le_log (by norm_num) (by norm_num))
  · omega

end Thm1DminCounterexample

/-! ### Theorem 1(ii) Baseline-Positivity Counterexample

See `Papers/arxiv_2601_19126/README.md` (`## Formalization Notes`; `main.tex:568-620`, Section 3.3,
`arXiv:2601.19126v2`). -/

section Thm1IdCounterexample

private lemma inducedObsA_id_fin2 (φ : Fin 2 → ℂ) :
    CStarMatrix.ofMatrix.symm (inducedObsA (QuantumInformation.QuantumChannel.id (Fin 2)) φ) =
      Matrix.vecMulVec φ (star φ) := by
  let ℰ := QuantumInformation.QuantumChannel.id (Fin 2)
  refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
  let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix X
  have htr_L : (X * CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ)).trace =
      CStarMatrix.trace (ρ * inducedObsA ℰ φ) := by
    rw [CStarMatrix.trace_def, ofMatrix_symm_mul_ce, CStarMatrix.ofMatrix.symm_apply_apply]
  have happly : ℰ.toCP ρ = ℰ ρ := rfl
  have hpure : CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ) =
    Matrix.vecMulVec φ (star φ) := by
    ext i j
    simp [CStarMatrix.pureState_def, Matrix.vecMulVec_apply]
  rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, happly,
    QuantumInformation.QuantumChannel.id_apply (Fin 2) ρ, CStarMatrix.trace_def,
    ofMatrix_symm_mul_ce, CStarMatrix.ofMatrix.symm_apply_apply, hpure]

private lemma sortedEigvals_inducedObsA_id_fin2 {φ : Fin 2 → ℂ} (hφ : IsUnitVec φ) :
    sortedEigvals
        (CStarMatrix.ofMatrix.symm (inducedObsA (QuantumInformation.QuantumChannel.id (Fin 2)) φ))
        (CStarMatrix.nonneg_iff_posSemidef.mp
          (inducedObsA_nonneg (QuantumInformation.QuantumChannel.id (Fin 2)) φ)).1 =
      ![1, 0] := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![star (φ 0), star (φ 1); -φ 1, φ 0]
  have hsum : φ 0 * (starRingEnd ℂ) (φ 0) + φ 1 * (starRingEnd ℂ) (φ 1) = 1 := by
    simpa [Fin.sum_univ_two, Complex.star_def] using hφ.sum_mul_star_eq_one
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hsum
    · ring
    · ring
    · linear_combination hsum
  have hconj : U * Matrix.vecMulVec φ (star φ) * Uᴴ =
      Matrix.diagonal fun j : Fin 2 ↦ (((![1, 0] : Fin 2 → ℝ) j : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination
        (φ 0 * (starRingEnd ℂ) (φ 0) + φ 1 * (starRingEnd ℂ) (φ 1) + 1) * hsum
    · ring
    · ring
    · ring
  have hanti : Antitone (![1, 0] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hK_herm :
      (CStarMatrix.ofMatrix.symm
        (inducedObsA (QuantumInformation.QuantumChannel.id (Fin 2)) φ)).IsHermitian :=
    (CStarMatrix.nonneg_iff_posSemidef.mp
      (inducedObsA_nonneg (QuantumInformation.QuantumChannel.id (Fin 2)) φ)).1
  rw [← sortedEigvals_mul_mul_conjTranspose hK_herm ⟨U, hU⟩]
  have hconj' :
      U * CStarMatrix.ofMatrix.symm (inducedObsA (QuantumInformation.QuantumChannel.id (Fin 2)) φ) *
        Uᴴ = Matrix.diagonal fun j : Fin 2 ↦ (((![1, 0] : Fin 2 → ℝ) j : ℝ) : ℂ) := by
    rw [inducedObsA_id_fin2, hconj]
  convert sortedEigvals_diagonal_of_antitone hanti using 2

/-- **Counterexample showing necessity of finite baseline leakage in Theorem 1(ii)**
(`main.tex:568-620`, Section 3.3, `arXiv:2601.19126v2`; `Papers/arxiv_2601_19126/README.md`,
`## Formalization Notes`): for $N = 2$ and the identity channel $\mathcal{E} = \mathrm{id}$
(`QuantumInformation.QuantumChannel.id (Fin 2)`), every unit probe pair $(\phi_A, \phi_B)$ on
$\mathbb{C}^2$ satisfies $d_{\max}(\mu) = 1$ and $d_{\min}(\widetilde{\mu}) = 2$, so
$\log d_{\max}(\mu) = \min\{\log d_{\max}(\mu), \log d_{\min}(\widetilde{\mu})\} = 0$; hence
every $s \in (0, \log 2]$ strictly exceeds both thresholds, yet $\varepsilon^*(s) = +\infty$ for
all $s \le \log 2$ (in particular $\varepsilon^*(\log 2) = \varepsilon^*(0) = +\infty$, so strict
decrease fails without the baseline positivity hypothesis $J_{\min}(\mathcal{K}_\phi, 0) > 0$). -/
theorem thm1_ii_id_counterexample :
    ∃ (ℰ : QuantumInformation.QuantumChannel (Fin 2) (Fin 2)),
      (∀ (φA φB : Fin 2 → ℂ), IsUnitVec φA → IsUnitVec φB →
        let KA := CStarMatrix.ofMatrix.symm (inducedObsA ℰ φA)
        let KB := CStarMatrix.ofMatrix.symm (inducedObsB ℰ φB)
        have hKA : KA.PosSemidef :=
          CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰ φA)
        have hKB : KB.PosSemidef :=
          CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰ φB)
        let α := sortedEigvals KA hKA.1
        let β := sortedEigvals KB hKB.1
        dMax (muVec α β) = 1 ∧
        dMin (muTildeVec α β) = 2 ∧
        Real.log (dMax (muVec α β)) = 0 ∧
        min (Real.log (dMax (muVec α β))) (Real.log (dMin (muTildeVec α β))) = 0) ∧
      (∀ s : ℝ, s ≤ Real.log 2 → optimalPrivacyBudget ℰ ℰ s = ⊤) ∧
      optimalPrivacyBudget ℰ ℰ (Real.log 2) = optimalPrivacyBudget ℰ ℰ 0 := by
  let ℰ := QuantumInformation.QuantumChannel.id (Fin 2)
  have htop : ∀ s : ℝ, s ≤ Real.log 2 → optimalPrivacyBudget ℰ ℰ s = ⊤ := by
    intro s hs
    let φ0 : Fin 2 → ℂ := Pi.single 0 1
    have hφ0 : IsUnitVec φ0 := isUnitVec_single 0
    have hlog2 : Real.log (((1 : ℕ) : ℝ) + 1) = Real.log 2 := by norm_num
    have hjmax_log2 : jMax (inducedObsAB ℰ ℰ φ0 φ0) (Real.log 2) = 1 / 2 := by
      have h3 := (theorem_max_product ℰ ℰ hφ0 hφ0).2.2
      rw [hlog2] at h3
      rw [h3, muVec_def]
      have hα := sortedEigvals_inducedObsA_id_fin2 hφ0
      have hβ : sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰ φ0))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰ φ0)).1 = ![1, 0] := hα
      rw [hα, hβ, Fin.sum_univ_two]
      norm_num
    have hjmin_log2 : jMin (inducedObsAB ℰ ℰ φ0 φ0) (Real.log 2) = 0 := by
      have h3 := (theorem_min_product ℰ ℰ hφ0 hφ0).2.2.2
      rw [hlog2] at h3
      rw [h3]
      have hα := sortedEigvals_inducedObsA_id_fin2 hφ0
      have hβ : sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰ φ0))
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰ φ0)).1 = ![1, 0] := hα
      rw [hα, hβ, Fin.sum_univ_two]
      norm_num
    have hsub :
        entangledPureSet (Fin 2) (Fin 2) (Real.log 2) ⊆ entangledPureSet (Fin 2) (Fin 2) s :=
      entangledPureSet_anti (Fin 2) (Fin 2) hs
    have hne : (entangledPureSet (Fin 2) (Fin 2) (Real.log 2)).Nonempty :=
      nonempty_entangledPureSet_fin (by decide : 0 < 2) (by norm_num)
    have hjmax_ge : (1 / 2 : ℝ) ≤ jMax (inducedObsAB ℰ ℰ φ0 φ0) s := by
      have hmono : jMax (inducedObsAB ℰ ℰ φ0 φ0) (Real.log 2) ≤
          jMax (inducedObsAB ℰ ℰ φ0 φ0) s := by
        rw [jMax_def, jMax_def]
        exact csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰ ℰ hφ0 hφ0 s)
          (hne.image _) (Set.image_mono hsub)
      exact hjmax_log2.ge.trans hmono
    have hjmin_le : jMin (inducedObsAB ℰ ℰ φ0 φ0) s ≤ 0 := by
      have hmono : jMin (inducedObsAB ℰ ℰ φ0 φ0) s ≤
          jMin (inducedObsAB ℰ ℰ φ0 φ0) (Real.log 2) := by
        rw [jMin_def, jMin_def]
        exact csInf_le_csInf (jMin_inducedObsAB_bddBelow ℰ ℰ φ0 φ0 s)
          (hne.image _) (Set.image_mono hsub)
      exact hmono.trans_eq hjmin_log2
    have hjmin_eq : jMin (inducedObsAB ℰ ℰ φ0 φ0) s = 0 :=
      le_antisymm hjmin_le (jMin_inducedObsAB_nonneg ℰ ℰ φ0 φ0 s)
    have hpr_top : privacyRatio ℰ ℰ s φ0 φ0 = ⊤ := by
      rw [privacyRatio_def, hjmin_eq, ENNReal.ofReal_zero]
      exact ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
    have hopt_top : optimalPrivacyRatio ℰ ℰ s = ⊤ :=
      top_unique (hpr_top ▸ le_iSup₂ (f := fun (u : {v : Fin 2 → ℂ // IsUnitVec v})
        (w : {v : Fin 2 → ℂ // IsUnitVec v}) ↦ privacyRatio ℰ ℰ s u.1 w.1)
        ⟨φ0, hφ0⟩ ⟨φ0, hφ0⟩)
    simp [optimalPrivacyBudget_def, hopt_top]
  refine ⟨ℰ, ?_, htop, ?_⟩
  · intro φA φB hφA hφB KA KB hKA hKB α β
    have hα_eq : α = ![1, 0] := sortedEigvals_inducedObsA_id_fin2 hφA
    have hβ_eq : β = ![1, 0] := sortedEigvals_inducedObsA_id_fin2 hφB
    have hdmax_eq : dMax (muVec α β) = 1 := by
      rw [dMax_def, hα_eq, hβ_eq]
      have hset : (Finset.univ.filter fun j : Fin 2 ↦
          muVec (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) j =
          muVec (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) 0) = {0} := by
        ext j; fin_cases j <;> simp [muVec_def]
      rw [hset]; decide
    have hdmin_eq : dMin (muTildeVec α β) = 2 := by
      rw [dMin_def, hα_eq, hβ_eq]
      have hset : (Finset.univ.filter fun j : Fin 2 ↦
          muTildeVec (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) j =
          muTildeVec (![1, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) (Fin.last 1)) = Finset.univ := by
        ext j; fin_cases j <;> simp [muTildeVec_def, Fin.last]
      rw [hset]; decide
    have hlog_max : Real.log (dMax (muVec α β)) = 0 := by
      rw [hdmax_eq, Nat.cast_one, Real.log_one]
    have hmin_eq : min (Real.log (dMax (muVec α β))) (Real.log (dMin (muTildeVec α β))) = 0 := by
      rw [hlog_max, hdmin_eq]
      exact min_eq_left (Real.log_nonneg (by norm_num))
    exact ⟨hdmax_eq, hdmin_eq, hlog_max, hmin_eq⟩
  · rw [htop (Real.log 2) le_rfl, htop 0 (Real.log_nonneg (by norm_num))]

end Thm1IdCounterexample

/-! ### Theorem 5(ii) Gibbs Exponent Sign Counterexample

Refutation of the positive-exponent Gibbs formula ($\exp(+\widetilde{\gamma}\widetilde{\mu}_j) /
\widetilde{Z}(\widetilde{\gamma})$ with $\widetilde{Z}(\widetilde{\gamma}) =
\sum_k \exp(-\widetilde{\gamma}\widetilde{\mu}_k)$) from an earlier preprint draft, resolved in
`arXiv:2601.19126v2` (`main.tex:510-523`, Section 3.3) via the negative-exponent formula
formalized in `theorem_min_product`. -/

section Thm5SignCounterexample

/-- **Counterexample refuting the literal positive-exponent Gibbs formula for Theorem 5(ii)**:
this theorem refutes the literal positive-exponent Gibbs formula
$\exp(+\widetilde{\gamma}\widetilde{\mu}_j) / \widetilde{Z}(\widetilde{\gamma})$ with
$\widetilde{Z}(\widetilde{\gamma}) = \sum_k \exp(-\widetilde{\gamma}\widetilde{\mu}_k)$. An
earlier preprint draft carried that sign typo, which the authors resolved in `arXiv:2601.19126v2`
(`main.tex:510-523`, Section 3.3) by using the negative-exponent formula
$\exp(-\widetilde{\gamma}\widetilde{\mu}_j)$ (as formalized in `theorem_min_product`).
Concretely, for $N = 2$ and the CPTP bit-flip quantum channel
$\mathcal{E}(\rho) = K_0 \rho K_0^\dagger + K_1 \rho K_1^\dagger$ with
$K_0 = \sqrt{2/3}\, I_2$ and $K_1 = \sqrt{1/3}\, \sigma_x$ at $\phi = |0\rangle$
($\alpha = (2/3, 1/3)$, $\widetilde{\mu} = (2/9, 1/9)$, $d_{\min}(\widetilde{\mu}) = 1$) and
entanglement entropy $s = (\log 2)/2 \in (\log d_{\min}(\widetilde{\mu}), \log 2)$, every
$\widetilde{\gamma} > 0$ fails both normalization under $\widetilde{Z}(\widetilde{\gamma}) =
\sum_k e^{-\widetilde{\gamma}\widetilde{\mu}_k}$
($\sum_j e^{\widetilde{\gamma}\widetilde{\mu}_j} / \widetilde{Z}(\widetilde{\gamma}) > 1$) and
the relaxed minimum energy identity, since $\widetilde{J}_{\min}(\widetilde{\mu}, s) \le 5/36 <
1/6 < (\sum_j \widetilde{\mu}_j e^{\widetilde{\gamma}\widetilde{\mu}_j}) /
(\sum_k e^{\widetilde{\gamma}\widetilde{\mu}_k})$. -/
theorem thm5_ii_sign_counterexample :
    ∃ (ℰ : QuantumInformation.QuantumChannel (Fin 2) (Fin 2)) (φ : Fin 2 → ℂ) (s : ℝ),
      IsUnitVec φ ∧
      let K := CStarMatrix.ofMatrix.symm (inducedObsA ℰ φ)
      have hK : K.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰ φ)
      let α := sortedEigvals K hK.1
      let μt := muTildeVec α α
      Real.log (dMin μt) < s ∧
      s < Real.log 2 ∧
      ∀ γt : ℝ, 0 < γt →
        (1 < ∑ j : Fin 2, Real.exp (γt * μt j) / ∑ k : Fin 2, Real.exp (-(γt * μt k))) ∧
        jMinRelaxed μt s <
          (∑ j : Fin 2, μt j * Real.exp (γt * μt j)) / ∑ k : Fin 2, Real.exp (γt * μt k) := by
  let s23 : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ)
  let s13 : ℂ := ((Real.sqrt (1 / 3) : ℝ) : ℂ)
  have hs23_star : (starRingEnd ℂ) s23 = s23 := Complex.conj_ofReal _
  have hs13_star : (starRingEnd ℂ) s13 = s13 := Complex.conj_ofReal _
  let K_op : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ
    | 0 => CStarMatrix.ofMatrix !![s23, 0; 0, s23]
    | 1 => CStarMatrix.ofMatrix !![0, s13; s13, 0]
  have hsq1 : s23 * s23 = ((2 / 3 : ℝ) : ℂ) := by
    dsimp only [s23]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hsq2 : s13 * s13 = ((1 / 3 : ℝ) : ℂ) := by
    dsimp only [s13]
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hK_sum : ∑ i : Fin 2, (K_op i).conjTranspose * K_op i = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [Fin.sum_univ_two, K_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
      ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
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
      rw [CStarMatrix.trace_def, ofMatrix_symm_mul_ce, CStarMatrix.ofMatrix.symm_apply_apply]
    have happly : ℰ.toCP ρ = ℰ ρ := rfl
    rw [htr_L, inducedObsA_def, CompletelyPositiveMap.trace_mul_dual, CStarMatrix.trace_def,
      ofMatrix_symm_mul_ce, happly]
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
        Fin.sum_univ_two, K_op, ofMatrix_symm_add_ce, ofMatrix_symm_mul_ce,
        ofMatrix_symm_conjTranspose_ce, CStarMatrix.ofMatrix.symm_apply_apply]
      rfl
    rw [h_act, ← hdual]
    calc ((K0 * X * K0ᴴ + K1 * X * K1ᴴ) * P).trace
        = (K0 * (X * (K0ᴴ * P))).trace + (K1 * (X * (K1ᴴ * P))).trace := by
          simp only [add_mul, Matrix.trace_add, Matrix.mul_assoc]
      _ = (X * (K0ᴴ * P) * K0).trace + (X * (K1ᴴ * P) * K1).trace := by
          rw [Matrix.trace_mul_comm K0, Matrix.trace_mul_comm K1]
      _ = (X * (K0ᴴ * P * K0 + K1ᴴ * P * K1)).trace := by
          simp only [mul_add, Matrix.trace_add, Matrix.mul_assoc]
  refine ⟨ℰ, φ, Real.log 2 / 2, hφ, ?_⟩
  intro K hK α μt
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
  have hμt_eq : μt = ![2 / 9, 1 / 9] := by
    rw [show μt = muTildeVec α α from rfl, hα_eq]
    ext j; fin_cases j <;> simp [muTildeVec_def] <;> norm_num
  have hdmin_eq : dMin μt = 1 := by
    rw [dMin_def, hμt_eq]
    have hset : (Finset.univ.filter fun j : Fin 2 ↦
        (![2 / 9, 1 / 9] : Fin 2 → ℝ) j =
        (![2 / 9, 1 / 9] : Fin 2 → ℝ) (Fin.last 1)) = {1} := by
      ext j; fin_cases j <;> simp; norm_num
    rw [hset]; decide
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs_lo : Real.log (dMin μt) < Real.log 2 / 2 := by
    rw [hdmin_eq, Nat.cast_one, Real.log_one]
    linarith
  have hs_hi : Real.log 2 / 2 < Real.log 2 := by linarith
  have hjmin_rel_le : jMinRelaxed μt (Real.log 2 / 2) ≤ 5 / 36 := by
    let lam : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    have hlam0 : ∀ j : Fin 2, 0 ≤ lam j := fun j ↦ by
      dsimp only [lam]; fin_cases j <;> norm_num
    have hlam1 : ∑ j : Fin 2, lam j = 1 := by simp [lam, Fin.sum_univ_two]; norm_num
    have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      have heq : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
      rw [heq, Real.log_inv, Real.log_pow]
      norm_num
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      have heq : (3 / 4 : ℝ) = 3 / (2 : ℝ) ^ 2 := by norm_num
      rw [heq, Real.log_div (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have hlog3_le : Real.log 3 ≤ 2 * Real.log 2 := by
      have h2 : 2 * Real.log 2 = Real.log 4 := by
        have hpow : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [hpow, Real.log_pow]
        norm_num
      rw [h2]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hent : Real.log 2 / 2 ≤ shannonEntropyVec lam := by
      simp only [shannonEntropyVec_def, Fin.sum_univ_two, Real.negMulLog_def, lam,
        Matrix.cons_val_zero, Matrix.cons_val_one, hlog14, hlog34]
      linarith
    have hval : ∑ j : Fin 2, μt j * lam j = 5 / 36 := by
      simp [hμt_eq, lam, Fin.sum_univ_two]
      norm_num
    have hbdd : BddBelow { x : ℝ | ∃ l : Fin 2 → ℝ,
        (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧ Real.log 2 / 2 ≤ shannonEntropyVec l ∧
          x = ∑ j, μt j * l j } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨l, hl0, _, _, rfl⟩
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (by rw [hμt_eq]; fin_cases j <;> norm_num) (hl0 j)
    rw [← hval, jMinRelaxed_def]
    exact csInf_le hbdd ⟨lam, hlam0, hlam1, hent, rfl⟩
  refine ⟨hs_lo, hs_hi, fun γt hγt ↦ ⟨?_, ?_⟩⟩
  · let Zneg : ℝ := ∑ k : Fin 2, Real.exp (-(γt * μt k))
    have hZneg_pos : 0 < Zneg :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    have hsum_lt : Zneg < ∑ j : Fin 2, Real.exp (γt * μt j) := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro j _
        have hnonneg : 0 ≤ γt * μt j :=
          mul_nonneg hγt.le (by rw [hμt_eq]; fin_cases j <;> norm_num)
        exact Real.exp_le_exp.mpr (by linarith)
      · refine ⟨0, Finset.mem_univ 0, Real.exp_lt_exp.mpr ?_⟩
        have hpos0 : 0 < γt * μt 0 := mul_pos hγt (by rw [hμt_eq]; norm_num)
        linarith
    have hrew :
        (∑ j : Fin 2, Real.exp (γt * μt j) / Zneg) =
          (∑ j : Fin 2, Real.exp (γt * μt j)) / Zneg := by
      rw [← Finset.sum_div]
    rw [hrew]
    exact (one_lt_div hZneg_pos).mpr hsum_lt
  · let Zpos : ℝ := ∑ k : Fin 2, Real.exp (γt * μt k)
    have hZpos_pos : 0 < Zpos :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    have h_gt_sixth :
        (1 / 6 : ℝ) < (∑ j : Fin 2, μt j * Real.exp (γt * μt j)) / Zpos := by
      rw [lt_div_iff₀ hZpos_pos]
      dsimp only [Zpos]
      rw [hμt_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hexp_lt : Real.exp (γt * (1 / 9)) < Real.exp (γt * (2 / 9)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    linarith

end Thm5SignCounterexample

end Papers.arxiv_2601_19126
