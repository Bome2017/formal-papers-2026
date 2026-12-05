module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.AsymptoticAlignment
public import Papers.arxiv_2610_01828.OneStepContinuous
public import Papers.arxiv_2610_01828.OneStepDiscrete

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Machine-checked counterexamples on genuine domain carriers together with sharp repaired
identities for the four typographical sign/exponent discrepancies in
Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`):

1. **Section 5, Eq. (`eq:temp`) (`main_content.tex`, line 377)**: sign of
   `log (π^T G_β^m 1)` in `d_KL(q^{best}_{n, m}, q_β)`.
2. **Appendix L (`appendices_content.tex`, line 362)**: sign claim `b = (1 / β) log (n A_β) > 0`
   in the proof of Theorem 2.6 (`thm:continuous_KL_separation`).
3. **Appendix L (`appendices_content.tex`, line 390)**: sign of `(n - 1) / n` in
   `log(n) + 1/n - 1 = log(n) - (n - 1) / n`.
4. **Appendix M (`appendices_content.tex`, line 414)**: denominator `d` vs. `d^n` in
   `q^{best}_{n, 1}(i / d) = (i^n - (i - 1)^n) / d^n`.

## Source correspondence

* `main_content.tex` (line 377) and
  `appendices_content.tex` (lines 362, 390, 414).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2610_01828

/-! ### 1. Section 5, Eq. (`eq:temp`): sign of `log (π^T G_β^m 1)` -/

section EqTempErratum

/-- Two-state uniform initial distribution `π = (1/2, 1/2)` on `Fin 2`. -/
noncomputable def erratumUnifInit : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Two-state uniform transition matrix `P_{ij} = 1/2` on `Fin 2`. -/
noncomputable def erratumUnifTrans : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- Non-constant positive edge reward `r_{ij} = 2` if `i = j` else `1` on `Fin 2`. -/
noncomputable def erratumAsymReward : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

lemma isProbDist_erratumUnifInit : IsProbDist erratumUnifInit := by
  refine ⟨fun _ ↦ by simp [erratumUnifInit], ?_⟩
  simp [erratumUnifInit]

lemma isStochasticMatrix_erratumUnifTrans : IsStochasticMatrix erratumUnifTrans := by
  refine ⟨fun _ _ ↦ by simp [erratumUnifTrans], fun _ ↦ ?_⟩
  simp [erratumUnifTrans]

lemma isPrimitive_erratumUnifTrans : erratumUnifTrans.IsPrimitive :=
  ⟨fun _ _ ↦ by simp [erratumUnifTrans],
    ⟨1, Nat.zero_lt_one, fun _ _ ↦ by simp [erratumUnifTrans]⟩⟩

lemma isStationaryMeasure_erratumUnifTrans :
    IsStationaryMeasure erratumUnifTrans erratumUnifInit := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext j
  simp [Matrix.vecMul, dotProduct, erratumUnifInit, erratumUnifTrans]

/-- **Counterexample to Section 5, Eq. (`eq:temp`) (`main_content.tex`, line 377)**: on `Fin 2`
with uniform stationary primitive `(π, P)`, non-constant positive reward `r_{ij} = 2` (if `i = j`)
else `1`, `m = 1`, `n = 1` (Best-of-2), and `β = log 2 > 0`, all standing assumptions hold with
`0 < d_KL(q_β, Q)` and `0 < d_KL(p, P)`, `π^T G_β^1 1 = 3`, and the printed `- log (π^T G_β^1 1)`
formula strictly underestimates `d_KL(q^{best}_{2, 1}, q_β)` by `2 log 3 > 0`. -/
theorem erratum_eq_temp_counterexample :
    (IsProbDist erratumUnifInit ∧ IsStochasticMatrix erratumUnifTrans ∧
      erratumUnifTrans.IsPrimitive ∧ IsStationaryMeasure erratumUnifTrans erratumUnifInit) ∧
    (∀ a b : Fin 2, 0 < erratumAsymReward a b) ∧
    0 < Real.log 2 ∧
    0 < discreteKLDiv
      (tiltedSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward (Real.log 2) 1)
      (markovSeqDist erratumUnifInit erratumUnifTrans 1) ∧
    0 < markovEdgeKL
      (stationaryTiltedMatrix erratumUnifTrans erratumAsymReward (Real.log 2))
      erratumUnifTrans
      (stationaryTiltedDist erratumUnifTrans erratumAsymReward (Real.log 2)) ∧
    discreteKLDiv
      (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
      (markovSeqDist erratumUnifInit erratumUnifTrans 1) -
      Real.log 2 * expectedReward
        (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
        (decomposedReward erratumAsymReward 1) -
      Real.log (erratumUnifInit ⬝ᵥ
        ((tiltedTransitionMatrix erratumUnifTrans erratumAsymReward (Real.log 2) ^ 1) *ᵥ
          (1 : Fin 2 → ℝ))) =
      discreteKLDiv
        (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
        (tiltedSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward (Real.log 2) 1) -
        2 * Real.log 3 ∧
    discreteKLDiv
      (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
      (tiltedSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward (Real.log 2) 1) ≠
      discreteKLDiv
        (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
        (markovSeqDist erratumUnifInit erratumUnifTrans 1) -
        Real.log 2 * expectedReward
          (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
          (decomposedReward erratumAsymReward 1) -
        Real.log (erratumUnifInit ⬝ᵥ
          ((tiltedTransitionMatrix erratumUnifTrans erratumAsymReward (Real.log 2) ^ 1) *ᵥ
            (1 : Fin 2 → ℝ))) := by
  have hπ := isProbDist_erratumUnifInit
  have hP := isStochasticMatrix_erratumUnifTrans
  have hP_prim := isPrimitive_erratumUnifTrans
  have hstat := isStationaryMeasure_erratumUnifTrans
  have hr_pos : ∀ a b : Fin 2, 0 < erratumAsymReward a b := fun a b ↦ by
    by_cases h : a = b <;> simp [erratumAsymReward, h]
  have hβ_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hQ_val : ∀ y : Fin 2 → Fin 2, markovSeqDist erratumUnifInit erratumUnifTrans 1 y = 1 / 4 :=
    fun y ↦ by simp [markovSeqDist_def, erratumUnifInit, erratumUnifTrans]; norm_num
  have hR_val : ∀ y : Fin 2 → Fin 2,
      decomposedReward erratumAsymReward 1 y = if y 0 = y 1 then 2 else 1 := fun y ↦ by
    simp [decomposedReward_def, erratumAsymReward]
  have hexp2 : Real.exp (Real.log 2 * 2) = 4 := by
    rw [show Real.log 2 * 2 = ((2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    norm_num
  have hexp1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  let pairEquiv : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ((Equiv.refl (Fin 2)).prodCongr (Equiv.funUnique (Fin 1) (Fin 2)).symm).trans
      (Fin.consEquiv (fun _ : Fin 2 ↦ Fin 2))
  have hpart : tiltedPartition (markovSeqDist erratumUnifInit erratumUnifTrans 1)
      (decomposedReward erratumAsymReward 1) (Real.log 2) = 3 := by
    rw [tiltedPartition_def]
    have heq' : (∑ y : Fin 2 → Fin 2,
        markovSeqDist erratumUnifInit erratumUnifTrans 1 y *
          Real.exp (Real.log 2 * decomposedReward erratumAsymReward 1 y)) =
        ∑ p : Fin 2 × Fin 2,
          (1 / 4 : ℝ) * Real.exp (Real.log 2 * (if p.1 = p.2 then 2 else 1)) := by
      refine Fintype.sum_equiv pairEquiv.symm _ _ fun y ↦ ?_
      have hy0 : (pairEquiv.symm y).1 = y 0 := rfl
      have hy1 : (pairEquiv.symm y).2 = y 1 := rfl
      rw [hy0, hy1, hQ_val y, hR_val y]
    rw [heq', Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue]
    simp [hexp2, hexp1]
    norm_num
  have hZ : erratumUnifInit ⬝ᵥ
      ((tiltedTransitionMatrix erratumUnifTrans erratumAsymReward (Real.log 2) ^ 1) *ᵥ
        (1 : Fin 2 → ℝ)) = 3 := by
    rw [← sum_markovSeqDist_mul_exp_eq_dotProduct, ← tiltedPartition_def, hpart]
  have hseq_kl : 0 < discreteKLDiv
      (tiltedSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward (Real.log 2) 1)
      (markovSeqDist erratumUnifInit erratumUnifTrans 1) := by
    have hQm := isProbDist_markovSeqDist hπ hP 1
    have hqtilt := isProbDist_tiltedSeqDist hπ hP erratumAsymReward (Real.log 2) 1
    refine PaperLib.InformationTheory.discreteKLDiv_pos_of_ne hqtilt hQm (fun y hQy ↦ by
      have hq : (1 / 4 : ℝ) = 0 := (hQ_val y).symm.trans hQy
      norm_num at hq) ?_
    intro heq
    have h0 := congr_fun heq (fun _ : Fin 2 ↦ 0)
    rw [tiltedSeqDist_def, expTiltedDist_def, hpart, hQ_val, hR_val] at h0
    simp only [ite_true, hexp2] at h0
    norm_num at h0
  have hedge_kl : 0 < markovEdgeKL
      (stationaryTiltedMatrix erratumUnifTrans erratumAsymReward (Real.log 2))
      erratumUnifTrans
      (stationaryTiltedDist erratumUnifTrans erratumAsymReward (Real.log 2)) := by
    let p_tilt := stationaryTiltedMatrix erratumUnifTrans erratumAsymReward (Real.log 2)
    let μ_tilt := stationaryTiltedDist erratumUnifTrans erratumAsymReward (Real.log 2)
    let G := tiltedTransitionMatrix erratumUnifTrans erratumAsymReward (Real.log 2)
    have hG := isIrreducible_tiltedTransitionMatrix hP_prim.isIrreducible erratumAsymReward
      (Real.log 2)
    have hp_stoch := isStochasticMatrix_stationaryTiltedMatrix hP_prim.isIrreducible
      erratumAsymReward (Real.log 2)
    have hμ_pos : ∀ a : Fin 2, 0 < μ_tilt a := fun a ↦ by
      dsimp only [μ_tilt]
      rw [stationaryTiltedDist_apply]
      exact div_pos (mul_pos (perronVec_pos hG.transpose a) (perronVec_pos hG a))
        (dotProduct_perronVec_transpose_pos hG)
    have hrowP : ∀ a : Fin 2, IsProbDist (erratumUnifTrans a) := fun a ↦
      ⟨fun b ↦ hP.nonneg a b, hP.row_sum a⟩
    have hrowp : ∀ a : Fin 2, IsProbDist (p_tilt a) := fun a ↦
      ⟨fun b ↦ hp_stoch.nonneg a b, hp_stoch.row_sum a⟩
    have hkl_row_nn : ∀ a : Fin 2, 0 ≤ discreteKLDiv (p_tilt a) (erratumUnifTrans a) :=
      fun a ↦ discreteKLDiv_nonneg (hrowp a).nonneg (hrowP a).nonneg (hrowp a).sum_eq_one
        (hrowP a).sum_eq_one fun b hb ↦ by simp [erratumUnifTrans] at hb
    have hne : p_tilt 0 ≠ erratumUnifTrans 0 ∨ p_tilt 1 ≠ erratumUnifTrans 1 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h0, h1⟩
      have h00 : p_tilt 0 0 = 1 / 2 := by simpa [erratumUnifTrans] using congr_fun h0 0
      have h01 : p_tilt 0 1 = 1 / 2 := by simpa [erratumUnifTrans] using congr_fun h0 1
      have h10 : p_tilt 1 0 = 1 / 2 := by simpa [erratumUnifTrans] using congr_fun h1 0
      have h11 : p_tilt 1 1 = 1 / 2 := by simpa [erratumUnifTrans] using congr_fun h1 1
      have hlam : perronRoot G ≠ 0 := (perronRoot_pos_of_isIrreducible hG).ne'
      have hh0 : perronVec G 0 ≠ 0 := (perronVec_pos hG 0).ne'
      have hh1 : perronVec G 1 ≠ 0 := (perronVec_pos hG 1).ne'
      have hG00 : G 0 0 = 2 := by
        simp [G, tiltedTransitionMatrix_apply, erratumUnifTrans, erratumAsymReward, hexp2]; norm_num
      have hG11 : G 1 1 = 2 := by
        simp [G, tiltedTransitionMatrix_apply, erratumUnifTrans, erratumAsymReward, hexp2]; norm_num
      have hG01 : G 0 1 = 1 := by
        simp [G, tiltedTransitionMatrix_apply, erratumUnifTrans, erratumAsymReward, hexp1]
      have hG10 : G 1 0 = 1 := by
        simp [G, tiltedTransitionMatrix_apply, erratumUnifTrans, erratumAsymReward, hexp1]
      have hcross : p_tilt 0 0 * p_tilt 1 1 = 4 * (p_tilt 0 1 * p_tilt 1 0) := by
        simp only [p_tilt, stationaryTiltedMatrix_apply]
        change (G 0 0 * perronVec G 0 / (perronRoot G * perronVec G 0)) *
            (G 1 1 * perronVec G 1 / (perronRoot G * perronVec G 1)) =
          4 * ((G 0 1 * perronVec G 1 / (perronRoot G * perronVec G 0)) *
            (G 1 0 * perronVec G 0 / (perronRoot G * perronVec G 1)))
        rw [hG00, hG11, hG01, hG10]
        field_simp [hlam, hh0, hh1]
        norm_num
      rw [h00, h11, h01, h10] at hcross
      norm_num at hcross
    have hsplit : markovEdgeKL p_tilt erratumUnifTrans μ_tilt =
        μ_tilt 0 * discreteKLDiv (p_tilt 0) (erratumUnifTrans 0) +
          μ_tilt 1 * discreteKLDiv (p_tilt 1) (erratumUnifTrans 1) := by
      rw [markovEdgeKL_def, Fin.sum_univ_two, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
      simp only [Fin.sum_univ_two]
      ring
    rw [hsplit]
    rcases hne with hne0 | hne1
    · have hpos0 : 0 < discreteKLDiv (p_tilt 0) (erratumUnifTrans 0) :=
        PaperLib.InformationTheory.discreteKLDiv_pos_of_ne (hrowp 0) (hrowP 0)
          (fun b hb ↦ by simp [erratumUnifTrans] at hb) hne0
      exact add_pos_of_pos_of_nonneg (mul_pos (hμ_pos 0) hpos0)
        (mul_nonneg (hμ_pos 1).le (hkl_row_nn 1))
    · have hpos1 : 0 < discreteKLDiv (p_tilt 1) (erratumUnifTrans 1) :=
        PaperLib.InformationTheory.discreteKLDiv_pos_of_ne (hrowp 1) (hrowP 1)
          (fun b hb ↦ by simp [erratumUnifTrans] at hb) hne1
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hμ_pos 0).le (hkl_row_nn 0))
        (mul_pos (hμ_pos 1) hpos1)
  have heq_temp := discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist_eq hπ hP
    erratumAsymReward (Real.log 2) 1 1
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hdiff :
      discreteKLDiv
        (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
        (markovSeqDist erratumUnifInit erratumUnifTrans 1) -
        Real.log 2 * expectedReward
          (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
          (decomposedReward erratumAsymReward 1) -
        Real.log (erratumUnifInit ⬝ᵥ
          ((tiltedTransitionMatrix erratumUnifTrans erratumAsymReward (Real.log 2) ^ 1) *ᵥ
            (1 : Fin 2 → ℝ))) =
        discreteKLDiv
          (bestOfNMarkovSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward 1 1)
          (tiltedSeqDist erratumUnifInit erratumUnifTrans erratumAsymReward (Real.log 2) 1) -
          2 * Real.log 3 := by
    rw [heq_temp, hZ]
    ring
  refine ⟨⟨hπ, hP, hP_prim, hstat⟩, hr_pos, hβ_pos, hseq_kl, hedge_kl, hdiff, ?_⟩
  rw [hdiff]
  linarith

end EqTempErratum

/-! ### 2. Appendix L (`appendices_content.tex`, lines 362 & 390): `b ≤ 0` and KL sign -/

section AppendixLErratum

/-- **Counterexample to Appendix L (`appendices_content.tex`, line 362)**: in Example 2.1 on
`(0, 1]` with `N = 2` (`n = 1` in 0-indexed notation), `β = 1`, and `b = -1`, `q^{best}_{2, 1}`
and `q_1` agree `Q`-almost everywhere, yet `(1 / β) * log (N * A_β) = -1 < 0`. -/
theorem erratum_appendixL_b_nonpos_counterexample :
    contBestOfNMeasure uniformUnitMeasure (logReward 1 1 (-1)) 1 =
      contTiltedMeasure uniformUnitMeasure (logReward 1 1 (-1)) 1 ∧
    (1 : ℝ)⁻¹ * Real.log (((1 + 1 : ℕ) : ℝ) *
      contTiltedNorm uniformUnitMeasure (logReward 1 1 (-1)) 1) = -1 := by
  refine ⟨example2_1_contBestOfNMeasure_eq le_rfl zero_lt_one (-1), ?_⟩
  rw [example2_1_contTiltedNorm zero_lt_one (-1)]
  push_cast
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_cancel₀ _ h2, Real.log_exp]
  norm_num

/-- **Counterexample to Appendix L (`appendices_content.tex`, line 390)**: for `N = 2` (`n = 1`
in 0-indexed notation) in Example 2.1, `(klDiv q_β Q).toReal = log 2 - 1 / 2`, whereas the
printed expression `log N + (N - 1) / N` evaluates to `log 2 + 1 / 2`. -/
theorem erratum_appendixL_kl_sign_counterexample :
    (klDiv (contTiltedMeasure uniformUnitMeasure (logReward 1 1 0) 1)
      uniformUnitMeasure).toReal = Real.log 2 - 1 / 2 ∧
    Real.log 2 - 1 / 2 ≠ Real.log 2 + 1 / 2 := by
  refine ⟨?_, by linarith⟩
  have h := example2_1_toReal_klDiv_prior (n := 1) le_rfl zero_lt_one 0
  norm_num at h
  exact h

end AppendixLErratum

/-! ### 3. Appendix M (`appendices_content.tex`, line 414): denominator `d` vs. `d^n` -/

section AppendixMErratum

/-- **Counterexample to Appendix M (`appendices_content.tex`, line 414)**: for `d = 2`, `n = 2`,
and `i = 2` (index `1 : Fin 2`), `q^{best}_{2, 1}(y_2) = (2^2 - 1^2) / 2^2 = 3 / 4`, whereas
the misprinted `(2^2 - 1^2) / 2` equals `3 / 2`. -/
theorem erratum_appendixM_denom_counterexample :
    bestOfNDist (uniformGridDist 2) (discreteLogReward 0 1 2 2) 1 ⟨1, by omega⟩ = 3 / 4 ∧
    (((2 : ℝ) ^ 2 - (1 : ℝ) ^ 2) / 2 : ℝ) = 3 / 2 := by
  refine ⟨?_, by norm_num⟩
  rw [bestOfNDist_uniformGridDist 0 zero_lt_one (by omega) ⟨1, by omega⟩]
  norm_num

end AppendixMErratum

end Papers.arxiv_2610_01828
