module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26263.Defs
public import Papers.arxiv_2604_26263.NoncommFPS
public import Papers.arxiv_2604_26263.QShiftAlgebra
public import Papers.arxiv_2604_26263.QShiftProtocol
public import Papers.arxiv_2604_26263.QDrift
public import Papers.arxiv_2604_26263.QuasiProbVariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CslibFrontier.Foundations.Quantum.Pauli

import Papers.arxiv_2604_26263.DiagSubst
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit qSHIFT Examples (Appendix C) and 6-Qubit 1D TFIM Benchmark (Section 4)

This module formalizes all four explicit closed-form qSHIFT distributions in Appendix C of
Lee & Choi (`arXiv:2604.26263`) and the 6-qubit 1D transverse-field Ising model (TFIM) benchmark
in Section 4:

- **Appendix C.1 (`main.tex:627–660`)**: general `(N, r = 1)` closed form and explicit
  `(L = 2, N = 2, r = 1)` round-1 and round-2 adaptive distributions (`p_i = h_i / λ`,
  `p_i^{(i)} = (h_i - h_j) / λ`, `p_j^{(i)} = 2 h_j / λ`) with `O(|t|^3)` two-round accuracy.
- **Appendix C.2 & Section 4 Eq. (227–230) (`main.tex:225–232, 662–685`)**: exact
  `(L = 2, N = 2, r = 2)` solution `p_{11} = h_1(h_1 - h_2)/λ^2`, `p_{12} = p_{21} = 2 h_1 h_2/λ^2`,
  `p_{22} = h_2(h_2 - h_1)/λ^2`, proof that `h_1 > h_2 > 0` forces `p_{22} < 0` and `Z(p) > 1`,
  and a concrete counterexample refuting the missing factor of `2` in Section 4 Eq. (228).
- **Appendix C.3 (`main.tex:687–725`)**: exact `(L = 2, N = 3, r = 2)` second-round adaptive
  solution `p^{(i)}_{ab}` satisfying all seven linear equations (`main.tex:710–716`) and closed-form
  formulas (`main.tex:721–724`).
- **Appendix C.4 & Section 4 Eq. (236–240) (`main.tex:234–242, 727–777`)**: exact
  `(L = 2, N = 3, r = 3)` 8-tuple solution `p_{iii}, p_{ijj}, p_{iij}, p_{iji}` proved equal to
  `qshiftQuasiProb` via uniqueness (`qshiftQuasiProb_unique_of_deg_eq`) and verified against all
  equations (`main.tex:747–768`).
- **Section 4 Benchmark (`main.tex:213–243`)**: 6-qubit 1D TFIM on `EuclideanSpace ℂ (Fin 6 → Bool)`
  (64-dimensional Hilbert space) built from `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`,
  with `(h_1, h_2) = (1, 1/10)`, non-commutativity `[H_1, H_2] ≠ 0`, exact `(2, 2)` and `(3, 3)`
  quasi-probability distributions (`Z = 139/121 > 1`), and joint non-degenerate instantiation of
  qDRIFT `O(t^2)` and `(N, r)`-qSHIFT `O(|t|^{r+1})` error scalings.

## Main definitions

* `Papers.arxiv_2604_26263.qshiftC4Formula`
* `Papers.arxiv_2604_26263.SixQubitSpace`
* `Papers.arxiv_2604_26263.siteOpMatrix`
* `Papers.arxiv_2604_26263.pauliXAt`
* `Papers.arxiv_2604_26263.pauliZAt`
* `Papers.arxiv_2604_26263.tfim6H1`
* `Papers.arxiv_2604_26263.tfim6H2`
* `Papers.arxiv_2604_26263.tfim6Obs`
* `Papers.arxiv_2604_26263.tfim6Ham`
* `Papers.arxiv_2604_26263.tfim6State`

## Main results

* `Papers.arxiv_2604_26263.qshift_r1_closed_form`
* `Papers.arxiv_2604_26263.appendix_c1_round1`
* `Papers.arxiv_2604_26263.appendix_c1_round2`
* `Papers.arxiv_2604_26263.appendix_c1_multiround_error_isBigO`
* `Papers.arxiv_2604_26263.appendix_c2_probs`
* `Papers.arxiv_2604_26263.appendix_c2_eq678`
* `Papers.arxiv_2604_26263.appendix_c2_neg_weight_of_gt`
* `Papers.arxiv_2604_26263.sec4_eq228_missing_factor_two_counterexample`
* `Papers.arxiv_2604_26263.appendix_c3_probs`
* `Papers.arxiv_2604_26263.appendix_c3_eq710_716`
* `Papers.arxiv_2604_26263.appendix_c4_eq_qshiftQuasiProb`
* `Papers.arxiv_2604_26263.appendix_c4_eq747_768`
* `Papers.arxiv_2604_26263.tfim6Ham_noncomm`
* `Papers.arxiv_2604_26263.tfim6_qshift_r2_probs`
* `Papers.arxiv_2604_26263.tfim6_qshift_r3_probs`
* `Papers.arxiv_2604_26263.tfim6_simulation_scalings`
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Helper evaluations for `r = 1` and `r = 3` -/

private theorem expNegSeq_singleton_ex {L : ℕ} (a : Fin L) : expNegSeq [a] = expNegGen a := by
  have h1 : expSeq [a] = expGen a := by rw [expSeq_cons, expSeq_nil, fpsMul_one_right]
  calc
    expNegSeq [a] = fpsMul fpsOne (expNegSeq [a]) := (fpsMul_one_left _).symm
    _ = fpsMul (fpsMul (expNegGen a) (expGen a)) (expNegSeq [a]) := by rw [fpsMul_expNegGen_expGen]
    _ = fpsMul (expNegGen a) (fpsMul (expSeq [a]) (expNegSeq [a])) := by rw [fpsMul_assoc, h1]
    _ = expNegGen a := by rw [fpsMul_expSeq_expNegSeq, fpsMul_one_right]

private theorem expNegSeq_apply_nil_ex {L : ℕ} (hist : List (Fin L)) : expNegSeq hist [] = 1 := by
  have h := congr_fun (fpsMul_expSeq_expNegSeq hist) []
  simp only [fpsMul_apply, List.length_nil, Nat.zero_add, Finset.sum_range_one, List.take_nil,
    List.drop_nil, expSeq_apply_nil, one_mul, fpsOne_nil] at h
  exact h

private theorem expNegGen_apply_nil_ex {L : ℕ} (a : Fin L) : expNegGen a [] = 1 := by
  rw [← expNegSeq_singleton_ex, expNegSeq_apply_nil_ex]

private theorem expNegGen_apply_len1_ex {L : ℕ} (a i : Fin L) :
    expNegGen a [i] = if i = a then -1 else 0 := by
  have h := congr_fun (fpsMul_expGen_expNegGen a) [i]
  rw [fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expGen_apply, List.all_nil, List.all_cons, Bool.and_true, beq_iff_eq, ↓reduceIte,
    List.length_nil, List.length_singleton, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, expNegGen_apply_nil_ex, mul_one, fpsOne_cons] at h
  by_cases hia : i = a <;> simp only [hia, ↓reduceIte] at h ⊢ <;> linarith

private theorem expNegSeq_apply_len1_ex {L : ℕ} (hist : List (Fin L)) (i : Fin L) :
    expNegSeq hist [i] = -(hist.count i : ℝ) := by
  induction hist with
  | nil => simp [expNegSeq_nil]
  | cons a t ih =>
    have hcons : expNegSeq (a :: t) = fpsMul (expNegSeq t) (expNegGen a) := by
      rw [show a :: t = [a] ++ t from rfl, expNegSeq_append, expNegSeq_singleton_ex]
    rw [hcons, fpsMul_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      expNegSeq_apply_nil_ex, one_mul, ih, expNegGen_apply_nil_ex, mul_one,
      expNegGen_apply_len1_ex, List.count_cons, beq_iff_eq]
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

private theorem substDiag_cLog_len1 {L : ℕ} (F : NoncommFPS L) (i : Fin L) :
    substDiag cLog F [i] = F [i] := by
  rw [substDiag_apply, show ([i] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : ∑ u : Fin 0 → Fin L, F (List.ofFn u) * substWord cLog (List.ofFn u) [i] = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [List.ofFn_zero, substWord_nil]
  rw [h0, zero_add, Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
  · have hof : List.ofFn (fun _ : Fin 1 ↦ i) = [i] := by simp [List.ofFn_succ]
    rw [hof, substWord_eq_of_length_eq cLog_zero [i] [i] rfl]
    simp [cLog_succ]
  · intro u _ hu
    rw [substWord_eq_of_length_eq cLog_zero (List.ofFn u) [i] (by simp)]
    have hne : [i] ≠ List.ofFn u := by
      intro h
      rw [List.ofFn_succ, List.ofFn_zero] at h
      rcases List.cons.inj h with ⟨h0', _⟩
      apply hu; funext k; fin_cases k; exact h0'.symm
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Appendix C.1: `(L = 2, N = 2, r = 1)` (`main.tex:627–660`) -/

/-- General `(N, r = 1)` qSHIFT closed form for arbitrary `L` and prior history `hist`:
`p_j^{(hist)} = (1 + |hist|) y_j - #_{V_j}`. -/
theorem qshift_r1_closed_form {L : ℕ} (y : Fin L → ℝ) (hist : List (Fin L)) (j : Fin L) :
    qshiftQuasiProb y 1 hist ![j] =
      ((1 + hist.length : ℕ) : ℝ) * y j - (hist.count j : ℝ) := by
  have hof : List.ofFn (![j] : Fin 1 → Fin L) = [j] := by simp [List.ofFn_succ]
  rw [qshiftQuasiProb_eq, hof, substDiag_cLog_len1, fpsMul_apply,
    show ([j] : List (Fin L)).length = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
    expTarget_apply, List.length_nil, List.length_cons, List.map_cons, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one, Pi.smul_apply, smul_eq_mul,
    expNegSeq_apply_len1_ex, expNegSeq_apply_nil_ex]
  norm_num
  ring

/-- **Appendix C.1 Round 1 (`main.tex:636`)**: for `H = h_1 H_1 + h_2 H_2`, `λ = h_1 + h_2 ≠ 0`,
and `y_i = h_i / λ`, the round-1 probabilities of `(L = 2, N = 2, r = 1)`-qSHIFT are
`p_i = h_i / λ` and sum to `1`. -/
theorem appendix_c1_round1 {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) (i : Fin 2) :
    let y : Fin 2 → ℝ := fun k ↦ h k / (h 0 + h 1)
    qshiftQuasiProb y 1 [] ![i] = h i / (h 0 + h 1) ∧
      ∑ k : Fin 2, qshiftQuasiProb y 1 [] ![k] = 1 := by
  intro y
  refine ⟨?_, ?_⟩
  · rw [qshift_r1_closed_form]; simp [y]
  · simp only [Fin.sum_univ_two, qshift_r1_closed_form, List.length_nil, List.count_nil,
      Nat.cast_zero, sub_zero, y]
    field_simp [hlam]
    norm_num

/-- **Appendix C.1 Round 2 (`main.tex:652–653`)**: given first-round outcome `i ∈ Fin 2` and
`j ≠ i`, the round-2 adaptive distribution of `(L = 2, N = 2, r = 1)`-qSHIFT equals
`p_i^{(i)} = (h_i - h_j) / λ` and `p_j^{(i)} = 2 h_j / λ`, and satisfies all three equations of
`main.tex:652`. -/
theorem appendix_c1_round2 {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) {i j : Fin 2} (hij : i ≠ j) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    qshiftQuasiProb y 1 [i] ![i] = (h i - h j) / lam ∧
      qshiftQuasiProb y 1 [i] ![j] = 2 * h j / lam ∧
      qshiftQuasiProb y 1 [i] ![i] + qshiftQuasiProb y 1 [i] ![j] = 1 ∧
      (lam / 2) * (qshiftQuasiProb y 1 [i] ![i] + 1) = h i ∧
      (lam / 2) * qshiftQuasiProb y 1 [i] ![j] = h j := by
  intro lam y
  have hlam' : lam ≠ 0 := hlam
  have hsum : h i + h j = lam := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · change h 1 + h 0 = h 0 + h 1; ring
    · exact absurd rfl hij
  have hpi : qshiftQuasiProb y 1 [i] ![i] = (h i - h j) / lam := by
    rw [qshift_r1_closed_form]
    simp only [y, List.length_singleton, List.count_singleton_self]
    field_simp [hlam']
    push_cast
    linarith
  have hpj : qshiftQuasiProb y 1 [i] ![j] = 2 * h j / lam := by
    rw [qshift_r1_closed_form]
    have hcnt : ([i] : List (Fin 2)).count j = 0 := by
      simp [hij]
    simp only [y, List.length_singleton, hcnt, Nat.cast_zero, sub_zero]
    norm_num
    ring
  refine ⟨hpi, hpj, ?_, ?_, ?_⟩
  · rw [hpi, hpj]; field_simp [hlam']; linarith
  · rw [hpi]; field_simp [hlam']; linarith
  · rw [hpj]; field_simp [hlam']

/-- **Appendix C.1 Error Bound (`main.tex:659`)**: two-round `(N = 2, r = 1)`-qSHIFT achieves
`O(|t|^2)` accuracy — and in fact `O(|t|^3)` accuracy by odd-`r` even-`k` cancellation
(`qshiftMultiRoundEnsembleOp_leading_error_odd`). -/
theorem appendix_c1_multiround_error_isBigO {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    (H : HamiltonianSum A 2) (Q : A) :
    (fun t : ℝ ↦ qshiftMultiRoundEnsembleOp H 1 2 t Q -
        heisenbergConj (expUnitaryOp H.totalOp t) Q) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ 3) := by
  have hodd : Odd (1 : ℕ) := ⟨0, rfl⟩
  have h := qshiftMultiRoundEnsembleOp_leading_error_odd H hodd (by omega) (by omega : 1 ≤ 2) Q
  simpa only [show (2 : ℕ) % 2 ≠ 1 by decide, ↓reduceIte, sub_zero] using h

/-! ### Appendix C.2 & Section 4 Eq. (227–230): `(L = 2, N = 2, r = 2)` -/

/-- **Appendix C.2 Exact Solution (`main.tex:683`)**: for `H = h_1 H_1 + h_2 H_2`,
`λ = h_1 + h_2 ≠ 0`, and `y_i = h_i / λ`, the `(L = 2, N = 2, r = 2)`-qSHIFT probabilities equal
`p_{11} = h_1(h_1 - h_2)/λ^2`, `p_{12} = p_{21} = 2 h_1 h_2 / λ^2`,
`p_{22} = h_2(h_2 - h_1)/λ^2`. -/
theorem appendix_c2_probs {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    qshiftQuasiProb y 2 [] ![0, 0] = h 0 * (h 0 - h 1) / lam ^ 2 ∧
      qshiftQuasiProb y 2 [] ![0, 1] = 2 * h 0 * h 1 / lam ^ 2 ∧
      qshiftQuasiProb y 2 [] ![1, 0] = 2 * h 0 * h 1 / lam ^ 2 ∧
      qshiftQuasiProb y 2 [] ![1, 1] = h 1 * (h 1 - h 0) / lam ^ 2 := by
  intro lam y
  have hlam' : lam ≠ 0 := hlam
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qshift_r2_diag]
    simp only [y, List.length_nil, List.count_nil, Nat.cast_zero, sub_zero]
    field_simp [hlam']
    simp only [lam]; ring
  · rw [qshift_r2_offdiag y [] (by decide : (0 : Fin 2) ≠ 1)]
    simp only [y, List.length_nil, List.count_nil, histOrderedPairCount_nil, Nat.cast_zero,
      mul_zero, sub_zero, add_zero]
    field_simp [hlam']
    ring
  · rw [qshift_r2_offdiag y [] (by decide : (1 : Fin 2) ≠ 0)]
    simp only [y, List.length_nil, List.count_nil, histOrderedPairCount_nil, Nat.cast_zero,
      mul_zero, sub_zero, add_zero]
    field_simp [hlam']
    ring
  · rw [qshift_r2_diag]
    simp only [y, List.length_nil, List.count_nil, Nat.cast_zero, sub_zero]
    field_simp [hlam']
    simp only [lam]; ring

/-- **Appendix C.2 Eq. (678) (`main.tex:678`)**: direct verification that the
`(L = 2, N = 2, r = 2)` solution satisfies all four equations of `main.tex:678`. -/
theorem appendix_c2_eq678 {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    let p00 := qshiftQuasiProb y 2 [] ![0, 0]
    let p01 := qshiftQuasiProb y 2 [] ![0, 1]
    let p10 := qshiftQuasiProb y 2 [] ![1, 0]
    let p11 := qshiftQuasiProb y 2 [] ![1, 1]
    p00 + p01 + p10 + p11 = 1 ∧
      lam * p00 + (lam / 2) * (p10 + p01) = h 0 ∧
      lam * p11 + (lam / 2) * (p10 + p01) = h 1 ∧
      2 * (lam / 2) ^ 2 * p01 = h 0 * h 1 ∧
      2 * (lam / 2) ^ 2 * p10 = h 0 * h 1 := by
  intro lam y p00 p01 p10 p11
  obtain ⟨h00, h01, h10, h11⟩ := appendix_c2_probs hlam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p00, p01, p10, p11, y, lam]
    rw [h00, h01, h10, h11]; field_simp [hlam]; ring
  · dsimp only [p00, p01, p10, y, lam]
    rw [h00, h01, h10]; field_simp [hlam]; ring
  · dsimp only [p01, p10, p11, y, lam]
    rw [h01, h10, h11]; field_simp [hlam]; ring
  · dsimp only [p01, y, lam]
    rw [h01]; field_simp [hlam]
  · dsimp only [p10, y, lam]
    rw [h10]; field_simp [hlam]

/-- **Section 4 Negative Quasi-Probability (`main.tex:232`)**: whenever `h_1 > h_2 > 0`,
`(L = 2, N = 2, r = 2)`-qSHIFT has `p_{22} < 0` and strict quasi-probability norm `Z(p) > 1`. -/
theorem appendix_c2_neg_weight_of_gt {h : Fin 2 → ℝ} (h1_pos : 0 < h 1) (hgt : h 1 < h 0) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    qshiftQuasiProb y 2 [] ![1, 1] < 0 ∧
      1 < quasiProbNorm (qshiftQuasiProb y 2 []) := by
  intro lam y
  have hlam_pos : 0 < lam := by simp only [lam]; linarith
  have hlam : lam ≠ 0 := ne_of_gt hlam_pos
  have hlam0 : h 0 + h 1 ≠ 0 := hlam
  obtain ⟨_, _, _, h11⟩ := appendix_c2_probs hlam0
  have hneg : qshiftQuasiProb y 2 [] ![1, 1] < 0 := by
    dsimp only [y, lam]
    rw [h11]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1_pos (by linarith))
      (sq_pos_of_pos hlam_pos)
  have hy_sum : ∑ k : Fin 2, y k = 1 := by
    simp only [Fin.sum_univ_two, y, lam]
    field_simp [hlam0]
  have hsum1 : ∑ s : Fin 2 → Fin 2, qshiftQuasiProb y 2 [] s = 1 :=
    qshiftQuasiProb_sum_eq_one hy_sum []
  have hZ_gt : 1 < quasiProbNorm (qshiftQuasiProb y 2 []) := by
    have hge : 1 ≤ quasiProbNorm (qshiftQuasiProb y 2 []) := one_le_quasiProbNorm hsum1
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      have hnn := (quasiProbNorm_eq_one_iff hsum1).mp heq.symm ![1, 1]
      linarith
  exact ⟨hneg, hZ_gt⟩

/-- **Concrete Witness Refuting Literal Section 4 Eq. (228) (`main.tex:227–230`)**:
at the paper's TFIM parameters `(h_1, h_2) = (1, 1/10)` (`λ = 11/10`), literal Eq. (227–230)
omits the factor of `2` in `p_{12} = p_{21} = h_1 h_2 / λ^2 = 10/121`, so its four probabilities
sum to `101/121 ≠ 1` and disagree with the true Appendix C.2 Eq. (683) value
`p_{12} = 2 h_1 h_2 / λ^2 = 20/121`. -/
theorem sec4_eq228_missing_factor_two_counterexample :
    let h : Fin 2 → ℝ := ![1, 1 / 10]
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    let pLit00 : ℝ := h 0 / lam * ((h 0 - h 1) / lam)
    let pLit01 : ℝ := h 0 / lam * (h 1 / lam)
    let pLit10 : ℝ := h 0 / lam * (h 1 / lam)
    let pLit11 : ℝ := h 1 / lam * ((h 1 - h 0) / lam)
    pLit00 + pLit01 + pLit10 + pLit11 = 101 / 121 ∧
      pLit00 + pLit01 + pLit10 + pLit11 ≠ 1 ∧
      qshiftQuasiProb y 2 [] ![0, 1] = 20 / 121 ∧
      qshiftQuasiProb y 2 [] ![0, 1] ≠ pLit01 := by
  intro h lam y pLit00 pLit01 pLit10 pLit11
  have hlam : h 0 + h 1 ≠ 0 := by norm_num [h]
  obtain ⟨_, h01, _, _⟩ := appendix_c2_probs hlam
  have hsum : pLit00 + pLit01 + pLit10 + pLit11 = 101 / 121 := by
    norm_num [pLit00, pLit01, pLit10, pLit11, lam, h]
  have htrue : qshiftQuasiProb y 2 [] ![0, 1] = 20 / 121 := by
    rw [h01]; norm_num [lam, h]
  have hlit01 : pLit01 = 10 / 121 := by norm_num [pLit01, lam, h]
  refine ⟨hsum, by linarith, htrue, by linarith⟩

/-! ### Appendix C.3: `(L = 2, N = 3, r = 2)` (`main.tex:687–725`) -/

/-- **Appendix C.3 Exact Solution (`main.tex:721–724`)**:
for `H = h_1 H_1 + h_2 H_2`, `λ = h_1 + h_2 ≠ 0`, `y_k = h_k / λ`, and first-round outcome
`i ∈ Fin 2` with `j ≠ i`, the round-2 adaptive distribution
`p^{(i)}_{ab} := qshiftQuasiProb y 2 [i] ![a, b]` (with outer-to-inner ordering `[a, b, i]`,
matching `main.tex:693`) recovers all four closed-form equations of `main.tex:721–724`. -/
theorem appendix_c3_probs {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) {i j : Fin 2} (hij : i ≠ j) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    let p : Fin 2 → Fin 2 → ℝ := fun a b ↦ qshiftQuasiProb y 2 [i] ![a, b]
    p i i = (1 / 2) * (3 / lam) ^ 2 * ((9 * h i ^ 2 + 2 * lam ^ 2 - 9 * lam * h i) / 9) ∧
      p j j = (1 / 2) * (3 / lam) ^ 2 * ((3 * h j ^ 2 - lam * h j) / 3) ∧
      p i j = (1 / 2) * (3 / lam) ^ 2 * (h i * h j) ∧
      p j i = (1 / 2) * (3 / lam) ^ 2 * (h i * h j - (2 / 3) * lam * h j) := by
  intro lam y p
  have hlam' : lam ≠ 0 := hlam
  have hcnt_j : ([i] : List (Fin 2)).count j = 0 := by simp [hij]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [p]
    rw [qshift_r2_diag]
    simp only [y, List.length_singleton, List.count_singleton_self]
    field_simp [hlam']
    ring
  · dsimp only [p]
    rw [qshift_r2_diag]
    simp only [y, List.length_singleton, hcnt_j, Nat.cast_zero, sub_zero]
    field_simp [hlam']
    ring
  · dsimp only [p]
    rw [qshift_r2_offdiag y [i] hij]
    simp only [y, List.length_singleton, hcnt_j, histOrderedPairCount_cons,
      histOrderedPairCount_nil, hij, ↓reduceIte, add_zero, Nat.cast_zero,
      mul_zero, sub_zero]
    field_simp [hlam']
    ring
  · dsimp only [p]
    rw [qshift_r2_offdiag y [i] hij.symm]
    simp only [y, List.length_singleton, List.count_singleton_self, histOrderedPairCount_cons,
      histOrderedPairCount_nil, List.count_nil, ↓reduceIte, add_zero, Nat.cast_zero, Nat.cast_one,
      mul_one]
    field_simp [hlam']
    ring

/-- **Appendix C.3 Linear System (`main.tex:710–716`)**:
direct verification that `p^{(i)}_{ab} = qshiftQuasiProb y 2 [i] ![a, b]` satisfies all seven
order-matching equations of `main.tex:710–716`. -/
theorem appendix_c3_eq710_716 {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) {i j : Fin 2} (hij : i ≠ j) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    let p : Fin 2 → Fin 2 → ℝ := fun a b ↦ qshiftQuasiProb y 2 [i] ![a, b]
    let Si : ℝ := (p i i + p i i) + (p i j + p j i)
    let Sj : ℝ := (p j i + p i j) + (p j j + p j j)
    (p i i + p i j + p j i + p j j = 1) ∧
      ((lam / 3) * (Si + 1) = h i) ∧
      ((lam / 3) * Sj = h j) ∧
      ((lam / 3) ^ 2 * (Si + 1 + (2 * Si + 2 * p i i)) = h i ^ 2) ∧
      ((lam / 3) ^ 2 * (Sj + 2 * p j j) = h j ^ 2) ∧
      ((lam / 3) ^ 2 * (2 * p i j) = h i * h j) ∧
      ((lam / 3) ^ 2 * (2 * Sj + 2 * p j i) = h i * h j) := by
  intro lam y p Si Sj
  have hsum : h i + h j = lam := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · change h 1 + h 0 = h 0 + h 1; ring
    · exact absurd rfl hij
  obtain ⟨hii, hjj, hij_eq, hji_eq⟩ := appendix_c3_probs hlam hij
  dsimp only at hii hjj hij_eq hji_eq
  have hhj : h j = h 0 + h 1 - h i := by simp only [lam] at hsum; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p, y, lam]; rw [hii, hij_eq, hji_eq, hjj, hhj]; field_simp [hlam]; ring
  · dsimp only [Si, p, y, lam]; rw [hii, hij_eq, hji_eq, hhj]; field_simp [hlam]; ring
  · dsimp only [Sj, p, y, lam]; rw [hij_eq, hji_eq, hjj, hhj]; field_simp [hlam]; ring
  · dsimp only [Si, p, y, lam]; rw [hii, hij_eq, hji_eq, hhj]; field_simp [hlam]; ring
  · dsimp only [Sj, p, y, lam]; rw [hij_eq, hji_eq, hjj, hhj]; field_simp [hlam]; ring
  · dsimp only [p, y, lam]; rw [hij_eq]; field_simp [hlam]
  · dsimp only [Sj, p, y, lam]; rw [hij_eq, hji_eq, hjj, hhj]; field_simp [hlam]; ring

/-! ### Appendix C.4 & Section 4 Eq. (236–240): `(L = 2, N = 3, r = 3)` -/

/-- Closed-form `(L = 2, N = 3, r = 3)`-qSHIFT quasi-probability distribution
(Section 4 Eq. (236–240) and Appendix C.4, `main.tex:236–240, 773–776`):
with `u_k = 3 h_k / (h_0 + h_1)`:
- `p_{iii} = (1/6) u_i^3 - (1/2) u_i^2 + (1/3) u_i`,
- `p_{ijj} = (1/6) u_i u_j^2 - (1/4) u_i u_j`,
- `p_{iij} = (1/6) u_i^2 u_j - (1/4) u_i u_j`,
- `p_{iji} = (1/6) u_i^2 u_j` (`i ≠ j`). -/
noncomputable def qshiftC4Formula (h : Fin 2 → ℝ) (s : Fin 3 → Fin 2) : ℝ :=
  let u : Fin 2 → ℝ := fun k ↦ 3 * h k / (h 0 + h 1)
  if s 0 = s 1 ∧ s 1 = s 2 then
    (1 / 6) * (u (s 0)) ^ 3 - (1 / 2) * (u (s 0)) ^ 2 + (1 / 3) * u (s 0)
  else if s 1 = s 2 then
    (1 / 6) * u (s 0) * (u (s 1)) ^ 2 - (1 / 4) * u (s 0) * u (s 1)
  else if s 0 = s 1 then
    (1 / 6) * (u (s 0)) ^ 2 * u (s 2) - (1 / 4) * u (s 0) * u (s 2)
  else
    (1 / 6) * (u (s 0)) ^ 2 * u (s 1)

private theorem sum_fin3_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    ∑ s : Fin 3 → Fin 2, f s =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  have hbij : ∑ s : Fin 3 → Fin 2, f s =
      ∑ p : (Fin 2 × Fin 2) × Fin 2, f ![p.1.1, p.1.2, p.2] := by
    refine Finset.sum_nbij' (fun s ↦ ((s 0, s 1), s 2)) (fun p ↦ ![p.1.1, p.1.2, p.2])
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun s _ ↦ by funext j; fin_cases j <;> rfl)
      (fun p _ ↦ by ext <;> rfl)
      (fun s _ ↦ by
        have hfun : ![s 0, s 1, s 2] = s := by funext j; fin_cases j <;> rfl
        rw [hfun])
  rw [hbij, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  abel

private theorem expSeq_len3_apply {L : ℕ} (a b c : Fin L) (w : List (Fin L)) :
    expSeq [a, b, c] w =
      ∑ k ∈ Finset.range (w.length + 1),
        (∑ m ∈ Finset.range ((w.take k).length + 1),
          (if ((w.take k).take m).all (· == a) then (((w.take k).take m).length.factorial : ℝ)⁻¹
            else 0) *
          (if ((w.take k).drop m).all (· == b) then (((w.take k).drop m).length.factorial : ℝ)⁻¹
            else 0)) *
        (if (w.drop k).all (· == c) then ((w.drop k).length.factorial : ℝ)⁻¹ else 0) := by
  rw [expSeq_cons, expSeq_cons, expSeq_cons, expSeq_nil, fpsMul_one_right, ← fpsMul_assoc,
    fpsMul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fpsMul_apply, expGen_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ by rw [expGen_apply, expGen_apply]

/-- **Appendix C.4 & Section 4 Eq. (236–240) Exact Solution (`main.tex:236–240, 773–776`)**:
for any `h : Fin 2 → ℝ` with `λ = h 0 + h 1 ≠ 0` and `y k = h k / λ`, the unique
`(L = 2, N = 3, r = 3)`-qSHIFT quasi-probability distribution `qshiftQuasiProb y 3 []` coincides
pointwise with `qshiftC4Formula h`. -/
theorem appendix_c4_eq_qshiftQuasiProb {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) :
    let y : Fin 2 → ℝ := fun k ↦ h k / (h 0 + h 1)
    qshiftQuasiProb y 3 [] = qshiftC4Formula h := by
  intro y
  have hy_sum : ∑ k : Fin 2, y k = 1 := by
    simp only [Fin.sum_univ_two, y]
    field_simp [hlam]
  symm
  refine qshiftQuasiProb_unique_of_deg_eq (L := 2) (r := 3) (by omega) hy_sum []
    (qshiftC4Formula h) ?_
  intro w hw
  rw [expSeq_nil, fpsMul_one_right]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_fin3_fin2]
  have hof3 : ∀ a b c : Fin 2, List.ofFn (![a, b, c] : Fin 3 → Fin 2) = [a, b, c] := fun a b c ↦ by
    simp [List.ofFn_succ]
  simp_rw [hof3]
  rcases w with _ | ⟨x, _ | ⟨y', _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hw
  fin_cases x <;> fin_cases y' <;> fin_cases z <;>
    simp only [qshiftC4Formula, expSeq_len3_apply, expTarget_apply, List.length_nil,
      List.length_cons, Finset.sum_range_succ, List.take_zero, List.drop_zero,
      List.take_succ_cons, List.drop_succ_cons, List.all_nil, List.all_cons,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, y] <;>
    norm_num <;>
    field_simp [hlam] <;>
    ring

/-- **Appendix C.4 Linear System (`main.tex:747–768`)**:
direct verification that `p := qshiftQuasiProb y 3 []` satisfies the normalization and degree-1,
degree-2, and degree-3 equations of `main.tex:747–768` for `i ≠ j ∈ Fin 2`. -/
theorem appendix_c4_eq747_768 {h : Fin 2 → ℝ} (hlam : h 0 + h 1 ≠ 0) {i j : Fin 2} (hij : i ≠ j) :
    let lam : ℝ := h 0 + h 1
    let y : Fin 2 → ℝ := fun k ↦ h k / lam
    let p : (Fin 3 → Fin 2) → ℝ := qshiftQuasiProb y 3 []
    let u : Fin 2 → ℝ := fun k ↦ 3 * h k / lam
    (∑ s : Fin 3 → Fin 2, p s = 1) ∧
      (p ![i, i, i] = (1 / 6) * (u i) ^ 3 - (1 / 2) * (u i) ^ 2 + (1 / 3) * u i) ∧
      (p ![i, j, j] = (1 / 6) * u i * (u j) ^ 2 - (1 / 4) * u i * u j) ∧
      (p ![i, i, j] = (1 / 6) * (u i) ^ 2 * u j - (1 / 4) * u i * u j) ∧
      (p ![i, j, i] = (1 / 6) * (u i) ^ 2 * u j) ∧
      ((lam / 3) * (3 * p ![i, i, i] + 2 * (p ![i, i, j] + p ![i, j, i] + p ![j, i, i]) +
        (p ![i, j, j] + p ![j, i, j] + p ![j, j, i])) = h i) ∧
      (2 * (lam / 3) ^ 2 * (p ![i, j, i] + p ![i, j, j] + p ![i, i, j] + p ![j, i, j] +
        p ![i, i, j] + p ![i, j, j]) = h i * h j) ∧
      (6 * (lam / 3) ^ 3 * p ![i, j, i] = h i * h j * h i) := by
  intro lam y p u
  have hp_eq : p = qshiftC4Formula h := appendix_c4_eq_qshiftQuasiProb hlam
  have hsum_y : ∑ k : Fin 2, y k = 1 := by
    simp only [Fin.sum_univ_two, y, lam]
    field_simp [hlam]
  have hnorm : ∑ s : Fin 3 → Fin 2, p s = 1 := qshiftQuasiProb_sum_eq_one hsum_y []
  refine ⟨hnorm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (fin_cases i <;> fin_cases j <;>
      [exact absurd rfl hij; skip; skip; exact absurd rfl hij] <;>
      rw [hp_eq] <;>
      dsimp only [u, lam] <;>
      simp only [qshiftC4Formula, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num <;>
      field_simp [hlam] <;>
      ring)

/-! ### Section 4 Benchmark: 6-Qubit 1D Transverse-Field Ising Model (`main.tex:213–243`) -/

/-- 64-dimensional Hilbert space `ℂ^{2^6}` of a 6-qubit register (`main.tex:219`). -/
abbrev SixQubitSpace : Type := EuclideanSpace ℂ (Fin 6 → Bool)

/-- Matrix of a single-qubit operator `M` acting on qubit `k ∈ Fin 6` and as identity on all other
5 qubits (`I ⊗ ⋯ ⊗ M_k ⊗ ⋯ ⊗ I`). -/
def siteOpMatrix (k : Fin 6) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ :=
  fun b c ↦ if (∀ j : Fin 6, j ≠ k → b j = c j) then M (b k) (c k) else 0

private theorem siteOpMatrix_isHermitian (k : Fin 6) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) : (siteOpMatrix k M).IsHermitian := by
  ext b c
  change star (siteOpMatrix k M c b) = siteOpMatrix k M b c
  unfold siteOpMatrix
  split_ifs with h1 h2 h2
  · exact hM.apply (b k) (c k)
  · exact absurd (fun j hj ↦ (h1 j hj).symm) h2
  · exact absurd (fun j hj ↦ (h2 j hj).symm) h1
  · exact star_zero ℂ

private theorem toCLM_isSelfAdjoint_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rw [IsSelfAdjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have hherm : M.conjTranspose = M := hM
  rw [hherm] at hadj
  have h1 : @inner ℂ (EuclideanSpace ℂ ι) _
      ((Matrix.toEuclideanLin M).toContinuousLinearMap x) y =
      @inner ℂ (EuclideanSpace ℂ ι) _ (Matrix.toEuclideanLin M x) y := rfl
  rw [h1, ← LinearMap.adjoint_inner_right, ← hadj]
  rfl

/-- Single-site Pauli-`X` operator `X_k` on qubit `k ∈ Fin 6`, lifted from
`Cslib.Quantum.pauliX`. -/
noncomputable def pauliXAt (k : Fin 6) : SixQubitSpace →L[ℂ] SixQubitSpace :=
  (Matrix.toEuclideanLin (siteOpMatrix k Cslib.Quantum.pauliX)).toContinuousLinearMap

/-- Single-site Pauli-`Z` operator `Z_k` on qubit `k ∈ Fin 6`, lifted from
`Cslib.Quantum.pauliZ`. -/
noncomputable def pauliZAt (k : Fin 6) : SixQubitSpace →L[ℂ] SixQubitSpace :=
  (Matrix.toEuclideanLin (siteOpMatrix k Cslib.Quantum.pauliZ)).toContinuousLinearMap

private theorem siteOpMatrix_mulVec (k : Fin 6) (M : Matrix Bool Bool ℂ) (v : SixQubitSpace)
    (b : Fin 6 → Bool) :
    (Matrix.mulVec (siteOpMatrix k M) v.ofLp) b =
      Matrix.mulVec M (fun x ↦ v.ofLp (Function.update b k x)) (b k) := by
  simp only [Matrix.mulVec, dotProduct]
  have hzero : ∀ c : Fin 6 → Bool, c ∉ ({Function.update b k false, Function.update b k true} :
      Finset (Fin 6 → Bool)) → siteOpMatrix k M b c * v.ofLp c = 0 := by
    intro c hc
    have hnot : ¬ (∀ j : Fin 6, j ≠ k → b j = c j) := by
      intro hcond
      apply hc
      have heq : c = Function.update b k (c k) := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]; exact (hcond j hjk).symm
      rw [heq]
      cases c k <;> simp
    simp [siteOpMatrix, hnot]
  rw [← Finset.sum_subset (Finset.subset_univ ({Function.update b k false,
    Function.update b k true} : Finset (Fin 6 → Bool))) (fun c _ hc ↦ hzero c hc)]
  have hne_ft : Function.update b k false ≠ Function.update b k true := by
    intro h
    have hk := congr_fun h k
    simp at hk
  rw [Finset.sum_pair hne_ft, Fintype.sum_bool]
  have hcond_f : ∀ j : Fin 6, j ≠ k → b j = Function.update b k false j := fun j hj ↦ by
    simp [Function.update_of_ne hj]
  have hcond_t : ∀ j : Fin 6, j ≠ k → b j = Function.update b k true j := fun j hj ↦ by
    simp [Function.update_of_ne hj]
  dsimp only [siteOpMatrix]
  rw [Function.update_self, Function.update_self]
  split_ifs
  ring

theorem pauliXAt_apply (k : Fin 6) (v : SixQubitSpace) (b : Fin 6 → Bool) :
    (pauliXAt k v).ofLp b = v.ofLp (Function.update b k (!b k)) := by
  change (Matrix.mulVec (siteOpMatrix k Cslib.Quantum.pauliX) v.ofLp) b = _
  rw [siteOpMatrix_mulVec, Cslib.Quantum.pauliX_mulVec]

theorem pauliZAt_apply (k : Fin 6) (v : SixQubitSpace) (b : Fin 6 → Bool) :
    (pauliZAt k v).ofLp b = (if b k then -1 else 1) * v.ofLp b := by
  change (Matrix.mulVec (siteOpMatrix k Cslib.Quantum.pauliZ) v.ofLp) b = _
  rw [siteOpMatrix_mulVec, Cslib.Quantum.pauliZ_mulVec]
  simp [Function.update_eq_self]

theorem pauliXAt_isSelfAdjoint (k : Fin 6) : IsSelfAdjoint (pauliXAt k) :=
  toCLM_isSelfAdjoint_of_isHermitian (siteOpMatrix_isHermitian k Cslib.Quantum.pauliX_isHermitian)

theorem pauliZAt_isSelfAdjoint (k : Fin 6) : IsSelfAdjoint (pauliZAt k) :=
  toCLM_isSelfAdjoint_of_isHermitian (siteOpMatrix_isHermitian k Cslib.Quantum.pauliZ_isHermitian)

theorem pauliZAt_comm (i j : Fin 6) : pauliZAt i * pauliZAt j = pauliZAt j * pauliZAt i := by
  ext v b
  simp only [mul_apply_eq_comp, pauliZAt_apply]
  ring

/-- Ising coupling Hamiltonian `H_1 = ∑_{i=1}^5 Z_i Z_{i+1}` (`main.tex:216`). -/
noncomputable def tfim6H1 : SixQubitSpace →L[ℂ] SixQubitSpace :=
  ∑ i : Fin 5, pauliZAt i.castSucc * pauliZAt i.succ

/-- Transverse-field Hamiltonian `H_2 = ∑_{i=1}^6 X_i` (`main.tex:217`). -/
noncomputable def tfim6H2 : SixQubitSpace →L[ℂ] SixQubitSpace :=
  ∑ i : Fin 6, pauliXAt i

/-- Total `Z`-magnetization observable `Q = ∑_{i=1}^6 Z_i` (`main.tex:221`). -/
noncomputable def tfim6Obs : SixQubitSpace →L[ℂ] SixQubitSpace :=
  ∑ i : Fin 6, pauliZAt i

theorem tfim6H1_isSelfAdjoint : IsSelfAdjoint tfim6H1 := by
  rw [IsSelfAdjoint, tfim6H1, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul, (pauliZAt_isSelfAdjoint i.succ).star_eq,
    (pauliZAt_isSelfAdjoint i.castSucc).star_eq, pauliZAt_comm]

theorem tfim6H2_isSelfAdjoint : IsSelfAdjoint tfim6H2 := by
  rw [IsSelfAdjoint, tfim6H2, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (pauliXAt_isSelfAdjoint i).star_eq

theorem tfim6Obs_isSelfAdjoint : IsSelfAdjoint tfim6Obs := by
  rw [IsSelfAdjoint, tfim6Obs, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (pauliZAt_isSelfAdjoint i).star_eq

/-- 6-qubit 1D transverse-field Ising model Hamiltonian `H = h_1 H_1 + h_2 H_2` with
`(h_1, h_2) = (1, 1/10)` (`main.tex:215–219`). -/
noncomputable def tfim6Ham : HamiltonianSum (SixQubitSpace →L[ℂ] SixQubitSpace) 2 where
  weights := ![1, 1 / 10]
  weights_pos := fun i ↦ by fin_cases i <;> norm_num
  terms := ![tfim6H1, tfim6H2]
  terms_selfAdjoint := fun i ↦ by
    fin_cases i
    · simpa using tfim6H1_isSelfAdjoint
    · simpa using tfim6H2_isSelfAdjoint

/-- Computational basis state `|000000⟩ ∈ SixQubitSpace`. -/
noncomputable def tfim6State : SixQubitSpace :=
  WithLp.toLp 2 (fun b : Fin 6 → Bool ↦ if b = fun _ ↦ false then (1 : ℂ) else 0)

theorem tfim6State_norm : ‖tfim6State‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ b : Fin 6 → Bool, ‖tfim6State.ofLp b‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin 6 ↦ false)]
    · simp [tfim6State]
    · intro b _ hb; simp [tfim6State, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

theorem tfim6Ham_totalWeight : tfim6Ham.totalWeight = 11 / 10 := by
  rw [HamiltonianSum.totalWeight_eq, Fin.sum_univ_two]
  norm_num [tfim6Ham]

private theorem sixQubit_ofLp_sum {ι : Type} (s : Finset ι) (f : ι → SixQubitSpace)
    (b : Fin 6 → Bool) : (∑ i ∈ s, f i).ofLp b = ∑ i ∈ s, (f i).ofLp b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- The 6-qubit TFIM Hamiltonian terms are genuinely non-commuting: `H_1 H_2 ≠ H_2 H_1`
(evaluated on `|000000⟩` at the single-flip component `|100000⟩`, where `H_1 H_2` yields `3`
while `H_2 H_1` yields `5`). -/
theorem tfim6Ham_noncomm : tfim6H1 * tfim6H2 ≠ tfim6H2 * tfim6H1 := by
  intro hcomm
  set b0 : Fin 6 → Bool := fun _ ↦ false
  set e0 : Fin 6 → Bool := Function.update b0 0 true
  have heval := congr_arg (fun T : SixQubitSpace →L[ℂ] SixQubitSpace ↦ (T tfim6State).ofLp e0) hcomm
  have hH1_apply : ∀ (v : SixQubitSpace) (b : Fin 6 → Bool),
      (tfim6H1 v).ofLp b =
        (∑ i : Fin 5, (if b i.castSucc then (-1 : ℂ) else 1) * (if b i.succ then -1 else 1)) *
          v.ofLp b := by
    intro v b
    rw [tfim6H1, FunLike.coe_sum, Finset.sum_apply, sixQubit_ofLp_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_apply_eq_comp, pauliZAt_apply, pauliZAt_apply]
    ring
  have hH2_apply : ∀ (v : SixQubitSpace) (b : Fin 6 → Bool),
      (tfim6H2 v).ofLp b = ∑ i : Fin 6, v.ofLp (Function.update b i (!b i)) := by
    intro v b
    rw [tfim6H2, FunLike.coe_sum, Finset.sum_apply, sixQubit_ofLp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ pauliXAt_apply i v b
  have hflip_e0 : ∀ i : Fin 6, Function.update e0 i (!e0 i) = b0 ↔ i = 0 := by
    intro i
    constructor
    · intro h
      by_contra hi
      have h0 := congr_fun h 0
      simp only [Function.update_of_ne (Ne.symm hi), e0, Function.update_self, b0] at h0
      exact Bool.noConfusion h0
    · intro hi
      subst hi
      funext j
      by_cases hj : j = 0
      · subst hj; simp [e0, b0]
      · simp [e0, b0, Function.update_of_ne hj]
  have hH2_state_e0 : (tfim6H2 tfim6State).ofLp e0 = 1 := by
    rw [hH2_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have h0 : Function.update e0 0 (!e0 0) = b0 := (hflip_e0 0).mpr rfl
      rw [h0]; simp [tfim6State, b0]
    · intro i _ hi
      have hne : Function.update e0 i (!e0 i) ≠ b0 := fun h ↦ hi ((hflip_e0 i).mp h)
      simp [tfim6State, b0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH1_e0_coeff :
      (∑ i : Fin 5, (if e0 i.castSucc then (-1 : ℂ) else 1) * (if e0 i.succ then -1 else 1)) =
        3 := by
    simp only [Fin.sum_univ_five, e0, b0]
    norm_num [Function.update]
  have hH1_b0_coeff :
      (∑ i : Fin 5, (if b0 i.castSucc then (-1 : ℂ) else 1) * (if b0 i.succ then -1 else 1)) =
        5 := by
    simp only [Fin.sum_univ_five, b0]
    norm_num
  have hlhs : ((tfim6H1 * tfim6H2) tfim6State).ofLp e0 = 3 := by
    rw [mul_apply_eq_comp, hH1_apply, hH1_e0_coeff, hH2_state_e0, mul_one]
  have hrhs : ((tfim6H2 * tfim6H1) tfim6State).ofLp e0 = 5 := by
    rw [mul_apply_eq_comp, hH2_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have h0 : Function.update e0 0 (!e0 0) = b0 := (hflip_e0 0).mpr rfl
      rw [h0, hH1_apply, hH1_b0_coeff]
      simp [tfim6State, b0]
    · intro i _ hi
      have hne : Function.update e0 i (!e0 i) ≠ b0 := fun h ↦ hi ((hflip_e0 i).mp h)
      rw [hH1_apply]
      simp [tfim6State, b0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs] at heval
  norm_num at heval

/-- Exact `(N = 2, r = 2)`-qSHIFT quasi-probability distribution and `ℓ¹` norm on the 6-qubit TFIM
(`(h_1, h_2) = (1, 1/10)`, `λ = 11/10`, `main.tex:224–232`):
`p_{00} = 90/121`, `p_{01} = p_{10} = 20/121`, `p_{11} = -9/121 < 0`, `Z(p) = 139/121 > 1`. -/
theorem tfim6_qshift_r2_probs :
    qshiftQuasiProb tfim6Ham.probWeight 2 [] ![0, 0] = 90 / 121 ∧
      qshiftQuasiProb tfim6Ham.probWeight 2 [] ![0, 1] = 20 / 121 ∧
      qshiftQuasiProb tfim6Ham.probWeight 2 [] ![1, 0] = 20 / 121 ∧
      qshiftQuasiProb tfim6Ham.probWeight 2 [] ![1, 1] = -(9 / 121) ∧
      quasiProbNorm (qshiftQuasiProb tfim6Ham.probWeight 2 []) = 139 / 121 := by
  have hy_eq : tfim6Ham.probWeight = fun k : Fin 2 ↦ tfim6Ham.weights k / (tfim6Ham.weights 0 +
      tfim6Ham.weights 1) := by
    funext k
    rw [HamiltonianSum.probWeight_eq, HamiltonianSum.totalWeight_eq, Fin.sum_univ_two]
  have hlam : tfim6Ham.weights 0 + tfim6Ham.weights 1 ≠ 0 := by norm_num [tfim6Ham]
  obtain ⟨h00, h01, h10, h11⟩ := appendix_c2_probs hlam
  rw [← hy_eq] at h00 h01 h10 h11
  have hv00 : qshiftQuasiProb tfim6Ham.probWeight 2 [] ![0, 0] = 90 / 121 := by
    rw [h00]; norm_num [tfim6Ham]
  have hv01 : qshiftQuasiProb tfim6Ham.probWeight 2 [] ![0, 1] = 20 / 121 := by
    rw [h01]; norm_num [tfim6Ham]
  have hv10 : qshiftQuasiProb tfim6Ham.probWeight 2 [] ![1, 0] = 20 / 121 := by
    rw [h10]; norm_num [tfim6Ham]
  have hv11 : qshiftQuasiProb tfim6Ham.probWeight 2 [] ![1, 1] = -(9 / 121) := by
    rw [h11]; norm_num [tfim6Ham]
  have hZ : quasiProbNorm (qshiftQuasiProb tfim6Ham.probWeight 2 []) = 139 / 121 := by
    rw [quasiProbNorm_eq]
    have hbij : ∑ s : Fin 2 → Fin 2, |qshiftQuasiProb tfim6Ham.probWeight 2 [] s| =
        ∑ p : Fin 2 × Fin 2, |qshiftQuasiProb tfim6Ham.probWeight 2 [] ![p.1, p.2]| := by
      refine Finset.sum_nbij' (fun s ↦ (s 0, s 1)) (fun p ↦ ![p.1, p.2])
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun s _ ↦ by funext j; fin_cases j <;> rfl)
        (fun p _ ↦ by ext <;> rfl)
        (fun s _ ↦ by
          have hfun : ![s 0, s 1] = s := by funext j; fin_cases j <;> rfl
          rw [hfun])
    rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hv00, hv01, hv10, hv11]
    norm_num
  exact ⟨hv00, hv01, hv10, hv11, hZ⟩

/-- Exact `(N = 3, r = 3)`-qSHIFT quasi-probability values on the 6-qubit TFIM
(`(h_1, h_2) = (1, 1/10)`, `u_0 = 30/11`, `u_1 = 3/11`, `main.tex:234–242`):
`p_{000} = 760/1331`, `p_{111} = 76/1331`, `p_{011} = -405/2662`,
`p_{100} = 405/2662`, `p_{001} = 405/2662`, `p_{110} = -405/2662`,
`p_{010} = 450/1331`, `p_{101} = 45/1331`. -/
theorem tfim6_qshift_r3_probs :
    qshiftQuasiProb tfim6Ham.probWeight 3 [] ![0, 0, 0] = 760 / 1331 ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![1, 1, 1] = 76 / 1331 ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![0, 1, 1] = -(405 / 2662) ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![1, 0, 0] = 405 / 2662 ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![0, 0, 1] = 405 / 2662 ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![1, 1, 0] = -(405 / 2662) ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![0, 1, 0] = 450 / 1331 ∧
      qshiftQuasiProb tfim6Ham.probWeight 3 [] ![1, 0, 1] = 45 / 1331 := by
  have hy_eq : tfim6Ham.probWeight = fun k : Fin 2 ↦ tfim6Ham.weights k / (tfim6Ham.weights 0 +
      tfim6Ham.weights 1) := by
    funext k
    rw [HamiltonianSum.probWeight_eq, HamiltonianSum.totalWeight_eq, Fin.sum_univ_two]
  have hlam : tfim6Ham.weights 0 + tfim6Ham.weights 1 ≠ 0 := by norm_num [tfim6Ham]
  have hc4 := appendix_c4_eq_qshiftQuasiProb hlam
  rw [← hy_eq] at hc4
  rw [hc4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [qshiftC4Formula, tfim6Ham, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    norm_num

/-- **Section 4 Benchmark Joint Non-Degenerate Witness (`main.tex:213–251`)**:
on the genuine 64-dimensional 6-qubit 1D TFIM (`tfim6Ham`, `tfim6Obs`, `tfim6State`) with
non-commuting Hamiltonian terms `tfim6H1 * tfim6H2 ≠ tfim6H2 * tfim6H1`,
- `(N = 2)`-qDRIFT has expectation-value error `O(t^2)`,
- `(N = 2, r = 2)`-qSHIFT has expectation-value error `O(|t|^3)`, and
- `(N = 3, r = 3)`-qSHIFT has expectation-value error `O(|t|^4)`. -/
theorem tfim6_simulation_scalings :
    ‖tfim6State‖ = 1 ∧
      IsSelfAdjoint tfim6Obs ∧
      tfim6H1 * tfim6H2 ≠ tfim6H2 * tfim6H1 ∧
      ((fun t : ℝ ↦
          expectVal tfim6State (heisenbergConj (expUnitaryOp tfim6Ham.totalOp t) tfim6Obs) -
          expectVal tfim6State (qdriftEnsembleOp tfim6Ham 2 t tfim6Obs)) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ t ^ 2)) ∧
      ((fun t : ℝ ↦
          expectVal tfim6State (heisenbergConj (expUnitaryOp tfim6Ham.totalOp t) tfim6Obs) -
          expectVal tfim6State (qshiftMultiRoundEnsembleOp tfim6Ham 2 1 t tfim6Obs)) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ |t| ^ 3)) ∧
      ((fun t : ℝ ↦
          expectVal tfim6State (heisenbergConj (expUnitaryOp tfim6Ham.totalOp t) tfim6Obs) -
          expectVal tfim6State (qshiftMultiRoundEnsembleOp tfim6Ham 3 1 t tfim6Obs)) =O[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ |t| ^ 4)) := by
  exact ⟨tfim6State_norm, tfim6Obs_isSelfAdjoint, tfim6Ham_noncomm,
    qdrift_expectVal_error_isBigO tfim6Ham (by omega) tfim6Obs tfim6State,
    qshiftMultiRoundEnsembleOp_expectVal_error_isBigO tfim6Ham (by omega) (by omega)
      tfim6Obs tfim6State,
    qshiftMultiRoundEnsembleOp_expectVal_error_isBigO tfim6Ham (by omega) (by omega)
      tfim6Obs tfim6State⟩

end Papers.arxiv_2604_26263
