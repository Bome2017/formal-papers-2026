module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Coding.CSS
public import Papers.arxiv_2606_22538.Defs
public import Papers.arxiv_2606_22538.HighAlphabet
public import Papers.arxiv_2606_22538.QutritBridgeEstimate

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2606.22538`)

This module constructs concrete, unconditional, non-degenerate joint-hypothesis witnesses for all
headline results of Yu-Xuan Zhang and Jing-Ling Chen, *"The Quantum Hamming Bound in Arbitrary
Local Dimension"* (`arXiv:2606.22538`, 2026):

* `Papers.arxiv_2606_22538.qutritShor9_witness`: the 9-qutrit Shor CSS code `[[9, 1, 3]]_3`
  satisfying all hypotheses of Theorem 1 (`nonbinary_quantum_hamming_bound`).
* `Papers.arxiv_2606_22538.binaryCSS4_witness`: the binary `[[4, 2, 2]]_2` CSS code satisfying
  the code hypotheses of Corollary 4 (`quantum_hamming_bound_arbitrary_dim`).
* `Papers.arxiv_2606_22538.highAlphabet_halfGap_witness`: the tuple `(t, Q, n, s) = (2, 16, 9, 3)`
  witnessing Theorem 2 (`highAlphabet_halfGap`).
* `Papers.arxiv_2606_22538.qutrit_bridge_estimate_witness`: the triple `(t, n, s) = (4, 17, 4)`
  witnessing Theorem 3 (`qutrit_bridge_estimate`).
-/

public section

namespace Papers.arxiv_2606_22538

private def qutritBlock0 : Fin 9 → ZMod 3 := fun i ↦ if i.val < 3 then 1 else 0
private def qutritBlock1 : Fin 9 → ZMod 3 := fun i ↦ if 3 ≤ i.val ∧ i.val < 6 then 1 else 0
private def qutritBlock2 : Fin 9 → ZMod 3 := fun i ↦ if 6 ≤ i.val then 1 else 0
private def qutritDualVec : Fin 9 → ZMod 3 := fun i ↦ if i.val % 3 = 0 then 1 else 0

private lemma qutritShor9_dec :
    ((qutritBlock0 - qutritBlock1) 0 + (qutritBlock0 - qutritBlock1) 3 +
      (qutritBlock0 - qutritBlock1) 6 = 0) ∧
    ((qutritBlock1 - qutritBlock2) 0 + (qutritBlock1 - qutritBlock2) 3 +
      (qutritBlock1 - qutritBlock2) 6 = 0) ∧
    (qutritBlock0 0 + qutritBlock0 3 + qutritBlock0 6 ≠ 0) ∧
    (qutritBlock0 0 = 1 ∧ qutritBlock1 0 = 0 ∧ qutritBlock2 0 = 0) ∧
    (qutritBlock0 3 = 0 ∧ qutritBlock1 3 = 1 ∧ qutritBlock2 3 = 0) ∧
    (qutritBlock0 6 = 0 ∧ qutritBlock1 6 = 0 ∧ qutritBlock2 6 = 1) ∧
    ((qutritBlock0 - qutritBlock1) 0 = 1 ∧ (qutritBlock1 - qutritBlock2) 0 = 0) ∧
    ((qutritBlock0 - qutritBlock1) 6 = 0 ∧ (qutritBlock1 - qutritBlock2) 6 = -1) ∧
    hammingNorm qutritBlock0 = 3 ∧
    (qutritBlock0 - qutritBlock1) ⬝ᵥ qutritDualVec = 0 ∧
    (qutritBlock1 - qutritBlock2) ⬝ᵥ qutritDualVec = 0 ∧
    qutritBlock0 ⬝ᵥ qutritDualVec ≠ 0 ∧
    hammingNorm qutritDualVec = 3 := by decide

/-- Classical subcode $C_1 = \mathrm{span}\{b_0 - b_1, b_1 - b_2\} \subset \mathbb{F}_3^9$ of the
9-qutrit Shor CSS code `[[9, 1, 3]]_3`. -/
def qutritShor9Sub : TauCeti.LinearCode (ZMod 3) (Fin 9) :=
  Submodule.span (ZMod 3) {qutritBlock0 - qutritBlock1, qutritBlock1 - qutritBlock2}

/-- Classical supercode $C_2 = \mathrm{span}\{b_0, b_1, b_2\} \subset \mathbb{F}_3^9$ of the
9-qutrit Shor CSS code `[[9, 1, 3]]_3`. -/
def qutritShor9Super : TauCeti.LinearCode (ZMod 3) (Fin 9) :=
  Submodule.span (ZMod 3) {qutritBlock0, qutritBlock1, qutritBlock2}

/-- **Non-degenerate joint-hypothesis witness for Theorem 1 (`thm:nonbinary`)**: the 9-qutrit
Shor CSS code `[[9, 1, 3]]_3` over `ZMod 3` on `Fin 9` satisfies all hypotheses of
`nonbinary_quantum_hamming_bound` with `q = 3`, `n = 9`, `K = 3 > 1`, `d = 3`, and `t = 1`. -/
theorem qutritShor9_witness :
    IsExactQuantumSubspaceCode (Coding.cssQuantumCode qutritShor9Sub qutritShor9Super) 3 3 ∧
      1 < (3 : ℕ) ∧ 3 ≤ Fintype.card (ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd := qutritShor9_dec
  have hsub : qutritShor9Sub ≤ qutritShor9Super := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hsum0 : ∀ x ∈ qutritShor9Sub, x 0 + x 3 + x 6 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun v _ ↦ v 0 + v 3 + v 6 = 0) ?_ ?_ ?_ ?_ hx
    · rintro v (rfl | rfl)
      · exact hd.1
      · exact hd.2.1
    · simp
    · intro u v _ _ hu hv
      have h0 : (u + v) 0 + (u + v) 3 + (u + v) 6 = (u 0 + u 3 + u 6) + (v 0 + v 3 + v 6) := by
        simp; ring
      rw [h0, hu, hv, add_zero]
    · intro a u _ hu
      have h0 : (a • u) 0 + (a • u) 3 + (a • u) 6 = a * (u 0 + u 3 + u 6) := by
        simp; ring
      rw [h0, hu, mul_zero]
  have hb0_mem : qutritBlock0 ∈ qutritShor9Super := Submodule.subset_span (by simp)
  have hb0_notmem : qutritBlock0 ∉ qutritShor9Sub := fun h ↦ hd.2.2.1 (hsum0 qutritBlock0 h)
  have hLt : qutritShor9Sub < qutritShor9Super :=
    lt_of_le_of_ne hsub (fun h ↦ hb0_notmem (h ▸ hb0_mem))
  have hfin2 : Module.finrank (ZMod 3) qutritShor9Super = 3 := by
    let f : Fin 3 → (Fin 9 → ZMod 3) := ![qutritBlock0, qutritBlock1, qutritBlock2]
    have hrange : Set.range f = {qutritBlock0, qutritBlock1, qutritBlock2} := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hli : LinearIndependent (ZMod 3) f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h3 := congrFun hg 3
      have h6 := congrFun hg 6
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h0 h3 h6
      have hq0 := hd.2.2.2.1
      have hq3 := hd.2.2.2.2.1
      have hq6 := hd.2.2.2.2.2.1
      rw [hq0.1, hq0.2.1, hq0.2.2] at h0
      rw [hq3.1, hq3.2.1, hq3.2.2] at h3
      rw [hq6.1, hq6.2.1, hq6.2.2] at h6
      fin_cases i
      · simpa using h0
      · simpa using h3
      · simpa using h6
    rw [qutritShor9Super, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hfin1 : Module.finrank (ZMod 3) qutritShor9Sub = 2 := by
    let f : Fin 2 → (Fin 9 → ZMod 3) := ![qutritBlock0 - qutritBlock1, qutritBlock1 - qutritBlock2]
    have hrange : Set.range f = {qutritBlock0 - qutritBlock1, qutritBlock1 - qutritBlock2} := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hli : LinearIndependent (ZMod 3) f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h6 := congrFun hg 6
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h6
      have hq0 := hd.2.2.2.2.2.2.1
      have hq6 := hd.2.2.2.2.2.2.2.1
      rw [hq0.1, hq0.2] at h0
      rw [hq6.1, hq6.2] at h6
      fin_cases i
      · simpa using h0
      · simpa using h6
    rw [qutritShor9Sub, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hXdist : ((qutritShor9Super : Set (Fin 9 → ZMod 3)) \
      qutritShor9Sub).hammingMinWeight = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinWeight_le (E := (qutritShor9Super : Set _) \ qutritShor9Sub)
        (x := qutritBlock0) ⟨hb0_mem, hb0_notmem⟩
      have hwt := hd.2.2.2.2.2.2.2.2.1
      omega
    · rw [Set.le_hammingMinWeight_iff (Submodule.coe_diff_nonempty_of_lt hLt)]
      intro x hx
      have hblk : x 0 = x 1 ∧ x 1 = x 2 ∧ x 3 = x 4 ∧ x 4 = x 5 ∧ x 6 = x 7 ∧ x 7 = x 8 := by
        refine Submodule.span_induction
          (p := fun v _ ↦ v 0 = v 1 ∧ v 1 = v 2 ∧ v 3 = v 4 ∧ v 4 = v 5 ∧ v 6 = v 7 ∧ v 7 = v 8)
          ?_ ?_ ?_ ?_ hx.1
        · rintro v (rfl | rfl | rfl) <;> simp [qutritBlock0, qutritBlock1, qutritBlock2]
        · simp
        · intro u v _ _ hu hv
          rcases hu with ⟨u01, u12, u34, u45, u67, u78⟩
          rcases hv with ⟨v01, v12, v34, v45, v67, v78⟩
          simp [u01, u12, u34, u45, u67, u78, v01, v12, v34, v45, v67, v78]
        · intro a u _ hu
          rcases hu with ⟨u01, u12, u34, u45, u67, u78⟩
          simp [u01, u12, u34, u45, u67, u78]
      have hne0 : x ≠ 0 := fun h ↦ hx.2 (h ▸ Submodule.zero_mem _)
      obtain ⟨i, hi⟩ : ∃ i : Fin 9, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (funext hall)
      rcases hblk with ⟨h01, h12, h34, h45, h67, h78⟩
      have hcard_of : ∀ S : Finset (Fin 9), S.card = 3 → (∀ j ∈ S, x j ≠ 0) → 3 ≤ hammingNorm x :=
        fun S hSc hSnz ↦ by
          calc 3 = S.card := hSc.symm
            _ ≤ hammingNorm x :=
              Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSnz j hj⟩
      by_cases h0 : x 0 ≠ 0
      · exact hcard_of {0, 1, 2} (by decide) (by intro j hj; fin_cases hj <;> simp_all)
      · by_cases h3 : x 3 ≠ 0
        · exact hcard_of {3, 4, 5} (by decide) (by intro j hj; fin_cases hj <;> simp_all)
        · by_cases h6 : x 6 ≠ 0
          · exact hcard_of {6, 7, 8} (by decide) (by intro j hj; fin_cases hj <;> simp_all)
          · push Not at h0 h3 h6
            fin_cases i <;> simp_all
  have hZdist : ((qutritShor9Sub.euclideanDual : Set (Fin 9 → ZMod 3)) \
      qutritShor9Super.euclideanDual).hammingMinWeight = 3 := by
    have hw_in : qutritDualVec ∈ qutritShor9Sub.euclideanDual := by
      rw [qutritShor9Sub, Submodule.mem_euclideanDual_span]
      rintro v (rfl | rfl)
      · exact hd.2.2.2.2.2.2.2.2.2.1
      · exact hd.2.2.2.2.2.2.2.2.2.2.1
    have hw_not : qutritDualVec ∉ qutritShor9Super.euclideanDual := by
      rw [qutritShor9Super, Submodule.mem_euclideanDual_span]
      intro h
      exact hd.2.2.2.2.2.2.2.2.2.2.2.1 (h (by simp))
    refine le_antisymm ?_ ?_
    · have hle := Set.hammingMinWeight_le
        (E := (qutritShor9Sub.euclideanDual : Set _) \ qutritShor9Super.euclideanDual)
        (x := qutritDualVec) ⟨hw_in, hw_not⟩
      have hwt := hd.2.2.2.2.2.2.2.2.2.2.2.2
      omega
    · rw [Set.le_hammingMinWeight_iff (Submodule.coe_euclideanDual_diff_nonempty_of_lt hLt)]
      intro x hx
      have hdual1 := (Submodule.mem_euclideanDual_span.mp hx.1)
      have hd01 : (qutritBlock0 - qutritBlock1) ⬝ᵥ x = 0 := hdual1 (by simp)
      have hd12 : (qutritBlock1 - qutritBlock2) ⬝ᵥ x = 0 := hdual1 (by simp)
      rw [sub_dotProduct, sub_eq_zero] at hd01 hd12
      have hnz0 : qutritBlock0 ⬝ᵥ x ≠ 0 := by
        intro h0
        apply hx.2
        rw [SetLike.mem_coe, qutritShor9Super, Submodule.mem_euclideanDual_span]
        rintro v (rfl | rfl | rfl)
        · exact h0
        · exact hd01.symm.trans h0
        · exact hd12.symm.trans (hd01.symm.trans h0)
      have hnz1 : qutritBlock1 ⬝ᵥ x ≠ 0 := by rw [← hd01]; exact hnz0
      have hnz2 : qutritBlock2 ⬝ᵥ x ≠ 0 := by rw [← hd12]; exact hnz1
      have hdot0 : qutritBlock0 ⬝ᵥ x = x 0 + x 1 + x 2 := by
        simp [dotProduct, Fin.sum_univ_succ, qutritBlock0]; ring
      have hdot1 : qutritBlock1 ⬝ᵥ x = x 3 + x 4 + x 5 := by
        simp [dotProduct, Fin.sum_univ_succ, qutritBlock1]; ring
      have hdot2 : qutritBlock2 ⬝ᵥ x = x 6 + x 7 + x 8 := by
        simp [dotProduct, Fin.sum_univ_succ, qutritBlock2]; ring
      have hex0 : ∃ i ∈ ({0, 1, 2} : Finset (Fin 9)), x i ≠ 0 := by
        by_contra h; push Not at h
        exact hnz0 (by rw [hdot0, h 0 (by decide), h 1 (by decide), h 2 (by decide)]; simp)
      have hex1 : ∃ i ∈ ({3, 4, 5} : Finset (Fin 9)), x i ≠ 0 := by
        by_contra h; push Not at h
        exact hnz1 (by rw [hdot1, h 3 (by decide), h 4 (by decide), h 5 (by decide)]; simp)
      have hex2 : ∃ i ∈ ({6, 7, 8} : Finset (Fin 9)), x i ≠ 0 := by
        by_contra h; push Not at h
        exact hnz2 (by rw [hdot2, h 6 (by decide), h 7 (by decide), h 8 (by decide)]; simp)
      rcases hex0 with ⟨i0, hi0m, hi0nz⟩
      rcases hex1 with ⟨i1, hi1m, hi1nz⟩
      rcases hex2 with ⟨i2, hi2m, hi2nz⟩
      have hne01 : i0 ≠ i1 := by fin_cases hi0m <;> fin_cases hi1m <;> decide
      have hne02 : i0 ≠ i2 := by fin_cases hi0m <;> fin_cases hi2m <;> decide
      have hne12 : i1 ≠ i2 := by fin_cases hi1m <;> fin_cases hi2m <;> decide
      have hcard : ({i0, i1, i2} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
          Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
      calc 3 = ({i0, i1, i2} : Finset (Fin 9)).card := hcard.symm
        _ ≤ hammingNorm x := Finset.card_le_card fun j hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hj with rfl | rfl | rfl <;> assumption
  have hdist : Coding.cssDistance qutritShor9Sub qutritShor9Super = 3 := by
    rw [Coding.cssDistance_def, hXdist, hZdist, min_self]
  have hqudit := (Coding.isExactQuditQuantumCode_iff.mp
    (Coding.isExactQuditQuantumCode_cssQuantumCode hLt)).1
  rw [hfin2, hfin1, hdist] at hqudit
  have hsubspace := isExactQuantumSubspaceCode_of_isQuditQuantumCode hqudit
  simp only [ZMod.card, show 3 - 2 = 1 by rfl, pow_one] at hsubspace
  exact ⟨hsubspace, by decide, by simp⟩

/-- **Non-degenerate joint-hypothesis witness for Corollary 4 (`cor:arbitrary`)**: the binary
`[[4, 2, 2]]_2` CSS code over `ZMod 2` on `Fin 4` satisfies the code hypotheses with `q = 2`,
`n = 4`, `K = 4 > 1`, and `d = 2`. -/
theorem binaryCSS4_witness :
    IsExactQuantumSubspaceCode
        (Coding.cssQuantumCode Coding.binaryCSSRep4 Coding.binaryCSSParity4) 4 2 ∧
      1 < (4 : ℕ) ∧ 2 ≤ Fintype.card (ZMod 2) := by
  have h := isExactQuantumSubspaceCode_of_isQuditQuantumCode
    (Coding.isExactQuditQuantumCode_iff.mp Coding.isExactQuditQuantumCode_binaryCSS4).1
  simp only [ZMod.card, show (2 : ℕ) ^ 2 = 4 by norm_num] at h
  exact ⟨h, by decide, by simp⟩

/-- **Non-degenerate joint-hypothesis witness for Theorem 2 (`thm:halfgap`)**: the concrete
high-alphabet tuple `(t, Q, n, s) = (2, 16, 9, 3)` satisfies all hypotheses of
`highAlphabet_halfGap`. -/
theorem highAlphabet_halfGap_witness :
    1 ≤ (2 : ℕ) ∧ 16 ≤ (16 : ℕ) ∧ 4 * 2 + 1 ≤ (9 : ℕ) ∧ 1 ≤ (3 : ℕ) ∧ 3 ≤ 2 * (2 : ℕ) ∧
      0 < lloydSum 16 9 2 3 ∧ twoCenterRatio 16 9 2 3 ≤ 1 / 2 :=
  ⟨by omega, by omega, by omega, by omega, by omega,
    (highAlphabet_halfGap (t := 2) (Q := 16) (n := 9) (s := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)).1,
    (highAlphabet_halfGap (t := 2) (Q := 16) (n := 9) (s := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega)).2⟩

/-- **Non-degenerate joint-hypothesis witness for Theorem 3 (`thm:qutrit-bridge`)**: for the
concrete qutrit bridge triple `(t, n, s) = (4, 17, 4)`, there exists a unique `z ≥ 0` solving
`saddleRHS 17 4 z = 4`, and the theorem's conclusion holds at `(4, 17, 4, z)`. -/
theorem qutrit_bridge_estimate_witness :
    ∃ z : ℝ, IsBridgeWindow 4 17 ∧ 1 ≤ (4 : ℕ) ∧ 4 ≤ 2 * (4 : ℕ) ∧ 0 ≤ z ∧
      saddleRHS 17 4 z = (4 : ℝ) ∧ 0 < (bridgePoly 17 4 z).coeff 3 ∧
      1 - (2 + 7 * z) / (2 * (4 : ℝ) + 1) ≤
        (bridgePoly 17 4 z).coeff 4 / (bridgePoly 17 4 z).coeff 3 := by
  have hwin : IsBridgeWindow 4 17 := ⟨by omega, by omega, by omega⟩
  obtain ⟨z, ⟨hz0, hsad⟩, _⟩ := existsUnique_saddleRHS hwin (by omega : 1 ≤ 4) (by omega)
  have hres := qutrit_bridge_estimate hwin (by omega : 1 ≤ 4) (by omega) hz0 hsad
  exact ⟨z, hwin, by omega, by omega, hz0, hsad, hres.1, hres.2⟩

end Papers.arxiv_2606_22538
