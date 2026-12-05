module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.Spectral.TaylorSpectralMapping
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2609_19287.HeatSmoother
public import Papers.arxiv_2609_19287.Splitting

import PaperLib.Analysis.NormaloidOperator.PutnamInequality
import PaperLib.Analysis.Spectral.KoszulComplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Putnam Area Inequalities and Counterexamples (`Putnam-prop`, `new-thm-Putnam`)

Formalization of Lemma `\label{Putnam-prop}` (`sum-hyponormality.tex:527–589`), preimage nullity
(`L219`), Theorem `\label{new-thm-Putnam}` (`L220–232`), and the quasinilpotent corollary (`L235`)
from `arXiv:2609.19287v1`:

- Exact `k = 1` (`Fin 2`) and `d ≤ 2` versions of `\label{Putnam-prop}`,
  and `L235` under commuting imaginary parts `[Im(T_j), Im(T_l)] = 0`.
- Explicit counterexamples on `ℓ²(ℕ)` using `lp.unilateralShift` refuting `\label{Putnam-prop}`
  for every `k ≥ 2` and `\label{new-thm-Putnam}` for every `d ≥ 3`.
- Sharp all-`k` / all-`d` repairs under `IsDoublyCommutingTuple` and under same-parity vanishing
  `[T_j†, T_l] = 0` (`j ≠ l`, `j % 2 = l % 2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter MeasureTheory Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Real

/-! ### 1. Same-Parity Repair and Lemma `\label{Putnam-prop}` (`k = 1` + `k ≥ 2` Repairs) -/

section PutnamProp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma sum_opCommutator_left {ι : Type*} [Fintype ι] (f : ι → H →L[ℂ] H)
    (B : H →L[ℂ] H) :
    ∑ j : ι, opCommutator (f j) B = opCommutator (∑ j : ι, f j) B := by
  simp_rw [opCommutator_def, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

omit [CompleteSpace H] in
private lemma sum_opCommutator_right' {ι : Type*} [Fintype ι] (A : H →L[ℂ] H)
    (f : ι → H →L[ℂ] H) :
    ∑ j : ι, opCommutator A (f j) = opCommutator A (∑ j : ι, f j) := by
  simp_rw [opCommutator_def, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma selfCommutator_altLinearEval_eq_tupleCommutator {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0) :
    selfCommutator (altLinearEval T) = tupleCommutator T := by
  let c := altLinearCoeff d
  have hadj : (altLinearEval T).adjoint = ∑ j : Fin d, star (c j) • (T j).adjoint := by
    rw [altLinearEval_def, ← ContinuousLinearMap.star_eq_adjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, ContinuousLinearMap.star_eq_adjoint]
  let F : Fin d → Fin d → H →L[ℂ] H :=
    fun j l ↦ (star (c j) * c l) • opCommutator (T j).adjoint (T l)
  have hS : selfCommutator (altLinearEval T) = ∑ j : Fin d, ∑ l : Fin d, F j l := by
    rw [selfCommutator_def, hadj, altLinearEval_def, ← sum_opCommutator_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_opCommutator_right']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [opCommutator_smul_left, opCommutator_smul_right, smul_smul]
  have hadj_sym (j l : Fin d) :
      opCommutator (T j).adjoint (T l) = opCommutator (T l).adjoint (T j) :=
    (commute_imaginaryPart_iff_of_isCommutingTuple hT j l).mp (hIm j l)
  have hpair (j l : Fin d) :
      F j l + F l j = if l = j then (2 : ℂ) • selfCommutator (T j) else 0 := by
    by_cases hlj : l = j
    · subst hlj
      have hcc : star (c l) * c l = 1 := by
        by_cases hm : l.val % 2 = 0 <;> simp [c, hm]
      dsimp only [F]
      rw [hcc, one_smul]
      simp [two_smul ℂ, selfCommutator_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlj]
      by_cases hm : j.val % 2 = l.val % 2
      · simp [F, hpar j l (Ne.symm hlj) hm, hpar l j hlj hm.symm]
      · have hcc : star (c j) * c l + star (c l) * c j = 0 := by
          by_cases hj : j.val % 2 = 0 <;> by_cases hl : l.val % 2 = 0
          · exact absurd (hj.trans hl.symm) hm
          · simp [c, hj, hl]
          · simp [c, hj, hl]
          · exact absurd (by omega : j.val % 2 = l.val % 2) hm
        dsimp only [F]
        rw [hadj_sym l j, ← add_smul, hcc, zero_smul]
  have h2S : (2 : ℂ) • selfCommutator (altLinearEval T) = (2 : ℂ) • tupleCommutator T := by
    rw [hS, two_smul ℂ]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
      tupleCommutator_def]
  exact smul_right_injective (H →L[ℂ] H) (two_ne_zero : (2 : ℂ) ≠ 0) h2S

/-- All-`d` Putnam area inequality under commuting imaginary parts and same-parity adjoint
commutation `[T_j†, T_l] = 0` (`j ≠ l`, `j % 2 = l % 2`). -/
theorem IsSumHyponormal.putnam_inequality_of_sameParity {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) := by
  have hsc : selfCommutator (altLinearEval T) = tupleCommutator T :=
    selfCommutator_altLinearEval_eq_tupleCommutator (isSumHyponormal_iff.mp hT).1 hIm hpar
  have hhyp : (altLinearEval T).IsHyponormal :=
    (isHyponormal_iff_selfCommutator_nonneg _).mpr (hsc ▸ (isSumHyponormal_iff.mp hT).2)
  simpa only [← selfCommutator_eq_sub, hsc] using hhyp.putnam_inequality

/-- Real-valued division form of `putnam_inequality_of_sameParity`. -/
theorem IsSumHyponormal.norm_tupleCommutator_le_div_pi_of_sameParity {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0) :
    ‖tupleCommutator T‖ ≤
      (MeasureTheory.volume (spectrum ℂ (altLinearEval T))).toReal / Real.pi := by
  have hsc : selfCommutator (altLinearEval T) = tupleCommutator T :=
    selfCommutator_altLinearEval_eq_tupleCommutator (isSumHyponormal_iff.mp hT).1 hIm hpar
  have hhyp : (altLinearEval T).IsHyponormal :=
    (isHyponormal_iff_selfCommutator_nonneg _).mpr (hsc ▸ (isSumHyponormal_iff.mp hT).2)
  simpa only [← selfCommutator_eq_sub, hsc] using hhyp.norm_selfCommutator_le_div_pi

/-- Null-area normality under commuting imaginary parts and same-parity `[T_j†, T_l] = 0`. -/
theorem IsSumHyponormal.isNormalTuple_of_volume_spectrum_altLinearEval_eq_zero_of_sameParity
    {d : ℕ} {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0)
    (hvol : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0) : IsNormalTuple T := by
  have hsc : selfCommutator (altLinearEval T) = tupleCommutator T :=
    selfCommutator_altLinearEval_eq_tupleCommutator (isSumHyponormal_iff.mp hT).1 hIm hpar
  have hhyp : (altLinearEval T).IsHyponormal :=
    (isHyponormal_iff_selfCommutator_nonneg _).mpr (hsc ▸ (isSumHyponormal_iff.mp hT).2)
  have hN := hhyp.isStarNormal_of_volume_spectrum_eq_zero hvol
  have htc : tupleCommutator T = 0 :=
    hsc ▸ (isStarNormal_iff_selfCommutator_eq_zero _).mp hN
  have hsn : IsSumNormal T := isSumNormal_iff.mpr ⟨(isSumHyponormal_iff.mp hT).1, htc⟩
  exact hsn.isNormalTuple_of_commute_imagPart hIm

/-- **Lemma `\label{Putnam-prop}` (`k = 1`, `Fin 2`)**: Putnam's inequality for sum-hyponormal
commuting pairs with commuting imaginary parts (`[T_0†, T_1] = [T_1†, T_0]`). -/
theorem IsSumHyponormal.putnam_inequality_fin_two {T : Fin 2 → H →L[ℂ] H}
    (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) :=
  hT.putnam_inequality_of_sameParity hIm fun j l hjl _ ↦
    absurd (by omega : j = l) hjl

/-- Real-valued division form of `putnam_inequality_fin_two`. -/
theorem IsSumHyponormal.norm_tupleCommutator_le_div_pi_fin_two {T : Fin 2 → H →L[ℂ] H}
    (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H)) :
    ‖tupleCommutator T‖ ≤
      (MeasureTheory.volume (spectrum ℂ (altLinearEval T))).toReal / Real.pi :=
  hT.norm_tupleCommutator_le_div_pi_of_sameParity hIm fun j l hjl _ ↦
    absurd (by omega : j = l) hjl

/-- Null-area normality (`k = 1`, `Fin 2`) for Lemma `\label{Putnam-prop}`. -/
theorem IsSumHyponormal.isNormalTuple_fin_two_of_volume_spectrum_eq_zero
    {T : Fin 2 → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hvol : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0) : IsNormalTuple T :=
  hT.isNormalTuple_of_volume_spectrum_altLinearEval_eq_zero_of_sameParity hIm
    (fun j l hjl _ ↦ absurd (by omega : j = l) hjl) hvol

/-- Sharp `2 ^ k` repair of Lemma `\label{Putnam-prop}` under same-parity vanishing
`[T_j†, T_l] = 0` (`j ≠ l`, `j % 2 = l % 2`). -/
theorem IsSumHyponormal.putnam_inequality_pow_two_of_sameParity {k : ℕ}
    {T : Fin (2 ^ k) → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin (2 ^ k), j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) :=
  hT.putnam_inequality_of_sameParity hIm hpar

/-- Sharp `2 ^ k` repair of Lemma `\label{Putnam-prop}` for doubly commuting sum-hyponormal
tuples. -/
theorem putnam_inequality_pow_two_of_isDoublyCommuting {k : ℕ}
    {T : Fin (2 ^ k) → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) :=
  hT_sh.putnam_inequality_of_sameParity (commute_imaginaryPart_of_isDoublyCommuting hT_dc)
    fun _ _ hjl _ ↦
      (opCommutator_eq_zero_iff_commute _ _).mpr (commute_adjoint_of_isDoublyCommuting hT_dc hjl)

end PutnamProp

/-! ### 2. Explicit `k ≥ 2` and `d ≥ 3` Counterexamples on `ℓ²(ℕ)` -/

section CounterexampleHelpers

private lemma selfCommutator_unilateralShift_eq :
    selfCommutator lp.unilateralShift = lp.zeroCoordProj := by
  rw [selfCommutator_eq_sub, lp.adjoint_unilateralShift,
    lp.unilateralLeftShift_mul_unilateralShift, lp.one_sub_unilateralShift_mul_unilateralLeftShift]

private lemma norm_zeroCoordProj_eq_one : ‖lp.zeroCoordProj‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · have hz : lp.zeroCoordProj x = lp.single 2 0 (x 0) := by
      ext n; simp [lp.zeroCoordProj_apply, Pi.single_apply]
    rw [hz, lp.norm_single (by norm_num), one_mul]
    exact lp.norm_apply_le_norm (p := 2) (by simp) x 0
  · let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
    have hz0 : lp.zeroCoordProj e0 = e0 := by
      ext n; simp [e0, lp.zeroCoordProj_apply, Pi.single_apply]
    simpa [he0, hz0] using lp.zeroCoordProj.le_opNorm e0

private lemma nonneg_zeroCoordProj : (0 : _ →L[ℂ] _) ≤ lp.zeroCoordProj := by
  rw [← selfCommutator_unilateralShift_eq, ← isHyponormal_iff_selfCommutator_nonneg]
  exact lp.isHyponormal_unilateralShift

private lemma koszulSign_insert_of_lt {d : ℕ} {j k : Fin d} (hjk : j < k)
    {S : Finset (Fin d)} (hj : j ∉ S) :
    ContinuousLinearMap.koszulSign k (insert j S) = -ContinuousLinearMap.koszulSign k S := by
  have h : (insert j S).filter (· < k) = insert j (S.filter (· < k)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ hx.elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hlt⟩,
      fun hx ↦ hx.elim (fun hxj ↦ ⟨Or.inl hxj, hxj ▸ hjk⟩) fun ⟨hxS, hlt⟩ ↦ ⟨Or.inr hxS, hlt⟩⟩
  rw [ContinuousLinearMap.koszulSign_def, ContinuousLinearMap.koszulSign_def, h,
    Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  ring

private lemma koszulSign_insert_of_gt {d : ℕ} {j k : Fin d} (hkj : k < j)
    (S : Finset (Fin d)) :
    ContinuousLinearMap.koszulSign k (insert j S) = ContinuousLinearMap.koszulSign k S := by
  have h : (insert j S).filter (· < k) = S.filter (· < k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left ?_, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
    rintro rfl; exact lt_asymm hkj hlt
  simp [ContinuousLinearMap.koszulSign_def, h]

private lemma koszulTerm_add_koszulCoTerm_one_same {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (j : Fin d) (A : H →L[ℂ] H)
    (ψ : ContinuousLinearMap.KoszulSpace d H) (U : Finset (Fin d)) :
    (((ContinuousLinearMap.koszulTerm j A * ContinuousLinearMap.koszulCoTerm j (1 : H →L[ℂ] H) +
        ContinuousLinearMap.koszulCoTerm j (1 : H →L[ℂ] H) *
          ContinuousLinearMap.koszulTerm j A :
        ContinuousLinearMap.KoszulSpace d H →L[ℂ] ContinuousLinearMap.KoszulSpace d H) ψ).ofLp U) =
      A (ψ.ofLp U) := by
  simp only [add_apply, mul_apply_eq_comp, WithLp.ofLp_add, Pi.add_apply]
  change (ContinuousLinearMap.koszulTerm j A
        (ContinuousLinearMap.koszulCoTerm j (1 : H →L[ℂ] H) ψ)).ofLp U +
      (ContinuousLinearMap.koszulCoTerm j (1 : H →L[ℂ] H)
        (ContinuousLinearMap.koszulTerm j A ψ)).ofLp U =
    A (ψ.ofLp U)
  by_cases hj : j ∈ U
  · have hj' : j ∉ U.erase j := Finset.notMem_erase j U
    simp [hj, hj', Finset.insert_erase hj, ContinuousLinearMap.koszulSign_erase_self, smul_smul]
  · have hj' : j ∈ insert j U := Finset.mem_insert_self j U
    simp [hj, hj', Finset.erase_insert hj, ContinuousLinearMap.koszulSign_insert_self, smul_smul]

private lemma koszulTerm_add_koszulCoTerm_one_ne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {j k : Fin d} (hjk : j ≠ k) (A : H →L[ℂ] H) :
    ContinuousLinearMap.koszulTerm j A * ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) +
      ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) * ContinuousLinearMap.koszulTerm j A =
      0 := by
  ext ψ U
  simp only [add_apply, zero_apply, WithLp.ofLp_add, Pi.add_apply, PiLp.zero_apply]
  change (ContinuousLinearMap.koszulTerm j A
        (ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) ψ)).ofLp U +
      (ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H)
        (ContinuousLinearMap.koszulTerm j A ψ)).ofLp U = 0
  rw [ContinuousLinearMap.koszulTerm_apply, ContinuousLinearMap.koszulCoTerm_apply]
  by_cases hj : j ∈ U
  · by_cases hk : k ∈ U
    · simp [hj, hk, ContinuousLinearMap.koszulCoTerm_apply, hjk.symm]
    · have hk1 : k ∉ U.erase j := by simp [Finset.mem_erase, hk]
      have hj2 : j ∈ insert k U := Finset.mem_insert_of_mem hj
      have herase : (insert k U).erase j = insert k (U.erase j) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hxj, hxkU⟩ ↦ hxkU.elim Or.inl fun hxU ↦ Or.inr ⟨hxj, hxU⟩,
          fun hx ↦ hx.elim (fun hxk ↦ ⟨hxk ▸ hjk.symm, Or.inl hxk⟩)
            fun ⟨hxj, hxU⟩ ↦ ⟨hxj, Or.inr hxU⟩⟩
      simp only [hj, ↓reduceIte, hk, not_false_eq_true, ContinuousLinearMap.koszulCoTerm_apply,
        hk1, ContinuousLinearMap.koszulTerm_apply, hj2, herase, one_apply_eq_self,
        map_smul, smul_smul, ← add_smul]
      let S := U.erase j
      have hU : U = insert j S := (Finset.insert_erase hj).symm
      have hsignR :
          ContinuousLinearMap.koszulSign j U * ContinuousLinearMap.koszulSign k (U.erase j) +
            ContinuousLinearMap.koszulSign k U *
              ContinuousLinearMap.koszulSign j (insert k U) = 0 := by
        change ContinuousLinearMap.koszulSign j U * ContinuousLinearMap.koszulSign k S +
            ContinuousLinearMap.koszulSign k U *
              ContinuousLinearMap.koszulSign j (insert k U) = 0
        rw [hU, Finset.insert_comm k j S, ContinuousLinearMap.koszulSign_insert_self,
          ContinuousLinearMap.koszulSign_insert_self]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [koszulSign_insert_of_lt hlt (Finset.notMem_erase j U),
            koszulSign_insert_of_gt hlt]; ring
        · rw [koszulSign_insert_of_gt hgt, koszulSign_insert_of_lt hgt hk1]; ring
      have hsignC :
          (ContinuousLinearMap.koszulSign j U : ℂ) *
              (ContinuousLinearMap.koszulSign k (U.erase j) : ℂ) +
            (ContinuousLinearMap.koszulSign k U : ℂ) *
              (ContinuousLinearMap.koszulSign j (insert k U) : ℂ) = 0 := by
        exact_mod_cast hsignR
      rw [hsignC, zero_smul]
  · by_cases hk : k ∈ U
    · simp [hj, hk]
    · have hj2 : j ∉ insert k U := by simp [Finset.mem_insert, hjk, hj]
      simp [hj, hk, ContinuousLinearMap.koszulTerm_apply, hj2]

private lemma koszulDiff_exact_of_linear_comb_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {A : Fin d → H →L[ℂ] H}
    (hA : ∀ j k, Commute (A j) (A k)) (c : Fin d → ℂ) (hc : ∑ j, c j • A j = 1) :
    Function.Exact (ContinuousLinearMap.koszulDiff A) (ContinuousLinearMap.koszulDiff A) := by
  let H₀ : ContinuousLinearMap.KoszulSpace d H →L[ℂ] ContinuousLinearMap.KoszulSpace d H :=
    ∑ k : Fin d, c k • ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H)
  have hdiff : ContinuousLinearMap.koszulDiff A =
      ∑ j : Fin d, ContinuousLinearMap.koszulTerm j (A j) := by
    rw [ContinuousLinearMap.koszulDiff_def]
    exact Finset.sum_congr rfl fun j _ ↦ (ContinuousLinearMap.koszulTerm_def j (A j)).symm
  have hhom : ContinuousLinearMap.koszulDiff A * H₀ +
      H₀ * ContinuousLinearMap.koszulDiff A = 1 := by
    ext ψ U
    have hexpand : ContinuousLinearMap.koszulDiff A * H₀ +
        H₀ * ContinuousLinearMap.koszulDiff A =
        ∑ k : Fin d, c k • (∑ j : Fin d,
          (ContinuousLinearMap.koszulTerm j (A j) *
              ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) +
            ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) *
              ContinuousLinearMap.koszulTerm j (A j))) := by
      dsimp only [H₀]
      rw [hdiff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [mul_smul_comm, smul_mul_assoc]
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib]
    rw [hexpand, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm (k : Fin d) :
        (((c k • ∑ j : Fin d,
          (ContinuousLinearMap.koszulTerm j (A j) *
              ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) +
            ContinuousLinearMap.koszulCoTerm k (1 : H →L[ℂ] H) *
              ContinuousLinearMap.koszulTerm j (A j)) :
          ContinuousLinearMap.KoszulSpace d H →L[ℂ]
            ContinuousLinearMap.KoszulSpace d H) ψ).ofLp U) =
          (c k • A k) (ψ.ofLp U) := by
      rw [Finset.sum_eq_single k]
      · simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply]
        rw [koszulTerm_add_koszulCoTerm_one_same]
      · intro j _ hjk
        rw [koszulTerm_add_koszulCoTerm_one_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp only [hterm]
    have h1 := DFunLike.congr_fun hc (ψ.ofLp U)
    simpa [sum_apply] using h1
  exact fun ψ ↦ ⟨fun hψ ↦ ⟨H₀ ψ,
    by simpa [add_apply, mul_apply_eq_comp, hψ] using DFunLike.congr_fun hhom ψ⟩,
    fun ⟨η, hη⟩ ↦ hη ▸ DFunLike.congr_fun (ContinuousLinearMap.koszulDiff_sq_eq_zero hA) η⟩

private def counterexampleTuple (d : ℕ) :
    Fin d → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  fun j ↦ if j.val = 0 then lp.unilateralShift else if j.val = 2 then -lp.unilateralShift else 0

private lemma counterexampleTuple_props {d : ℕ} (hd : 3 ≤ d) :
    let T := counterexampleTuple d
    IsSumHyponormal T ∧
      (∀ j l,
        Commute (imaginaryPart (T j) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (imaginaryPart (T l) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      tupleCommutator T = (2 : ℂ) • lp.zeroCoordProj ∧
      ‖tupleCommutator T‖ = 2 ∧
      ¬ IsNormalTuple T ∧
      altLinearEval T = 0 ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0 ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) <
        ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ∧
      ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' {0} := by
  let T := counterexampleTuple d
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₂ : Fin d := ⟨2, by omega⟩
  have hj02 : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
  have hT0 : T j₀ = lp.unilateralShift := by simp [T, counterexampleTuple, j₀]
  have hT2 : T j₂ = -lp.unilateralShift := by simp [T, counterexampleTuple, j₂]
  have hT_other (j : Fin d) (h0 : j ≠ j₀) (h2 : j ≠ j₂) : T j = 0 := by
    have hv0 : j.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hv2 : j.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
    simp [T, counterexampleTuple, hv0, hv2]
  have hcomm : ContinuousLinearMap.IsCommutingTuple T :=
    (ContinuousLinearMap.isCommutingTuple_iff T).mpr fun j l ↦ by
      by_cases hj0 : j.val = 0 <;> by_cases hj2 : j.val = 2 <;>
        by_cases hl0 : l.val = 0 <;> by_cases hl2 : l.val = 2 <;>
        simp [T, counterexampleTuple, hj0, hj2, hl0, hl2]
  have hsc_neg : selfCommutator (-lp.unilateralShift) = lp.zeroCoordProj := by
    have hadj : (-lp.unilateralShift).adjoint = -lp.unilateralShift.adjoint := map_neg _ _
    rw [selfCommutator_eq_sub, hadj, neg_mul_neg, neg_mul_neg, ← selfCommutator_eq_sub,
      selfCommutator_unilateralShift_eq]
  have htc : tupleCommutator T = (2 : ℂ) • lp.zeroCoordProj := by
    rw [tupleCommutator_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₂, selfCommutator (T j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [hT_other j hj.2.1 hj.1, selfCommutator_zero]
    rw [hrest, add_zero, hT0, hT2, selfCommutator_unilateralShift_eq, hsc_neg, two_smul ℂ]
  have hpos : (0 : _ →L[ℂ] _) ≤ tupleCommutator T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨isSelfAdjoint_tupleCommutator T, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, htc, smul_apply,
      inner_smul_left, Complex.conj_ofNat, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    have hx := (ContinuousLinearMap.isPositive_def'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp nonneg_zeroCoordProj)).2 x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at hx
    linarith
  have hsh : IsSumHyponormal T := isSumHyponormal_iff.mpr ⟨hcomm, hpos⟩
  have hIm : ∀ j l,
      Commute (imaginaryPart (T j) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (imaginaryPart (T l) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := fun j l ↦ by
    rw [commute_imaginaryPart_iff_of_isCommutingTuple hcomm]
    have hclass (i : Fin d) :
        T i = lp.unilateralShift ∨ T i = -lp.unilateralShift ∨ T i = 0 := by
      by_cases h0 : i = j₀
      · exact Or.inl (h0 ▸ hT0)
      · by_cases h2 : i = j₂
        · exact Or.inr (Or.inl (h2 ▸ hT2))
        · exact Or.inr (Or.inr (hT_other i h0 h2))
    rcases hclass j with hj | hj | hj <;> rcases hclass l with hl | hl | hl <;>
      simp only [hj, hl, map_neg, map_zero, opCommutator_def, neg_mul, mul_neg, mul_zero,
        zero_mul, sub_zero, neg_zero]
  have hnorm : ‖tupleCommutator T‖ = 2 := by
    rw [htc, norm_smul, Complex.norm_ofNat, norm_zeroCoordProj_eq_one, mul_one]
  have hnotN : ¬ IsNormalTuple T := fun hN ↦ by
    have hz := (isNormalTuple_iff_selfCommutator_eq_zero.mp hN).2 j₀
    rw [hT0, selfCommutator_unilateralShift_eq] at hz
    have h1 := norm_zeroCoordProj_eq_one
    rw [hz, norm_zero] at h1
    exact zero_ne_one h1
  have halt : altLinearEval T = 0 := by
    rw [altLinearEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₂, altLinearCoeff d j • T j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [hT_other j hj.2.1 hj.1, smul_zero]
    have hc0 : altLinearCoeff d j₀ = 1 :=
      altLinearCoeff_of_mod_two_eq_zero (by simp [j₀])
    have hc2 : altLinearCoeff d j₂ = 1 :=
      altLinearCoeff_of_mod_two_eq_zero (by simp [j₂])
    rw [hrest, add_zero, hc0, hc2, hT0, hT2, one_smul, one_smul, add_neg_cancel]
  have hspec0 : spectrum ℂ (altLinearEval T) ⊆ ({0} : Set ℂ) := by
    rw [halt]
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hnz
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_zero] at hz
    exact hz ⟨⟨z • 1, z⁻¹ • 1, by simp [smul_smul, hnz], by simp [smul_smul, hnz]⟩, rfl⟩
  have hvol0 : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0 :=
    measure_mono_null hspec0 (by simp)
  have hlt : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) <
      ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) := by
    rw [hvol0, hnorm, ENNReal.ofReal_pos]
    positivity
  have htspec : ContinuousLinearMap.taylorSpectrum T ⊆
      (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' {0} := by
    intro μ hμ
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    let A : Fin d → _ →L[ℂ] _ := fun j ↦ T j - μ j • 1
    have hA : ∀ j k, Commute (A j) (A k) := fun j k ↦
      ((hcomm.apply j k).sub_left ((Commute.one_left _).smul_left _)).sub_right
        ((Commute.one_right _).smul_right _)
    have hnex : ¬ Function.Exact (ContinuousLinearMap.koszulDiff A)
        (ContinuousLinearMap.koszulDiff A) :=
      ContinuousLinearMap.mem_taylorSpectrum_iff.mp hμ
    have hμ_other (j : Fin d) (h0 : j ≠ j₀) (h2 : j ≠ j₂) : μ j = 0 := by
      by_contra hnz
      have hc : ∑ l : Fin d, (Pi.single j ((-μ j)⁻¹) : Fin d → ℂ) l • A l = 1 := by
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same]; dsimp only [A]
          rw [hT_other j h0 h2, zero_sub, ← neg_smul, smul_smul,
            inv_mul_cancel₀ (neg_ne_zero.mpr hnz), one_smul]
        · intro l _ hlj; rw [Pi.single_eq_of_ne hlj, zero_smul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact hnex (koszulDiff_exact_of_linear_comb_eq_one hA _ hc)
    have hμ02 : μ j₀ + μ j₂ = 0 := by
      by_contra hnz
      let s : ℂ := -(μ j₀ + μ j₂)
      have hs : s ≠ 0 := neg_ne_zero.mpr hnz
      let c : Fin d → ℂ := fun j ↦ if j = j₀ ∨ j = j₂ then s⁻¹ else 0
      have hc : ∑ j : Fin d, c j • A j = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₂, c j • A j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            have hcj : c j = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hj.2.1 hj.1)
            rw [hcj, zero_smul]
        have hc0 : c j₀ = s⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
        have hc2 : c j₂ = s⁻¹ := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
        rw [hrest, add_zero, hc0, hc2, ← smul_add]
        dsimp only [A]
        rw [hT0, hT2]
        have hsumA : (lp.unilateralShift - μ j₀ • 1) + (-lp.unilateralShift - μ j₂ • 1) =
            s • (1 : _ →L[ℂ] _) := by
          simp only [s, neg_add_rev, add_smul, neg_smul]; abel
        rw [hsumA, smul_smul, inv_mul_cancel₀ hs, one_smul]
      exact hnex (koszulDiff_exact_of_linear_comb_eq_one hA c hc)
    rw [altLinearEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₂, altLinearCoeff d j • μ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hj
        rw [hμ_other j hj.2.1 hj.1, smul_zero]
    have hc0 : altLinearCoeff d j₀ = 1 :=
      altLinearCoeff_of_mod_two_eq_zero (by simp [j₀])
    have hc2 : altLinearCoeff d j₂ = 1 :=
      altLinearCoeff_of_mod_two_eq_zero (by simp [j₂])
    rw [hrest, add_zero, hc0, hc2, smul_eq_mul, smul_eq_mul, one_mul, one_mul, hμ02]
  exact ⟨hsh, hIm, htc, hnorm, hnotN, halt, hvol0, hlt, htspec⟩

/-- Explicit counterexample on `ℓ²(ℕ)` refuting Lemma `\label{Putnam-prop}` for every `k ≥ 2`:
`T = (S, 0, -S, 0, ..., 0)` is sum-hyponormal with commuting imaginary parts, yet
`altLinearEval T = 0` has null spectrum while `‖tupleCommutator T‖ = 2`, and `T` is not
normal. -/
theorem exists_isSumHyponormal_pow_two_commute_imagPart_violates_putnam {k : ℕ} (hk : 2 ≤ k) :
    ∃ T : Fin (2 ^ k) → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsSumHyponormal T ∧
      (∀ j l,
        Commute (imaginaryPart (T j) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (imaginaryPart (T l) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) <
        ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0 ∧
      ¬ IsNormalTuple T := by
  have hd : 3 ≤ 2 ^ k := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  obtain ⟨hsh, hIm, _, _, hnotN, _, hvol0, hlt, _⟩ := counterexampleTuple_props hd
  exact ⟨counterexampleTuple (2 ^ k), hsh, hIm, hlt, hvol0, hnotN⟩

end CounterexampleHelpers

/-! ### 3. Preimage Nullity (`L219`), Theorem `\label{new-thm-Putnam}`, `d ≥ 3` Counterexample,
and Quasinilpotent Corollary (`L235`) -/

section NewThmPutnam

/-- **Preimage nullity (`sum-hyponormality.tex:219`)**: for every `d ≥ 1`, the complex-linear map
`altLinearEval : (Fin d → ℂ) → ℂ` pulls Lebesgue-null sets back to Lebesgue-null sets on `ℂ^d`. -/
theorem volume_preimage_altLinearEval_eq_zero {d : ℕ} (hd : 1 ≤ d) {E : Set ℂ}
    (hE : MeasureTheory.volume E = 0) :
    MeasureTheory.volume ((altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' E) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd) with ⟨m, rfl⟩
  let fLin : (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
    { toFun z i := if i = 0 then altLinearEval z else z i
      map_add' x y := by
        ext i
        by_cases hi : i = 0
        · simp [hi, altLinearEval_def, mul_add, Finset.sum_add_distrib]
        · simp [hi]
      map_smul' c x := by
        ext i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.smul_apply, Complex.real_smul, RingHom.id_apply,
            altLinearEval_def, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [hi] }
  let gLin : (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
    { toFun w i :=
        if i = 0 then w 0 - ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j * w j else w i
      map_add' x y := by
        ext i; by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · simp [hi]
      map_smul' c x := by
        ext i; by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [hi] }
  have hc0 : altLinearCoeff (m + 1) 0 = 1 :=
    altLinearCoeff_of_mod_two_eq_zero (by simp)
  let e : (Fin (m + 1) → ℂ) ≃ₗ[ℝ] (Fin (m + 1) → ℂ) :=
    { fLin with
      invFun := gLin
      left_inv z := by
        ext i; by_cases hi : i = 0
        · subst hi
          change altLinearEval z -
              ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j *
                (if j = 0 then altLinearEval z else z j) = z 0
          have hsum : ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j *
                (if j = 0 then altLinearEval z else z j) =
              ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j * z j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [hsum, altLinearEval_def,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
            hc0, smul_eq_mul, one_mul]
          simp_rw [smul_eq_mul]; ring
        · simp [fLin, gLin, hi]
      right_inv w := by
        ext i; by_cases hi : i = 0
        · subst hi
          change altLinearEval (fun k ↦ if k = 0 then
              w 0 - ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j * w j else w k) = w 0
          rw [altLinearEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
            hc0, smul_eq_mul, one_mul]
          simp only [↓reduceIte]
          have hsum : ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j •
                (if j = 0 then
                  w 0 - ∑ k ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) k * w k else w j) =
              ∑ j ∈ Finset.univ.erase 0, altLinearCoeff (m + 1) j * w j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [hsum]; ring
        · change (if i = 0 then _ else gLin w i) = w i
          simp [gLin, hi] }
  let Φ : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (m + 1) → ℂ) := e.toContinuousLinearEquiv
  obtain ⟨S, hES, hSm, hS0⟩ := exists_measurable_superset_of_null hE
  have hpre_sub : (altLinearEval : (Fin (m + 1) → ℂ) → ℂ) ⁻¹' E ⊆
      Φ ⁻¹' {w : Fin (m + 1) → ℂ | w 0 ∈ S} := fun z hz ↦ by
    change (Φ z) 0 ∈ S
    exact hES hz
  refine measure_mono_null hpre_sub ?_
  rw [Measure.addHaar_preimage_continuousLinearEquiv volume Φ]
  have hslice : MeasureTheory.volume {w : Fin (m + 1) → ℂ | w 0 ∈ S} = 0 := by
    let p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    have hset : {w : Fin (m + 1) → ℂ | w 0 ∈ S} = p ⁻¹' (S ×ˢ Set.univ) := by
      ext w; simp [p]
    rw [hset, (volume_preserving_piFinSuccAbove _ 0).measure_preimage
      (hSm.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod ℂ (Fin m → ℂ), Measure.prod_prod, hS0, zero_mul]
  simp [hslice]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isDoublyCommuting_permAct {d : ℕ} (η : Equiv.Perm (Fin d))
    {T : Fin d → H →L[ℂ] H} (hT : OperatorDilation.IsDoublyCommuting T) :
    OperatorDilation.IsDoublyCommuting (permAct η T) := by
  refine isDoublyCommuting_iff_commute.mpr
    ⟨(isCommutingTuple_permAct_iff η T).mpr (isCommutingTuple_of_isDoublyCommuting hT),
      fun j k hjk ↦ ?_⟩
  rw [permAct_apply, permAct_apply]
  exact commute_adjoint_of_isDoublyCommuting hT fun h ↦ hjk (η.symm.injective h)

/-- **Theorem `\label{new-thm-Putnam}` (`(2.29)` for `d ≤ 2`)**: Putnam's inequality for any
sum-hyponormal tuple of length `d ≤ 2` with commuting imaginary parts and any permutation `η`. -/
theorem IsSumHyponormal.putnam_inequality_of_le_two {d : ℕ} (hd : d ≤ 2)
    {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (η : Equiv.Perm (Fin d)) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval (permAct η T))) := by
  have hTη : IsSumHyponormal (permAct η T) := (isSumHyponormal_permAct_iff η T).mpr hT
  have hImη : ∀ j l,
      Commute (imaginaryPart (permAct η T j) : H →L[ℂ] H)
        (imaginaryPart (permAct η T l) : H →L[ℂ] H) :=
    fun j l ↦ by simpa only [permAct_apply] using hIm (η⁻¹ j) (η⁻¹ l)
  have hparη : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (permAct η T j).adjoint (permAct η T l) = 0 :=
    fun j l hjl _ ↦ absurd (by omega : j = l) hjl
  simpa only [tupleCommutator_permAct] using hTη.putnam_inequality_of_sameParity hImη hparη

/-- Real-valued division form of `putnam_inequality_of_le_two`. -/
theorem IsSumHyponormal.norm_tupleCommutator_le_div_pi_of_le_two {d : ℕ} (hd : d ≤ 2)
    {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (η : Equiv.Perm (Fin d)) :
    ‖tupleCommutator T‖ ≤
      (MeasureTheory.volume (spectrum ℂ (altLinearEval (permAct η T)))).toReal / Real.pi := by
  have hTη : IsSumHyponormal (permAct η T) := (isSumHyponormal_permAct_iff η T).mpr hT
  have hImη : ∀ j l,
      Commute (imaginaryPart (permAct η T j) : H →L[ℂ] H)
        (imaginaryPart (permAct η T l) : H →L[ℂ] H) :=
    fun j l ↦ by simpa only [permAct_apply] using hIm (η⁻¹ j) (η⁻¹ l)
  have hparη : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (permAct η T j).adjoint (permAct η T l) = 0 :=
    fun j l hjl _ ↦ absurd (by omega : j = l) hjl
  simpa only [tupleCommutator_permAct] using
    hTη.norm_tupleCommutator_le_div_pi_of_sameParity hImη hparη

private lemma spectrum_altLinearEval_subset_of_taylorSpectrum_subset {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T) {E : Set ℂ}
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' E) :
    spectrum ℂ (altLinearEval T) ⊆ E := by
  have hpoly : altLinearEval T = ContinuousLinearMap.tuplePolyEval T (altLinearPoly d) := by
    rw [altLinearPoly_def, altLinearEval_def, ContinuousLinearMap.tuplePolyEval_linear]
  rw [hpoly, ContinuousLinearMap.taylorSpectralMapping_mvPolynomial hT.apply]
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [← altLinearEval_complex_eq_eval]
  exact hspec hμ

/-- **Theorem `\label{new-thm-Putnam}` (`L231`, null-area normality for `d ≤ 2`)**: if `d ≤ 2`,
`T` is sum-hyponormal with commuting imaginary parts, and `σ(T) ⊆ s⁻¹(E)` for a Lebesgue-null
set `E ⊆ ℂ`, then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_preimage_of_le_two {d : ℕ}
    (hd : d ≤ 2) {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    {E : Set ℂ} (hE : MeasureTheory.volume E = 0)
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' E) :
    IsNormalTuple T := by
  have hvol : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0 :=
    measure_mono_null
      (spectrum_altLinearEval_subset_of_taylorSpectrum_subset
        (isSumHyponormal_iff.mp hT).1 hspec)
      hE
  exact hT.isNormalTuple_of_volume_spectrum_altLinearEval_eq_zero_of_sameParity hIm
    (fun j l hjl _ ↦ absurd (by omega : j = l) hjl) hvol

/-- **Quasinilpotent corollary (`L235` for `d ≤ 2`)**: every quasinilpotent sum-hyponormal
`d`-tuple (`d ≤ 2`) with commuting imaginary parts is zero. -/
theorem IsSumHyponormal.eq_zero_of_isQuasinilpotentTuple_of_commute_imagPart_of_le_two {d : ℕ}
    (hd : d ≤ 2) {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hqn : IsQuasinilpotentTuple T) : T = 0 := by
  have hN : IsNormalTuple T :=
    hT.isNormalTuple_of_taylorSpectrum_subset_preimage_of_le_two hd hIm
      (by simp : MeasureTheory.volume ({0} : Set ℂ) = 0)
      (fun μ hμ ↦ by
        rw [hqn.taylorSpectrum_eq_singleton_zero, Set.mem_singleton_iff] at hμ
        simp [hμ, altLinearEval_def])
  exact ContinuousLinearMap.eq_zero_of_taylorSpectrum_subset_zero_of_isStarNormal
    (isNormalTuple_iff.mp hN).1.apply (isNormalTuple_iff.mp hN).2
    hqn.taylorSpectrum_eq_singleton_zero.subset

/-- Sharp all-`d`, all-permutation repair of Theorem `\label{new-thm-Putnam}` (`(2.29)`) for
doubly commuting sum-hyponormal tuples. -/
theorem putnam_inequality_of_isDoublyCommuting {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT_dc : OperatorDilation.IsDoublyCommuting T) (hT_sh : IsSumHyponormal T)
    (η : Equiv.Perm (Fin d)) :
    ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ≤
      MeasureTheory.volume (spectrum ℂ (altLinearEval (permAct η T))) := by
  have hdcη := isDoublyCommuting_permAct η hT_dc
  have hshη := (isSumHyponormal_permAct_iff η T).mpr hT_sh
  simpa only [tupleCommutator_permAct] using
    hshη.putnam_inequality_of_sameParity (commute_imaginaryPart_of_isDoublyCommuting hdcη)
      fun j l hjl _ ↦
        (opCommutator_eq_zero_iff_commute _ _).mpr (commute_adjoint_of_isDoublyCommuting hdcη hjl)

/-- Real-valued division form of `putnam_inequality_of_isDoublyCommuting`. -/
theorem norm_tupleCommutator_le_div_pi_of_isDoublyCommuting {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT_dc : OperatorDilation.IsDoublyCommuting T) (hT_sh : IsSumHyponormal T)
    (η : Equiv.Perm (Fin d)) :
    ‖tupleCommutator T‖ ≤
      (MeasureTheory.volume (spectrum ℂ (altLinearEval (permAct η T)))).toReal / Real.pi := by
  have hdcη := isDoublyCommuting_permAct η hT_dc
  have hshη := (isSumHyponormal_permAct_iff η T).mpr hT_sh
  simpa only [tupleCommutator_permAct] using
    hshη.norm_tupleCommutator_le_div_pi_of_sameParity
      (commute_imaginaryPart_of_isDoublyCommuting hdcη) fun j l hjl _ ↦
        (opCommutator_eq_zero_iff_commute _ _).mpr (commute_adjoint_of_isDoublyCommuting hdcη hjl)

/-- Sharp all-`d` null-area normality repair of Theorem `\label{new-thm-Putnam}` (`L231`) for
doubly commuting sum-hyponormal tuples. -/
theorem isNormalTuple_of_taylorSpectrum_subset_preimage_of_isDoublyCommuting {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T) {E : Set ℂ} (hE : MeasureTheory.volume E = 0)
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' E) :
    IsNormalTuple T := by
  have hvol : MeasureTheory.volume (spectrum ℂ (altLinearEval T)) = 0 :=
    measure_mono_null
      (spectrum_altLinearEval_subset_of_taylorSpectrum_subset
        (isCommutingTuple_of_isDoublyCommuting hT_dc) hspec) hE
  exact hT_sh.isNormalTuple_of_volume_spectrum_altLinearEval_eq_zero_of_sameParity
    (commute_imaginaryPart_of_isDoublyCommuting hT_dc)
    (fun j l hjl _ ↦
      (opCommutator_eq_zero_iff_commute _ _).mpr (commute_adjoint_of_isDoublyCommuting hT_dc hjl))
    hvol

/-- Sharp all-`d` quasinilpotent repair (`L235`) for doubly commuting sum-hyponormal tuples. -/
theorem eq_zero_of_isQuasinilpotentTuple_of_isDoublyCommuting {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T) (hqn : IsQuasinilpotentTuple T) : T = 0 := by
  have hN := isNormalTuple_of_taylorSpectrum_subset_preimage_of_isDoublyCommuting hT_dc hT_sh
    (by simp : MeasureTheory.volume ({0} : Set ℂ) = 0)
    (fun μ hμ ↦ by
      rw [hqn.taylorSpectrum_eq_singleton_zero, Set.mem_singleton_iff] at hμ
      simp [hμ, altLinearEval_def])
  exact ContinuousLinearMap.eq_zero_of_taylorSpectrum_subset_zero_of_isStarNormal
    (isNormalTuple_iff.mp hN).1.apply (isNormalTuple_iff.mp hN).2
    hqn.taylorSpectrum_eq_singleton_zero.subset

/-- Sharp all-`d` null-area normality repair of Theorem `\label{new-thm-Putnam}` (`L231`) under
same-parity vanishing `[T_j†, T_l] = 0` (`j ≠ l`, `j % 2 = l % 2`). -/
theorem IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_preimage_of_sameParity {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0)
    {E : Set ℂ} (hE : MeasureTheory.volume E = 0)
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' E) :
    IsNormalTuple T :=
  hT.isNormalTuple_of_volume_spectrum_altLinearEval_eq_zero_of_sameParity hIm hpar
    (measure_mono_null
      (spectrum_altLinearEval_subset_of_taylorSpectrum_subset
        (isSumHyponormal_iff.mp hT).1 hspec) hE)

/-- Explicit counterexample on `ℓ²(ℕ)` refuting both `(2.29)` and `L231` in Theorem
`\label{new-thm-Putnam}` for every `d ≥ 3`: `T = (S, 0, -S, 0, ..., 0)` is sum-hyponormal with
commuting imaginary parts and `σ(T) ⊆ s⁻¹({0})`, yet `σ(s(T)) = {0}` has measure `0`,
`‖[T†, T]‖ = 2`, and `T` is not normal. -/
theorem exists_isSumHyponormal_commute_imagPart_violates_putnam {d : ℕ} (hd : 3 ≤ d) :
    ∃ T : Fin d → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsSumHyponormal T ∧
      (∀ j l,
        Commute (imaginaryPart (T j) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (imaginaryPart (T l) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval (permAct 1 T))) <
        ENNReal.ofReal (Real.pi * ‖tupleCommutator T‖) ∧
      ContinuousLinearMap.taylorSpectrum T ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' {0} ∧
      MeasureTheory.volume ({0} : Set ℂ) = 0 ∧
      ¬ IsNormalTuple T := by
  obtain ⟨hsh, hIm, _, _, hnotN, _, _, hlt, htspec⟩ := counterexampleTuple_props hd
  exact ⟨counterexampleTuple d, hsh, hIm, by simpa using hlt, htspec, by simp, hnotN⟩

end NewThmPutnam

end Papers.arxiv_2609_19287
