module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16816.WordRAM
import Papers.arxiv_2606_16816.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Theorem 1: $\mathcal{O}(nm)$ Verification of SD-EF and SD-EF1 on the Word RAM

This module packages the main complexity result of Kui-Wang Choi, *Verification of Stochastic
Dominance Envy-Freeness in Time Proportional to Input Size* (`arXiv:2606.16816`, Theorem 1,
`main.tex:288-327`) using the compiled Word RAM program `verifyCode` (and its multiplication-free
counterpart `verifyCodeAdditive`) from `WordRAM.lean`, together with non-degenerate intended-domain
non-vacuity witnesses.

## Main results

* `theorem1_sdef_decidesInTime`, `theorem1_sdef1_decidesInTime`: explicit `DecidesInTime` bounds
  (`43 * (I.inputSize + 1)` instructions at word size `≥ logWidth 4 I.inputSize`) for all complete
  weak-preference instances.
* `theorem1_sdef_uniformLinearTime`, `theorem1_sdef1_uniformLinearTime`: **Theorem 1** in
  `Cslib.WordRAM.UniformLinearTime` with respect to input size `I.inputSize = n * m + n + m`.
* `theorem1_sdef_time_nm`, `theorem1_sdef1_time_nm`, `theorem1_sdef_time_nm_additive`,
  `theorem1_sdef1_time_nm_additive`: **Theorem 1** on nonempty instances (`0 < n`, `0 < m`) in
  literal $\mathcal{O}(nm)$ time (`UniformLinearTime` with size function `n * m`, within
  `86 * (n * m + 1)` instructions over both `Basis.standard` and `Basis.additive`).
* `nonvacuity_example2_wordRAM`, `nonvacuity_example3_wordRAM`, `nonvacuity_weak_sdef_wordRAM`:
  non-degenerate intended-domain witnesses (positive/negative SD-EF1 and tied weak-order SD-EF).
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.WordRAM
open Cslib.GameTheory.FairDivision.Indivisible
open Reg

/-- **Theorem 1 (SD-EF, Word RAM)** (`main.tex:288-327`): the compiled `verifyCode true` decides
SD-EF on all complete weak-preference instances within `43 * (I.inputSize + 1)` instructions at
every word size `≥ logWidth 4 I.inputSize`. -/
theorem theorem1_sdef_decidesInTime :
    ((verifyCode true).program ansReg).DecidesInTime (fun _ ↦ encodeInstance)
      {I : VerificationInstance | I.IsSDEF}
      (fun I _ ↦ 43 * (I.inputSize + 1))
      (fun I w ↦ logWidth 4 I.inputSize ≤ w) :=
  ((verifyCode true).decidesInTime_program (encode := fun _ ↦ encodeInstance)
    (allowed := fun I w ↦ logWidth 4 I.inputSize ≤ w)
    (time := fun I _ ↦ 31 * I.n * I.m + 42 * I.n + 12 * I.m + 36)
    (A := {I : VerificationInstance | I.IsSDEF}) ansReg fun I _ hw _ ↦
      let ⟨z, he, hle, hiff⟩ := verifyCode_answers true I (fits_maxWorkWord_of_logWidth4 hw)
      ⟨z, he, hle, hiff.trans (verifyAllocation_sdef_iff I)⟩).mono
    (fun I _ ↦ by
      rw [VerificationInstance.inputSize_eq]
      nlinarith)
    fun _ _ h ↦ h

/-- **Theorem 1 (SD-EF1, Word RAM)** (`main.tex:288-327`): the compiled `verifyCode false` decides
SD-EF1 on all complete weak-preference instances within `43 * (I.inputSize + 1)` instructions at
every word size `≥ logWidth 4 I.inputSize`. -/
theorem theorem1_sdef1_decidesInTime :
    ((verifyCode false).program ansReg).DecidesInTime (fun _ ↦ encodeInstance)
      {I : VerificationInstance | I.IsSDEF1}
      (fun I _ ↦ 43 * (I.inputSize + 1))
      (fun I w ↦ logWidth 4 I.inputSize ≤ w) :=
  ((verifyCode false).decidesInTime_program (encode := fun _ ↦ encodeInstance)
    (allowed := fun I w ↦ logWidth 4 I.inputSize ≤ w)
    (time := fun I _ ↦ 31 * I.n * I.m + 42 * I.n + 12 * I.m + 36)
    (A := {I : VerificationInstance | I.IsSDEF1}) ansReg fun I _ hw _ ↦
      let ⟨z, he, hle, hiff⟩ := verifyCode_answers false I (fits_maxWorkWord_of_logWidth4 hw)
      ⟨z, he, hle, hiff.trans (verifyAllocation_sdef1_iff I)⟩).mono
    (fun I _ ↦ by
      rw [VerificationInstance.inputSize_eq]
      nlinarith)
    fun _ _ h ↦ h

/-- **Theorem 1 (SD-EF, uniform linear time over `Basis.standard`)**: verifying SD-EF under weak
total-ordering preferences is uniformly in linear time in the input size `n * m + n + m`. -/
theorem theorem1_sdef_uniformLinearTime :
    UniformLinearTime .standard {I : VerificationInstance | I.IsSDEF}
      (fun _ ↦ encodeInstance) VerificationInstance.inputSize :=
  ⟨43, 4, by decide, _, _, theorem1_sdef_decidesInTime,
    inputAdmissible_of_widthIndependent _ _⟩

/-- **Theorem 1 (SD-EF1, uniform linear time over `Basis.standard`)**: verifying SD-EF1 under weak
total-ordering preferences is uniformly in linear time in the input size `n * m + n + m`. -/
theorem theorem1_sdef1_uniformLinearTime :
    UniformLinearTime .standard {I : VerificationInstance | I.IsSDEF1}
      (fun _ ↦ encodeInstance) VerificationInstance.inputSize :=
  ⟨43, 4, by decide, _, _, theorem1_sdef1_decidesInTime,
    inputAdmissible_of_widthIndependent _ _⟩

/-- **Theorem 1 (SD-EF, literal $\mathcal{O}(nm)$ time on nonempty instances)**: on all instances
with `n ≥ 1` agents and `m ≥ 1` items, `verifyCode true` decides SD-EF in at most
`86 * (n * m + 1)` instructions at word size `≥ logWidth 5 (n * m)`. -/
theorem theorem1_sdef_decidesInTime_nm :
    ((verifyCode true).program ansReg).DecidesInTime
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF}
      (fun I _ ↦ 86 * (I.n * I.m + 1))
      (fun I w ↦ logWidth 5 (I.n * I.m) ≤ w) :=
  ((verifyCode true).decidesInTime_program
    (encode := fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
    (allowed := fun I w ↦ logWidth 5 (I.n * I.m) ≤ w)
    (time := fun I _ ↦ 31 * I.n * I.m + 42 * I.n + 12 * I.m + 36)
    (A := {I : NonemptyInstance | I.toVerificationInstance.IsSDEF}) ansReg fun I _ hw _ ↦
      let ⟨z, he, hle, hiff⟩ :=
        verifyCode_answers true I.toVerificationInstance (fits_maxWorkWord_of_nonempty hw)
      ⟨z, he, hle, hiff.trans (verifyAllocation_sdef_iff I.toVerificationInstance)⟩).mono
    (fun I _ ↦ by
      have hn : I.n ≤ I.n * I.m := Nat.le_mul_of_pos_right I.n I.hm
      have hm : I.m ≤ I.n * I.m := Nat.le_mul_of_pos_left I.m I.hn
      nlinarith)
    fun _ _ h ↦ h

/-- **Theorem 1 (SD-EF1, literal $\mathcal{O}(nm)$ time on nonempty instances)**: on all instances
with `n ≥ 1` agents and `m ≥ 1` items, `verifyCode false` decides SD-EF1 in at most
`86 * (n * m + 1)` instructions at word size `≥ logWidth 5 (n * m)`. -/
theorem theorem1_sdef1_decidesInTime_nm :
    ((verifyCode false).program ansReg).DecidesInTime
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF1}
      (fun I _ ↦ 86 * (I.n * I.m + 1))
      (fun I w ↦ logWidth 5 (I.n * I.m) ≤ w) :=
  ((verifyCode false).decidesInTime_program
    (encode := fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
    (allowed := fun I w ↦ logWidth 5 (I.n * I.m) ≤ w)
    (time := fun I _ ↦ 31 * I.n * I.m + 42 * I.n + 12 * I.m + 36)
    (A := {I : NonemptyInstance | I.toVerificationInstance.IsSDEF1}) ansReg fun I _ hw _ ↦
      let ⟨z, he, hle, hiff⟩ :=
        verifyCode_answers false I.toVerificationInstance (fits_maxWorkWord_of_nonempty hw)
      ⟨z, he, hle, hiff.trans (verifyAllocation_sdef1_iff I.toVerificationInstance)⟩).mono
    (fun I _ ↦ by
      have hn : I.n ≤ I.n * I.m := Nat.le_mul_of_pos_right I.n I.hm
      have hm : I.m ≤ I.n * I.m := Nat.le_mul_of_pos_left I.m I.hn
      nlinarith)
    fun _ _ h ↦ h

/-- **Theorem 1 (SD-EF, uniform $\mathcal{O}(nm)$ time over `Basis.standard`)**. -/
theorem theorem1_sdef_time_nm :
    UniformLinearTime .standard
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF}
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      (fun I ↦ I.n * I.m) :=
  ⟨86, 5, by decide, _, _, theorem1_sdef_decidesInTime_nm,
    inputAdmissible_of_widthIndependent _ _⟩

/-- **Theorem 1 (SD-EF1, uniform $\mathcal{O}(nm)$ time over `Basis.standard`)**. -/
theorem theorem1_sdef1_time_nm :
    UniformLinearTime .standard
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF1}
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      (fun I ↦ I.n * I.m) :=
  ⟨86, 5, by decide, _, _, theorem1_sdef1_decidesInTime_nm,
    inputAdmissible_of_widthIndependent _ _⟩

/-- **Theorem 1 (SD-EF, uniform $\mathcal{O}(nm)$ time over `Basis.additive`)**: Algorithm 1 uses no
multiplication instructions and runs in uniform `O(nm)` time even over `Basis.additive`. -/
theorem theorem1_sdef_time_nm_additive :
    UniformLinearTime .additive
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF}
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      (fun I ↦ I.n * I.m) := by
  refine ⟨86, 5, by decide, _, (verifyCodeAdditive true).program ansReg, ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  intro I w hw hi
  have h := theorem1_sdef_decidesInTime_nm I w hw hi
  change ((verifyCode true).program ansReg).Answers w _ _ _ at h
  change ((verifyCodeAdditive true).program ansReg).Answers w _ _ _
  rwa [← verifyCodeAdditive_mapOp true, Code.program_mapOp, Program.answers_mapOp_iff] at h

/-- **Theorem 1 (SD-EF1, uniform $\mathcal{O}(nm)$ time over `Basis.additive`)**. -/
theorem theorem1_sdef1_time_nm_additive :
    UniformLinearTime .additive
      {I : NonemptyInstance | I.toVerificationInstance.IsSDEF1}
      (fun _ (I : NonemptyInstance) ↦ encodeInstance I.toVerificationInstance)
      (fun I ↦ I.n * I.m) := by
  refine ⟨86, 5, by decide, _, (verifyCodeAdditive false).program ansReg, ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  intro I w hw hi
  have h := theorem1_sdef1_decidesInTime_nm I w hw hi
  change ((verifyCode false).program ansReg).Answers w _ _ _ at h
  change ((verifyCodeAdditive false).program ansReg).Answers w _ _ _
  rwa [← verifyCodeAdditive_mapOp false, Code.program_mapOp, Program.answers_mapOp_iff] at h

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

/-- Non-degenerate 3-agent, 7-good witness (Example 2 with strict preferences) showing
`NonemptyInstance` is jointly inhabited by an SD-EF1 instance accepted by the Word RAM verifier
within `86 * 22` steps. -/
theorem nonvacuity_example2_wordRAM :
    ∃ I : NonemptyInstance,
      I.n = 3 ∧ I.m = 7 ∧ I.toVerificationInstance.IsSDEF1 ∧
      ((verifyCode false).program ansReg).Answers (logWidth 5 (I.n * I.m))
        (encodeInstance I.toVerificationInstance) I.toVerificationInstance.IsSDEF1
        (86 * (I.n * I.m + 1)) := by
  let I : NonemptyInstance :=
    { n := 3
      m := 7
      prefs := fun _ ↦ OrderedWeakPreference.ofPerm (Equiv.refl (Fin 7))
      alloc := example2Alloc
      complete := example2Alloc_isComplete
      hn := by decide
      hm := by decide }
  have hEF1 : I.toVerificationInstance.IsSDEF1 := by
    rw [VerificationInstance.isSDEF1_iff]
    have hwp : I.toVerificationInstance.weakPrefs =
        fun _ : Fin 3 ↦ WeakPreference.ofPerm (Equiv.refl (Fin 7)) := by
      funext a
      rw [VerificationInstance.weakPrefs_eq]
      exact OrderedWeakPreference.toWeakPreference_ofPerm _
    rw [hwp]
    exact example2_is_sdef1 _ fun a b hab ↦ (WeakPreference.ofPerm_rel _ _ _).2 hab
  exact ⟨I, rfl, rfl, hEF1,
    theorem1_sdef1_decidesInTime_nm I (logWidth 5 (I.n * I.m)) le_rfl
      (inputFits_nonempty I le_rfl)⟩

/-- Non-degenerate 3-agent, 7-good witness (Example 3 with strict preferences) showing a negative
SD-EF1 instance rejected by the Word RAM verifier within `86 * 22` steps. -/
theorem nonvacuity_example3_wordRAM :
    ∃ I : NonemptyInstance,
      I.n = 3 ∧ I.m = 7 ∧ ¬ I.toVerificationInstance.IsSDEF1 ∧
      ((verifyCode false).program ansReg).Answers (logWidth 5 (I.n * I.m))
        (encodeInstance I.toVerificationInstance) I.toVerificationInstance.IsSDEF1
        (86 * (I.n * I.m + 1)) := by
  let I : NonemptyInstance :=
    { n := 3
      m := 7
      prefs := fun _ ↦ OrderedWeakPreference.ofPerm (Equiv.refl (Fin 7))
      alloc := example3Alloc
      complete := example3Alloc_isComplete
      hn := by decide
      hm := by decide }
  have hnotEF1 : ¬ I.toVerificationInstance.IsSDEF1 := by
    rw [VerificationInstance.isSDEF1_iff]
    have hwp : I.toVerificationInstance.weakPrefs =
        fun _ : Fin 3 ↦ WeakPreference.ofPerm (Equiv.refl (Fin 7)) := by
      funext a
      rw [VerificationInstance.weakPrefs_eq]
      exact OrderedWeakPreference.toWeakPreference_ofPerm _
    rw [hwp]
    exact example3_not_sdef1
  exact ⟨I, rfl, rfl, hnotEF1,
    theorem1_sdef1_decidesInTime_nm I (logWidth 5 (I.n * I.m)) le_rfl
      (inputFits_nonempty I le_rfl)⟩

/-- Non-degenerate 2-agent, 2-good witness with tied (weak) preferences showing a positive SD-EF
instance (both agents indifferent between the two goods, each receiving one good). -/
theorem nonvacuity_weak_sdef_wordRAM :
    ∃ I : NonemptyInstance,
      I.n = 2 ∧ I.m = 2 ∧ I.toVerificationInstance.IsSDEF ∧
      (∀ i, ¬ (I.toVerificationInstance.weakPrefs i).IsStrict) ∧
      ((verifyCode true).program ansReg).Answers (logWidth 5 (I.n * I.m))
        (encodeInstance I.toVerificationInstance) I.toVerificationInstance.IsSDEF
        (86 * (I.n * I.m + 1)) := by
  let tiedPref : OrderedWeakPreference 2 :=
    { order := Equiv.refl (Fin 2)
      isStrictBreak := fun _ ↦ false
      break_zero := fun _ ↦ rfl }
  let I : NonemptyInstance :=
    { n := 2
      m := 2
      prefs := fun _ ↦ tiedPref
      alloc := BundleAllocation.ofAssignment id
      complete := BundleAllocation.isComplete_ofAssignment _
      hn := by decide
      hm := by decide }
  have htier0 : ∀ k : Fin 2, tiedPref.tier k = 0 := by
    intro k
    fin_cases k
    · exact tiedPref.tier_zero (by decide)
    · rw [tiedPref.tier_succ (k := 0) (by decide), tiedPref.tier_zero (by decide)]
      simp [tiedPref]
  have hEF : I.toVerificationInstance.IsSDEF := by
    rw [VerificationInstance.isSDEF_iff, isSDEF_iff]
    intro i j
    rw [sdDominates_iff]
    intro g
    have hU : (I.toVerificationInstance.weakPrefs i).upperContour g = Finset.univ := by
      ext x
      simp only [WeakPreference.mem_upperContour, VerificationInstance.weakPrefs_eq,
        OrderedWeakPreference.toWeakPreference_rel, Finset.mem_univ, iff_true]
      change tiedPref.tier _ ≤ tiedPref.tier _
      rw [htier0, htier0]
    rw [hU, Finset.univ_inter, Finset.univ_inter]
    have hcard : ∀ a : Fin 2, (I.alloc.bundle a).card = 1 := by
      intro a
      have hEq : I.alloc.bundle a = {a} := by
        ext x; simp [I]
      rw [hEq, Finset.card_singleton]
    rw [hcard i, hcard j]
  have hnotStrict : ∀ i : Fin 2, ¬ (I.toVerificationInstance.weakPrefs i).IsStrict := by
    intro i hstrict
    rw [VerificationInstance.weakPrefs_eq] at hstrict
    have hbrk := (tiedPref.isStrict_toWeakPreference_iff).1 hstrict 1 (by decide)
    exact Bool.false_ne_true hbrk
  exact ⟨I, rfl, rfl, hEF, hnotStrict,
    theorem1_sdef_decidesInTime_nm I (logWidth 5 (I.n * I.m)) le_rfl
      (inputFits_nonempty I le_rfl)⟩

end Papers.arxiv_2606_16816

end
