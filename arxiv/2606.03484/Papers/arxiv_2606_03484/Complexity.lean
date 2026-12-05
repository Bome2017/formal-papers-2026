module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolySpaceLoop
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Papers.arxiv_2606_03484.ComplexityLineState
public import Papers.arxiv_2606_03484.ComplexityMachine
public import Papers.arxiv_2606_03484.FormulaEncoding
public import Papers.arxiv_2606_03484.ProofSearch
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-!
# $\mathrm{PSPACE}$ Termination and Quartic Stack-Space Complexity of $\mathsf{prove}$

This module proves termination, exact semantic equivalence with `prove`, and an explicit quartic
$O(|\mathsf{sufo}(\varphi)|^4) \le O(|\varphi|^4)$ workspace bound for the deterministic
depth-first proof-search stack machine (`dfProveInit`, `dfProveStep`), deriving genuine
multi-stack Turing machine (`Turing.FinTM2`) polynomial-space computability and $\mathrm{PSPACE}$
membership under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.dfSpacePoly`: explicit quartic workspace polynomial
  $2 + (2X^2 + 3X) + (2X^2 + 3X)(2X^2 + 4X + 1)$ bounding every stack configuration in terms of
  $N = |\mathsf{sufo}(\varphi)| \le |\varphi| \le |\mathsf{encodeFormula}(\varphi)|$.
- `Papers.arxiv_2606_03484.exists_whileHaltsAt_dfProve`,
  `Papers.arxiv_2606_03484.evalWhileBool_dfProve`: termination, quartic workspace bound, and
  exact equivalence `evalWhileBool dfProveInit dfProveStep φ = prove (TreeSequent.initSequent 0 φ)`.
- `Papers.arxiv_2606_03484.prove_initSequent_eq_zero`: invariance of `prove` on initial sequents
  under arbitrary label choice $x \in \mathbb{N}$.
- `Papers.arxiv_2606_03484.computableInPolySpace_prove_initSequent`: genuine `Turing.FinTM2`
  polynomial-space computability of `fun φ ↦ prove (TreeSequent.initSequent x φ)`.
- `Papers.arxiv_2606_03484.inPSPACE_proveAccepted`: membership of
  `{φ : Formula ℕ | prove (TreeSequent.initSequent x φ) = true}` in `Computability.InPSPACE`.

## Source correspondence

- `sec-proof-search.tex`:
  `dfSpacePoly`, `exists_whileHaltsAt_dfProve`, `evalWhileBool_dfProve`,
  `computableInPolySpace_prove_initSequent`, and `inPSPACE_proveAccepted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

open Computability

private lemma card_insertForm_of_notMem {Atm : Type*} {Lab : Type*}
    {x : Lab} {φ : Formula Atm} {Γ : Finset (Lab × Formula Atm)} (hx : (x, φ) ∉ Γ) :
    (insertForm x φ Γ).card = Γ.card + 1 := by
  classical
  have heq : insertForm x φ Γ = insert (x, φ) Γ := by
    ext p; simp [mem_insertForm_iff]
  rw [heq, Finset.card_insert_of_notMem hx]

private def RunBound (φ : Formula ℕ) (st0 : List Bool) (stk : List Bool) (cap : ℕ)
    (P : Bool → Prop) : Prop :=
  ∃ (t : ℕ) (b : Bool) (sdOut : LineSeqData (numCanon (encodeFormula φ))),
    sdOut.WF ∧ P b ∧
      (∀ j < t, (dfProveStep (φ, whileState (fun _ ↦ st0) dfProveStep φ j)).head? ≠ some true) ∧
      whileState (fun _ ↦ st0) dfProveStep φ t = retState b sdOut stk ∧
      ∀ j ≤ t, (whileState (fun _ ↦ st0) dfProveStep φ j).length ≤
        2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
          cap * frameBits (numCanon (encodeFormula φ))

private lemma runBound_one {φ : Formula ℕ} {st0 stk : List Bool} {b : Bool}
    {sdOut : LineSeqData (numCanon (encodeFormula φ))} {cap : ℕ} {P : Bool → Prop}
    (hsd : sdOut.WF) (hP : P b) (hstep : dfProveStep (φ, st0) = false :: retState b sdOut stk)
    (hlen : st0.length ≤ 2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
      cap * frameBits (numCanon (encodeFormula φ))) :
    RunBound φ st0 stk cap P := by
  refine ⟨1, b, sdOut, hsd, hP, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [whileState_zero, hstep]; simp
  · rw [whileState_succ, whileState_zero, hstep]; rfl
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [whileState_zero]; exact hlen
    · obtain rfl : j = 1 := by omega
      rw [whileState_succ, whileState_zero, hstep, List.tail_cons, length_retState b hsd]; omega

private lemma runBound_step {φ : Formula ℕ} {st0 st1 stk : List Bool} {cap : ℕ} {P : Bool → Prop}
    (hstep : dfProveStep (φ, st0) = false :: st1)
    (hlen : st0.length ≤ 2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
      cap * frameBits (numCanon (encodeFormula φ)))
    (hrun : RunBound φ st1 stk cap P) : RunBound φ st0 stk cap P := by
  obtain ⟨t, b, sdOut, hsd, hP, hne, hfin, hsp⟩ := hrun
  have hshift : ∀ k, whileState (fun _ ↦ st0) dfProveStep φ (k + 1) =
      whileState (fun _ ↦ st1) dfProveStep φ k := fun k ↦ by
    rw [whileState_succ_eq_shift]
    exact whileState_congr_init (by rw [hstep]; rfl) k
  refine ⟨t + 1, b, sdOut, hsd, hP, fun j hj ↦ ?_, by rw [hshift, hfin], fun j hj ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [whileState_zero, hstep]; simp
    · rw [show j = (j - 1) + 1 by omega, hshift]; exact hne (j - 1) (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [whileState_zero]; exact hlen
    · rw [show j = (j - 1) + 1 by omega, hshift]; exact hsp (j - 1) (by omega)

private lemma runBound_chain {φ : Formula ℕ} {st0 stMid stk1 stk2 : List Bool} {cap1 cap2 : ℕ}
    {P1 P2 : Bool → Prop}
    (hstep : dfProveStep (φ, st0) = false :: stMid)
    (hlen0 : st0.length ≤ 2 + seqBits (numCanon (encodeFormula φ)) + stk2.length +
      cap2 * frameBits (numCanon (encodeFormula φ)))
    (hcap : stk1.length + cap1 * frameBits (numCanon (encodeFormula φ)) ≤
      stk2.length + cap2 * frameBits (numCanon (encodeFormula φ)))
    (hrun1 : RunBound φ stMid stk1 cap1 P1)
    (hcont : ∀ (b1 : Bool) (sd1 : LineSeqData (numCanon (encodeFormula φ))),
      sd1.WF → P1 b1 → RunBound φ (retState b1 sd1 stk1) stk2 cap2 P2) :
    RunBound φ st0 stk2 cap2 P2 := by
  obtain ⟨t1, b1, sd1, hsd1, hP1, hne1, hfin1, hsp1⟩ := hrun1
  obtain ⟨t2, b2, sd2, hsd2, hP2, hne2, hfin2, hsp2⟩ := hcont b1 sd1 hsd1 hP1
  have hshift1 : ∀ k, whileState (fun _ ↦ st0) dfProveStep φ (k + 1) =
      whileState (fun _ ↦ stMid) dfProveStep φ k := fun k ↦ by
    rw [whileState_succ_eq_shift]
    exact whileState_congr_init (by rw [hstep]; rfl) k
  have hshift2 : ∀ k, whileState (fun _ ↦ st0) dfProveStep φ (1 + t1 + k) =
      whileState (fun _ ↦ retState b1 sd1 stk1) dfProveStep φ k := fun k ↦ by
    rw [whileState_add]
    exact whileState_congr_init (by rw [show 1 + t1 = t1 + 1 by omega, hshift1 t1, hfin1]) k
  refine ⟨1 + t1 + t2, b2, sd2, hsd2, hP2, fun j hj ↦ ?_, by rw [hshift2, hfin2], fun j hj ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [whileState_zero, hstep]; simp
    · by_cases hlt : j < 1 + t1
      · rw [show j = (j - 1) + 1 by omega, hshift1]; exact hne1 (j - 1) (by omega)
      · rw [show j = 1 + t1 + (j - (1 + t1)) by omega, hshift2]
        exact hne2 (j - (1 + t1)) (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [whileState_zero]; exact hlen0
    · by_cases hle : j ≤ 1 + t1
      · rw [show j = (j - 1) + 1 by omega, hshift1]
        have := hsp1 (j - 1) (by omega); omega
      · rw [show j = 1 + t1 + (j - (1 + t1)) by omega, hshift2]
        exact hsp2 (j - (1 + t1)) (by omega)

private theorem run_boxDB_loop (φ : Formula ℕ)
    (sd : LineSeqData (numCanon (encodeFormula φ))) (hR : sd.Reachable φ)
    (hSat : (sd.toSequent φ hR.1).IsSaturated) (hNoStab : ¬ (sd.toSequent φ hR.1).IsStable)
    (ihChild : ∀ (r : ℕ) (hr : r < numCanon (encodeFormula φ)) (ψ : Formula ℕ)
        (hbox : formAt φ r = ψ.box) (hget : sd.getCon sd.k r = true) (stk : List Bool),
      let child := sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)
      have hchR := sd.reachable_extendBoxDB hR hSat hr hbox hget
      RunBound φ (evalState child stk) stk
        (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
          (child.toSequent φ hchR.1).size)
        (EvalProve (child.toSequent φ hchR.1)))
    (nextR : ℕ) (hnext : nextR ≤ numCanon (encodeFormula φ))
    (b0 : Bool) (sdCur : LineSeqData (numCanon (encodeFormula φ))) (hsdCur : sdCur.WF)
    (hb0 : b0 = true → EvalProve (sd.toSequent φ hR.1) true)
    (hPrev : b0 = false → ∀ r < nextR, (hr : r < numCanon (encodeFormula φ)) → ∀ ψ : Formula ℕ,
      (hbox : formAt φ r = ψ.box) → (hget : sd.getCon sd.k r = true) →
      EvalProve ((sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)).toSequent φ
        (sd.reachable_extendBoxDB hR hSat hr hbox hget).1) false)
    (stk : List Bool) :
    RunBound φ (retState b0 sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sd.encode ++ stk))
      stk (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
        (sd.toSequent φ hR.1).size) (EvalProve (sd.toSequent φ hR.1)) := by
  have hsd := hR.1
  have hsz_pos : (sd.toSequent φ hsd).size + 3 ≤
      2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) := by
    obtain ⟨⟨x, ψ⟩, hlt⟩ :=
      TreeSequent.leafBoxTargets_nonempty_of_isSaturated_not_isStable hSat hNoStab
    obtain ⟨hx, hcon⟩ := TreeSequent.mem_leafBoxTargets_iff.mp hlt
    have hxk : x = sd.k := (sd.isLeaf_toSequent_iff hsd).mp hx; subst hxk
    obtain ⟨_, r, hr, hbox, hget⟩ := (sd.mem_con_toSequent_iff hsd).mp hcon
    have hchR := sd.reachable_extendBoxDB hR hSat hr hbox hget
    have hcsz := (sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)).size_toSequent_le hchR.1
    rw [sd.toSequent_extendBoxDB hsd (LineSeqData.k_lt_of_saturated_leafBox hR hSat hcon) hr hbox,
      TreeSequent.size_extendBoxDB] at hcsz
    exact hcsz
  suffices ∀ (rem nextR : ℕ), rem = numCanon (encodeFormula φ) - nextR →
      nextR ≤ numCanon (encodeFormula φ) →
      ∀ (b0 : Bool) (sdCur : LineSeqData (numCanon (encodeFormula φ))), sdCur.WF →
      (b0 = true → EvalProve (sd.toSequent φ hsd) true) →
      (b0 = false → ∀ r < nextR, (hr : r < numCanon (encodeFormula φ)) → ∀ ψ : Formula ℕ,
        (hbox : formAt φ r = ψ.box) → (hget : sd.getCon sd.k r = true) →
        EvalProve ((sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)).toSequent φ
          (sd.reachable_extendBoxDB hR hSat hr hbox hget).1) false) →
      RunBound φ (retState b0 sdCur
          (mkFrame (numCanon (encodeFormula φ)) true nextR sd.encode ++ stk))
        stk (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
          (sd.toSequent φ hsd).size) (EvalProve (sd.toSequent φ hsd)) from
    this (numCanon (encodeFormula φ) - nextR) nextR rfl hnext b0 sdCur hsdCur hb0 hPrev
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro nextR hrem hnext b0 sdCur hsdCur hb0 hPrev
    have hacc := ret_frame_access hsdCur hsd b0 true hnext stk
    have hlen0 : (retState b0 sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sd.encode ++ stk)).length ≤
        2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
        (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
          (sd.toSequent φ hsd).size) * frameBits (numCanon (encodeFormula φ)) := by
      rw [length_retState b0 hsdCur, List.length_append, length_mkFrame true hnext hsd]
      have : 1 * frameBits (numCanon (encodeFormula φ)) ≤
          (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
            (sd.toSequent φ hsd).size) * frameBits (numCanon (encodeFormula φ)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    cases b0 with
    | true =>
      exact runBound_one hsdCur (hb0 rfl) (step_ret_or_true hsdCur hsd hnext stk) hlen0
    | false =>
      set st0 := retState false sdCur
        (mkFrame (numCanon (encodeFormula φ)) true nextR sd.encode ++ stk)
      set fPos := 2 + seqBits (numCanon (encodeFormula φ)) + 1 + numCanon (encodeFormula φ)
      set r := nextLeafBox (encodeFormula φ) st0 fPos nextR
      by_cases hrlt : r < numCanon (encodeFormula φ)
      · have hrlt_f : nextLeafBox (encodeFormula φ) st0 fPos nextR <
            numCanon (encodeFormula φ) := hrlt
        rw [nextLeafBox_def] at hrlt_f
        obtain ⟨_, hpred, hmin⟩ := findFirst_spec (findFirst_lt_iff.mp hrlt_f)
        have hr_find : findFirst (numCanon (encodeFormula φ))
            (leafBoxPred (encodeFormula φ) st0 fPos nextR) = r :=
          (nextLeafBox_def _ _ _ _).symm
        rw [hr_find] at hpred
        dsimp only at hacc
        dsimp only [st0, fPos] at hpred
        rw [leafBoxPred_def, hacc.2.2.2.2.2.2.1, ← hacc.2.2.2.2.2.2.2, seqK_encode hsd _ stk,
          seqConBit_encode hsd _ stk le_rfl hrlt] at hpred
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        obtain ⟨ψ, hform⟩ := (isBoxRank_encodeFormula_iff hrlt).mp hpred.1.2
        have hcon : (sd.k, ψ.box) ∈ (sd.toSequent φ hsd).con :=
          hform ▸ (sd.mem_con_formAt_iff hsd le_rfl hrlt).mpr hpred.2
        have hklt := LineSeqData.k_lt_of_saturated_leafBox hR hSat hcon
        have hchR := sd.reachable_extendBoxDB hR hSat hrlt hform hpred.2
        let child := sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)
        let fr' := mkFrame (numCanon (encodeFormula φ)) true (r + 1) sd.encode
        have hcap : (fr' ++ stk).length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
            3 * numCanon (encodeFormula φ) - (child.toSequent φ hchR.1).size) *
            frameBits (numCanon (encodeFormula φ)) ≤
            stk.length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
            3 * numCanon (encodeFormula φ) - (sd.toSequent φ hsd).size) *
            frameBits (numCanon (encodeFormula φ)) := by
          rw [List.length_append, length_mkFrame true (by omega) hsd,
            sd.toSequent_extendBoxDB hsd hklt hrlt hform, TreeSequent.size_extendBoxDB]
          have := mul_frame_step_le (F := frameBits (numCanon (encodeFormula φ))) hsz_pos (by omega)
          omega
        refine runBound_chain (step_ret_or_false_next hsdCur hsd hklt hnext stk hrlt) hlen0 hcap
          (ihChild r hrlt ψ hform hpred.2 (fr' ++ stk)) fun b₁ sd₁ hsd₁ hev₁ ↦ ?_
        cases b₁ with
        | true =>
          have hshort : EvalProve (sd.toSequent φ hsd) true := by
            rw [sd.toSequent_extendBoxDB hsd hklt hrlt hform] at hev₁
            exact EvalProve.boxDB_short hSat hNoStab ((sd.isLeaf_toSequent_iff hsd).mpr rfl) hcon
              (fun hm ↦ by have := (sd.mem_labels_toSequent_iff hsd).mp hm; omega) hev₁
          exact ih (numCanon (encodeFormula φ) - (r + 1)) (by omega) (r + 1) rfl (by omega)
            true sd₁ hsd₁ (fun _ ↦ hshort) (fun h ↦ Bool.noConfusion h)
        | false =>
          refine ih (numCanon (encodeFormula φ) - (r + 1)) (by omega) (r + 1) rfl (by omega)
            false sd₁ hsd₁ (fun h ↦ Bool.noConfusion h) (fun _ r' hr'lt hr' ψ' hbox' hget' ↦ ?_)
          by_cases hlt : r' < nextR
          · exact hPrev rfl r' hlt hr' ψ' hbox' hget'
          · by_cases heq : r' = r
            · subst heq; obtain rfl : ψ' = ψ := Formula.box.inj (hbox'.symm.trans hform)
              exact hev₁
            · have hf := hmin r' (by omega)
              dsimp only [st0, fPos] at hf
              rw [leafBoxPred_def, hacc.2.2.2.2.2.2.1, ← hacc.2.2.2.2.2.2.2,
                seqK_encode hsd _ stk, seqConBit_encode hsd _ stk le_rfl hr',
                decide_eq_true (by omega), (isBoxRank_encodeFormula_iff hr').mpr ⟨ψ', hbox'⟩,
                hget'] at hf
              cases hf
      · have hall_false : ∀ (x : ℕ) (ψ : Formula ℕ) (hx : (sd.toSequent φ hsd).IsLeaf x),
            (x, ψ.box) ∈ (sd.toSequent φ hsd).con →
            EvalProve ((sd.toSequent φ hsd).extendBoxDB x (sd.k + 1) hx.1
              (fun hm ↦ by have := (sd.mem_labels_toSequent_iff hsd).mp hm; omega) ψ) false := by
          intro x ψ hx hcon
          have hxk : x = sd.k := (sd.isLeaf_toSequent_iff hsd).mp hx; subst hxk
          obtain ⟨_, r', hr', hform', hget'⟩ := (sd.mem_con_toSequent_iff hsd).mp hcon
          have hlt_n : r' < nextR := by
            by_contra hge
            have hlt_f : nextLeafBox (encodeFormula φ) st0 fPos nextR <
                numCanon (encodeFormula φ) := by
              rw [nextLeafBox_def]
              exact findFirst_lt_iff.mpr ⟨r', hr', by
                dsimp only at hacc; dsimp only [st0, fPos]
                rw [leafBoxPred_def, hacc.2.2.2.2.2.2.1, ← hacc.2.2.2.2.2.2.2,
                  seqK_encode hsd _ stk, seqConBit_encode hsd _ stk le_rfl hr',
                  decide_eq_true (by omega), (isBoxRank_encodeFormula_iff hr').mpr ⟨ψ, hform'⟩,
                  hget']; rfl⟩
            exact hrlt hlt_f
          have hev_r := hPrev rfl r' hlt_n hr' ψ hform' hget'
          rwa [sd.toSequent_extendBoxDB hsd (LineSeqData.k_lt_of_saturated_leafBox hR hSat hcon)
            hr' hform'] at hev_r
        let branches : List (ℕ × Formula ℕ × ℕ × Bool) :=
          ((List.range (numCanon (encodeFormula φ))).filter fun r' ↦
            isBoxRank (encodeFormula φ) r' && sd.getCon sd.k r').map fun r' ↦
            (sd.k, formAt φ (boxSubRank (encodeFormula φ) r'), sd.k + 1, false)
        have hev_false : EvalProve (sd.toSequent φ hsd) false := by
          rw [← show (branches.any fun e ↦ e.2.2.2) = false by simp [branches, List.any_map]]
          refine EvalProve.boxDB branches hSat hNoStab (fun x ψ hx hcon ↦ ?_)
            (fun x ψ y b hm ↦ ?_) (fun x ψ y b hm ↦ ?_)
          · have hxk : x = sd.k := (sd.isLeaf_toSequent_iff hsd).mp hx; subst hxk
            obtain ⟨_, r', hr', hform', hget'⟩ := (sd.mem_con_toSequent_iff hsd).mp hcon
            exact ⟨sd.k + 1, false,
              List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨List.mem_range.mpr hr',
                by simp [(isBoxRank_encodeFormula_iff hr').mpr ⟨ψ, hform'⟩, hget']⟩,
                by rw [(boxSubRank_spec hr' hform').2]⟩⟩
          · obtain ⟨r', hr'f, heq⟩ := List.mem_map.mp hm
            obtain ⟨hr'r, hcond⟩ := List.mem_filter.mp hr'f
            have hr' : r' < numCanon (encodeFormula φ) := List.mem_range.mp hr'r
            rw [Bool.and_eq_true] at hcond
            obtain ⟨ψ₀, hform₀⟩ := (isBoxRank_encodeFormula_iff hr').mp hcond.1
            rcases Prod.mk.inj heq with ⟨rfl, heq1⟩; rcases Prod.mk.inj heq1 with ⟨hψ_eq, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩; rw [← hψ_eq, (boxSubRank_spec hr' hform₀).2]
            exact ⟨(sd.isLeaf_toSequent_iff hsd).mpr rfl,
              hform₀ ▸ (sd.mem_con_formAt_iff hsd le_rfl hr').mpr hcond.2,
              fun hm ↦ by have := (sd.mem_labels_toSequent_iff hsd).mp hm; omega⟩
          · obtain ⟨r', hr'f, heq⟩ := List.mem_map.mp hm
            obtain ⟨hr'r, hcond⟩ := List.mem_filter.mp hr'f
            have hr' : r' < numCanon (encodeFormula φ) := List.mem_range.mp hr'r
            rw [Bool.and_eq_true] at hcond
            obtain ⟨ψ₀, hform₀⟩ := (isBoxRank_encodeFormula_iff hr').mp hcond.1
            rcases Prod.mk.inj heq with ⟨rfl, heq1⟩; rcases Prod.mk.inj heq1 with ⟨hψ_eq, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            have hψ_eq' : ψ = ψ₀ := hψ_eq.symm.trans (boxSubRank_spec hr' hform₀).2
            exact hψ_eq' ▸ hall_false sd.k ψ₀ ((sd.isLeaf_toSequent_iff hsd).mpr rfl)
              (hform₀ ▸ (sd.mem_con_formAt_iff hsd le_rfl hr').mpr hcond.2)
        exact runBound_one hsdCur hev_false (step_ret_or_false_done hsdCur hsd hnext stk hrlt) hlen0

private theorem eval_from_evaluating (φ : Formula ℕ) :
    ∀ (sd : LineSeqData (numCanon (encodeFormula φ))) (hR : sd.Reachable φ) (stk : List Bool),
      RunBound φ (evalState sd stk) stk
        (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
          (sd.toSequent φ hR.1).size) (EvalProve (sd.toSequent φ hR.1)) := by
  intro sd hR
  refine (WellFounded.prod_lex wellFounded_lt wellFounded_lt).induction
    (C := fun p ↦ ∀ (sd : LineSeqData (numCanon (encodeFormula φ))) (hR : sd.Reachable φ),
      ((sd.toSequent φ hR.1).termPhi1, (sd.toSequent φ hR.1).termPhi2) = p →
      ∀ stk : List Bool, RunBound φ (evalState sd stk) stk
        (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
          (sd.toSequent φ hR.1).size) (EvalProve (sd.toSequent φ hR.1)))
    ((sd.toSequent φ hR.1).termPhi1, (sd.toSequent φ hR.1).termPhi2) ?_ sd hR rfl
  intro p ih sd hR hp stk
  have hsd := hR.1
  have hk0 : seqK (encodeFormula φ) (evalState sd stk) 2 = sd.k := by
    rw [evalState_def]; exact seqK_encode hsd [false, false] stk
  have hlen0 : (evalState sd stk).length ≤ 2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
      (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
        (sd.toSequent φ hsd).size) * frameBits (numCanon (encodeFormula φ)) := by
    rw [length_evalState hsd stk]; omega
  by_cases hInit : (sd.toSequent φ hsd).IsInitial
  · exact runBound_one hsd (.init hInit)
      (step_eval_init hsd stk (by
        rw [evalState_def]; exact (isInitialAt_iff hsd [false, false] stk).mpr hInit))
      hlen0
  · have hInitB : isInitialAt (encodeFormula φ) (evalState sd stk) 2 = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hInit (by
        rw [evalState_def] at ht; exact (isInitialAt_iff hsd [false, false] stk).mp ht)
    by_cases hImpL : (sd.toSequent φ hsd).impLCandidates.Nonempty
    · have hiL_lt : firstImpL (encodeFormula φ) (evalState sd stk) 2 <
          (sd.k + 1) * numCanon (encodeFormula φ) := by
        rw [evalState_def]; exact (firstImpL_lt_iff hsd [false, false] stk).mpr hImpL
      have hiL_lt' : firstImpL (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
          [false, false].length < (sd.k + 1) * numCanon (encodeFormula φ) := by
        simpa [evalState_def] using hiL_lt
      have hspec := findFirst_spec (by
        have hiL_f := hiL_lt
        rw [firstImpL_def, hk0] at hiL_f
        exact findFirst_lt_iff.mp hiL_f)
      obtain ⟨hm, hr, ψ₁, ψ₂, himp, hmem, hnotR, hnotL⟩ :=
        impLCandPred_decode hsd [false, false] stk hiL_lt' (by
          have hpred := hspec.2.1
          rw [← hk0, ← firstImpL_def, evalState_def] at hpred
          simpa using hpred)
      set m := firstImpL (encodeFormula φ) (evalState sd stk) 2 / numCanon (encodeFormula φ)
      set r := firstImpL (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ)
      have hm_eq : m = firstImpL (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
          [false, false].length / numCanon (encodeFormula φ) := by simp [m, evalState_def]
      have hr_eq : r = firstImpL (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
          [false, false].length % numCanon (encodeFormula φ) := by simp [r, evalState_def]
      rw [← hm_eq] at hm hmem hnotR hnotL
      rw [← hr_eq] at hr himp
      obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
      have hcand := TreeSequent.mem_impLCandidates_iff.mpr ⟨hmem, hnotR, hnotL⟩
      have hNoStab : ¬ (sd.toSequent φ hsd).IsStable := fun hS ↦
        (hS.1.2.2.2.1 m ψ₁ ψ₂ hmem).elim hnotR hnotL
      let sdL := sd.setAnt m (impRightRank (encodeFormula φ) r)
      let sdR := sd.setCon m (impLeftRank (encodeFormula φ) r)
      have hLR : sdL.Reachable φ := sd.reachable_setAnt hR hm hr_lt
      have hRR : sdR.Reachable φ := sd.reachable_setCon hR hm hl_lt
      have hseqL : sdL.toSequent φ hLR.1 =
          (sd.toSequent φ hsd).insertAnt m ((sd.mem_labels_toSequent_iff hsd).mpr hm) ψ₂ := by
        rw [← hr_f]; exact sd.toSequent_setAnt hsd hm hr_lt
      have hseqR : sdR.toSequent φ hRR.1 =
          (sd.toSequent φ hsd).insertCon m ((sd.mem_labels_toSequent_iff hsd).mpr hm) ψ₁ := by
        rw [← hl_f]; exact sd.toSequent_setCon hsd hm hl_lt
      have hszL : (sdL.toSequent φ hLR.1).size = (sd.toSequent φ hsd).size + 1 := by
        rw [hseqL, TreeSequent.size_def, TreeSequent.size_def, TreeSequent.rel_insertAnt,
          TreeSequent.ant_insertAnt, TreeSequent.con_insertAnt, card_insertForm_of_notMem hnotR]
        omega
      have hszR : (sdR.toSequent φ hRR.1).size = (sd.toSequent φ hsd).size + 1 := by
        rw [hseqR, TreeSequent.size_def, TreeSequent.size_def, TreeSequent.rel_insertCon,
          TreeSequent.ant_insertCon, TreeSequent.con_insertCon, card_insertForm_of_notMem hnotL]
        omega
      have hsz_le := sdL.size_toSequent_le hLR.1
      let fr := mkFrame (numCanon (encodeFormula φ)) false 0 sdR.encode
      have hcap : (fr ++ stk).length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
          3 * numCanon (encodeFormula φ) - (sdL.toSequent φ hLR.1).size) *
          frameBits (numCanon (encodeFormula φ)) ≤
          stk.length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
          3 * numCanon (encodeFormula φ) - (sd.toSequent φ hsd).size) *
          frameBits (numCanon (encodeFormula φ)) := by
        dsimp only [fr]
        rw [List.length_append, length_mkFrame false (Nat.zero_le _) hRR.1, hszL]
        have := mul_frame_step_le (F := frameBits (numCanon (encodeFormula φ)))
          (hszL ▸ hsz_le) (by omega)
        omega
      refine runBound_chain (step_eval_impL (m := m) (r := r) hsd stk hInitB hiL_lt rfl rfl hm
          hr_lt) hlen0 hcap
        (ih _ (by rw [← hp, hseqL]; exact TreeSequent.term_impL_left hcand) sdL hLR rfl (fr ++ stk))
        fun b₁ sd₁ hsd₁ hev₁ ↦ ?_
      have hlen1 : (retState b₁ sd₁ (fr ++ stk)).length ≤
          2 + seqBits (numCanon (encodeFormula φ)) + stk.length +
          (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
            (sd.toSequent φ hsd).size) * frameBits (numCanon (encodeFormula φ)) := by
        dsimp only [fr]
        rw [length_retState b₁ hsd₁, List.length_append, length_mkFrame false (Nat.zero_le _) hRR.1]
        have : 1 * frameBits (numCanon (encodeFormula φ)) ≤
            (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
              (sd.toSequent φ hsd).size) * frameBits (numCanon (encodeFormula φ)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      cases b₁ with
      | false =>
        exact runBound_one hsd₁ (EvalProve.impL_short hInit hNoStab hmem hnotR hnotL (hseqL ▸ hev₁))
          (step_ret_and_false hsd₁ hRR.1 stk) hlen1
      | true =>
        obtain ⟨t₂, b₂, sd₂, hsd₂, hev₂, hne₂, hfin₂, hsp₂⟩ :=
          ih _ (by rw [← hp, hseqR]; exact TreeSequent.term_impL_right hcand) sdR hRR rfl stk
        refine runBound_step (step_ret_and_true hsd₁ hRR.1 stk) hlen1
          ⟨t₂, b₂, sd₂, hsd₂, ?_, hne₂, hfin₂, fun j hj ↦ ?_⟩
        · rw [← Bool.true_and b₂]
          exact EvalProve.impL hInit hNoStab hmem hnotR hnotL (hseqL ▸ hev₁) (hseqR ▸ hev₂)
        · have hs := hsp₂ j hj; rw [hszR] at hs
          have := Nat.mul_le_mul_right (frameBits (numCanon (encodeFormula φ)))
            (show 2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
              ((sd.toSequent φ hsd).size + 1) ≤ 2 * (numCanon (encodeFormula φ)) ^ 2 +
              3 * numCanon (encodeFormula φ) - (sd.toSequent φ hsd).size by omega)
          dsimp only [sdR] at hs ⊢; omega
    · have hiL_nlt : ¬ firstImpL (encodeFormula φ) (evalState sd stk) 2 <
          (sd.k + 1) * numCanon (encodeFormula φ) := fun hlt ↦ by
        rw [evalState_def] at hlt
        exact hImpL ((firstImpL_lt_iff hsd [false, false] stk).mp hlt)
      by_cases hImpR : (sd.toSequent φ hsd).impRCandidates.Nonempty
      · have hiR_lt : firstImpR (encodeFormula φ) (evalState sd stk) 2 <
            (sd.k + 1) * numCanon (encodeFormula φ) := by
          rw [evalState_def]; exact (firstImpR_lt_iff hsd [false, false] stk).mpr hImpR
        have hiR_lt' : firstImpR (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
            [false, false].length < (sd.k + 1) * numCanon (encodeFormula φ) := by
          simpa [evalState_def] using hiR_lt
        have hspec := findFirst_spec (by
          have hiR_f := hiR_lt
          rw [firstImpR_def, hk0] at hiR_f
          exact findFirst_lt_iff.mp hiR_f)
        obtain ⟨hm, hr, ψ₁, ψ₂, himp, hmem, hcond⟩ :=
          impRCandPred_decode hsd [false, false] stk hiR_lt' (by
            have hpred := hspec.2.1
            rw [← hk0, ← firstImpR_def, evalState_def] at hpred
            simpa using hpred)
        set m := firstImpR (encodeFormula φ) (evalState sd stk) 2 / numCanon (encodeFormula φ)
        set r := firstImpR (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ)
        have hm_eq : m = firstImpR (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
            [false, false].length / numCanon (encodeFormula φ) := by simp [m, evalState_def]
        have hr_eq : r = firstImpR (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
            [false, false].length % numCanon (encodeFormula φ) := by simp [r, evalState_def]
        rw [← hm_eq] at hm hmem hcond
        rw [← hr_eq] at hr himp
        obtain ⟨hl_lt, hl_f, hr_lt, hr_f⟩ := impSubRanks_spec hr himp
        have hcand := TreeSequent.mem_impRCandidates_iff.mpr ⟨hmem, hcond⟩
        have hNoStab : ¬ (sd.toSequent φ hsd).IsStable := fun hS ↦
          hcond.elim (· (hS.1.2.2.2.2.1 m ψ₁ ψ₂ hmem).1) (· (hS.1.2.2.2.2.1 m ψ₁ ψ₂ hmem).2)
        let sd1 := sd.setAnt m (impLeftRank (encodeFormula φ) r)
        let sd2 := sd1.setCon m (impRightRank (encodeFormula φ) r)
        have hR1 : sd1.Reachable φ := sd.reachable_setAnt hR hm hl_lt
        have hR2 : sd2.Reachable φ := sd1.reachable_setCon hR1 hm hr_lt
        have hseq2 : sd2.toSequent φ hR2.1 =
            ((sd.toSequent φ hsd).insertAnt m ((sd.mem_labels_toSequent_iff hsd).mpr hm)
              ψ₁).insertCon m
                (by rw [TreeSequent.labels_insertAnt]
                    exact (sd.mem_labels_toSequent_iff hsd).mpr hm) ψ₂ := by
          have hsd1 : sd1.toSequent φ hR1.1 =
              (sd.toSequent φ hsd).insertAnt m ((sd.mem_labels_toSequent_iff hsd).mpr hm) ψ₁ := by
            rw [← hl_f]; exact sd.toSequent_setAnt hsd hm hl_lt
          rw [sd1.toSequent_setCon hR1.1 hm hr_lt, hr_f]
          ext ⟨x, y⟩ <;> simp [hsd1]
        have hsz_ge : (sd.toSequent φ hsd).size ≤ (sd2.toSequent φ hR2.1).size := by
          rw [hseq2, TreeSequent.size_def, TreeSequent.size_def]
          have ha := Finset.card_le_card (subset_insertForm m ψ₁ (sd.toSequent φ hsd).ant)
          have hc := Finset.card_le_card (subset_insertForm m ψ₂ (sd.toSequent φ hsd).con)
          simp only [TreeSequent.rel_insertCon, TreeSequent.rel_insertAnt,
            TreeSequent.ant_insertCon, TreeSequent.ant_insertAnt,
            TreeSequent.con_insertCon, TreeSequent.con_insertAnt]; omega
        obtain ⟨t₁, b₁, sdOut, hsdOut, hev₁, hne₁, hfin₁, hsp₁⟩ :=
          ih _ (by rw [← hp, hseq2]; exact TreeSequent.term_impR hcand) sd2 hR2 rfl stk
        refine runBound_step (step_eval_impR (m := m) (r := r) hsd stk hInitB hiL_nlt hiR_lt
            rfl rfl hm hl_lt) hlen0
          ⟨t₁, b₁, sdOut, hsdOut,
            EvalProve.impR hInit hNoStab hmem hcond (hseq2 ▸ hev₁), hne₁, hfin₁, fun j hj ↦ ?_⟩
        have hs := hsp₁ j hj
        have hmul := Nat.mul_le_mul_right (frameBits (numCanon (encodeFormula φ)))
          (Nat.sub_le_sub_left hsz_ge (2 * (numCanon (encodeFormula φ)) ^ 2 +
            3 * numCanon (encodeFormula φ)))
        have hs' := hs.trans (Nat.add_le_add_left hmul _)
        dsimp only [sd2, sd1] at hs' ⊢; exact hs'
      · have hiR_nlt : ¬ firstImpR (encodeFormula φ) (evalState sd stk) 2 <
            (sd.k + 1) * numCanon (encodeFormula φ) := fun hlt ↦ by
          rw [evalState_def] at hlt
          exact hImpR ((firstImpR_lt_iff hsd [false, false] stk).mp hlt)
        by_cases hBox4L : (sd.toSequent φ hsd).box4LCandidates.Nonempty
        · have hiB_lt : firstBox4L (encodeFormula φ) (evalState sd stk) 2 <
              sd.k * numCanon (encodeFormula φ) := by
            rw [evalState_def]; exact (firstBox4L_lt_iff hsd [false, false] stk).mpr hBox4L
          have hiB_lt' : firstBox4L (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
              [false, false].length < sd.k * numCanon (encodeFormula φ) := by
            simpa [evalState_def] using hiB_lt
          have hspec := findFirst_spec (by
            have hiB_f := hiB_lt
            rw [firstBox4L_def, hk0] at hiB_f
            exact findFirst_lt_iff.mp hiB_f)
          obtain ⟨hm, hr, ψ, hbox, hant, hrel, hcond⟩ :=
            box4LCandPred_decode hsd [false, false] stk hiB_lt' (by
              have hpred := hspec.2.1
              rw [← hk0, ← firstBox4L_def, evalState_def] at hpred
              simpa using hpred)
          set m := firstBox4L (encodeFormula φ) (evalState sd stk) 2 / numCanon (encodeFormula φ)
          set r := firstBox4L (encodeFormula φ) (evalState sd stk) 2 % numCanon (encodeFormula φ)
          have hm_eq : m = firstBox4L (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
              [false, false].length / numCanon (encodeFormula φ) := by simp [m, evalState_def]
          have hr_eq : r = firstBox4L (encodeFormula φ) ([false, false] ++ sd.encode ++ stk)
              [false, false].length % numCanon (encodeFormula φ) := by simp [r, evalState_def]
          rw [← hm_eq] at hm hant hrel hcond
          rw [← hr_eq] at hr hbox
          obtain ⟨hs_lt, hs_f⟩ := boxSubRank_spec hr hbox
          have hcand := TreeSequent.mem_box4LCandidates_iff.mpr ⟨hant, hrel, hcond⟩
          have hNoStab : ¬ (sd.toSequent φ hsd).IsStable := fun hS ↦
            hcond.elim (· (hS.1.2.2.2.2.2 m (m + 1) ψ hrel hant).1)
              (· (hS.1.2.2.2.2.2 m (m + 1) ψ hrel hant).2)
          have hm1 : m + 1 ≤ sd.k := hm
          have hm1_lab : m + 1 ∈ (sd.toSequent φ hsd).labels :=
            (sd.mem_labels_toSequent_iff hsd).mpr hm1
          let sd1 := sd.setAnt (m + 1) r
          let sd2 := sd1.setAnt (m + 1) (boxSubRank (encodeFormula φ) r)
          have hR1 : sd1.Reachable φ := sd.reachable_setAnt hR hm1 hr
          have hR2 : sd2.Reachable φ := sd1.reachable_setAnt hR1 hm1 hs_lt
          have hseq2 : sd2.toSequent φ hR2.1 =
              ((sd.toSequent φ hsd).insertAnt (m + 1) hm1_lab ψ.box).insertAnt (m + 1)
                (by rw [TreeSequent.labels_insertAnt]; exact hm1_lab) ψ := by
            have hsd1 : sd1.toSequent φ hR1.1 =
                (sd.toSequent φ hsd).insertAnt (m + 1) hm1_lab ψ.box := by
              rw [← hbox]; exact sd.toSequent_setAnt hsd hm1 hr
            rw [sd1.toSequent_setAnt hR1.1 hm1 hs_lt, hs_f]
            ext ⟨x, y⟩ <;> simp [hsd1]
          have hsz_ge : (sd.toSequent φ hsd).size ≤ (sd2.toSequent φ hR2.1).size := by
            rw [hseq2, TreeSequent.size_def, TreeSequent.size_def]
            have ha := Finset.card_le_card ((subset_insertForm (m + 1) ψ.box
              (sd.toSequent φ hsd).ant).trans (subset_insertForm (m + 1) ψ _))
            simp only [TreeSequent.rel_insertAnt, TreeSequent.ant_insertAnt,
              TreeSequent.con_insertAnt]; omega
          obtain ⟨t₁, b₁, sdOut, hsdOut, hev₁, hne₁, hfin₁, hsp₁⟩ :=
            ih _ (by rw [← hp, hseq2]; exact TreeSequent.term_box4L hcand) sd2 hR2 rfl stk
          refine runBound_step
            (step_eval_box4L (m := m) (r := r) hsd stk hInitB hiL_nlt hiR_nlt hiB_lt rfl rfl
              hm hr hs_lt) hlen0
            ⟨t₁, b₁, sdOut, hsdOut,
              EvalProve.box4L hInit hNoStab hant hrel hcond (hseq2 ▸ hev₁), hne₁, hfin₁,
              fun j hj ↦ ?_⟩
          have hs := hsp₁ j hj
          have hmul := Nat.mul_le_mul_right (frameBits (numCanon (encodeFormula φ)))
            (Nat.sub_le_sub_left hsz_ge (2 * (numCanon (encodeFormula φ)) ^ 2 +
              3 * numCanon (encodeFormula φ)))
          have hs' := hs.trans (Nat.add_le_add_left hmul _)
          dsimp only [sd2, sd1] at hs' ⊢; exact hs'
        · have hiB_nlt : ¬ firstBox4L (encodeFormula φ) (evalState sd stk) 2 <
              sd.k * numCanon (encodeFormula φ) := fun hlt ↦ by
            rw [evalState_def] at hlt
            exact hBox4L ((firstBox4L_lt_iff hsd [false, false] stk).mp hlt)
          have hSat := TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L
          set r0 := nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0
          by_cases hr0 : r0 < numCanon (encodeFormula φ)
          · have hr0_f : nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0 <
                numCanon (encodeFormula φ) := hr0
            rw [nextLeafBox_def] at hr0_f
            obtain ⟨_, hpred0, hmin0⟩ := findFirst_spec (findFirst_lt_iff.mp hr0_f)
            have hr0_find : findFirst (numCanon (encodeFormula φ))
                (leafBoxPred (encodeFormula φ) (evalState sd stk) 2 0) = r0 :=
              (nextLeafBox_def _ _ _ _).symm
            rw [hr0_find, leafBoxPred_def, hk0, evalState_def] at hpred0
            rw [show (2 : ℕ) = ([false, false] : List Bool).length from rfl,
              seqConBit_encode hsd [false, false] stk le_rfl hr0] at hpred0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred0
            obtain ⟨ψ₀, hform0⟩ := (isBoxRank_encodeFormula_iff hr0).mp hpred0.1.2
            have hcon0 : (sd.k, ψ₀.box) ∈ (sd.toSequent φ hsd).con :=
              hform0 ▸ (sd.mem_con_formAt_iff hsd le_rfl hr0).mpr hpred0.2
            have hNoStab : ¬ (sd.toSequent φ hsd).IsStable := fun hS ↦
              hS.2 sd.k ψ₀ ((sd.isLeaf_toSequent_iff hsd).mpr rfl) hcon0
            have hklt := LineSeqData.k_lt_of_saturated_leafBox hR hSat hcon0
            let child0 := sd.extendBoxDBData r0 (boxSubRank (encodeFormula φ) r0)
            have hch0R := sd.reachable_extendBoxDB hR hSat hr0 hform0 hpred0.2
            let fr0 := mkFrame (numCanon (encodeFormula φ)) true (r0 + 1) sd.encode
            have ihChild : ∀ (r : ℕ) (hr : r < numCanon (encodeFormula φ)) (ψ : Formula ℕ)
                (hbox : formAt φ r = ψ.box) (hget : sd.getCon sd.k r = true) (stk' : List Bool),
                let ch := sd.extendBoxDBData r (boxSubRank (encodeFormula φ) r)
                have hchR := sd.reachable_extendBoxDB hR hSat hr hbox hget
                RunBound φ (evalState ch stk') stk'
                  (2 * (numCanon (encodeFormula φ)) ^ 2 + 3 * numCanon (encodeFormula φ) -
                    (ch.toSequent φ hchR.1).size) (EvalProve (ch.toSequent φ hchR.1)) := by
              intro r hr ψ hbox hget stk'
              have hchR := sd.reachable_extendBoxDB hR hSat hr hbox hget
              have hcon_r : (sd.k, ψ.box) ∈ (sd.toSequent φ hsd).con :=
                hbox ▸ (sd.mem_con_formAt_iff hsd le_rfl hr).mpr hget
              have hklt_r := LineSeqData.k_lt_of_saturated_leafBox hR hSat hcon_r
              refine ih _ ?_ _ hchR rfl stk'
              rw [← hp, sd.toSequent_extendBoxDB hsd hklt_r hr hbox]
              exact Prod.Lex.left _ _ (TreeSequent.termPhi1_extendBoxDB_lt hSat
                ((sd.isLeaf_toSequent_iff hsd).mpr rfl) hcon_r
                (fun hm ↦ by have := (sd.mem_labels_toSequent_iff hsd).mp hm; omega))
            have hcap : (fr0 ++ stk).length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
                3 * numCanon (encodeFormula φ) - (child0.toSequent φ hch0R.1).size) *
                frameBits (numCanon (encodeFormula φ)) ≤
                stk.length + (2 * (numCanon (encodeFormula φ)) ^ 2 +
                3 * numCanon (encodeFormula φ) - (sd.toSequent φ hsd).size) *
                frameBits (numCanon (encodeFormula φ)) := by
              have hcsz := child0.size_toSequent_le hch0R.1
              dsimp only [fr0]
              rw [List.length_append, length_mkFrame true (by omega) hsd]
              rw [sd.toSequent_extendBoxDB hsd hklt hr0 hform0, TreeSequent.size_extendBoxDB]
                at hcsz ⊢
              have :=
                mul_frame_step_le (F := frameBits (numCanon (encodeFormula φ))) hcsz (by omega)
              omega
            refine runBound_chain
              (step_eval_boxDB hsd hklt stk hInitB hiL_nlt hiR_nlt hiB_nlt hr0) hlen0 hcap
              (ihChild r0 hr0 ψ₀ hform0 hpred0.2 (fr0 ++ stk)) fun b₁ sd₁ hsd₁ hev₁ ↦ ?_
            cases b₁ with
            | true =>
              have hshort : EvalProve (sd.toSequent φ hsd) true := by
                rw [sd.toSequent_extendBoxDB hsd hklt hr0 hform0] at hev₁
                exact EvalProve.boxDB_short hSat hNoStab ((sd.isLeaf_toSequent_iff hsd).mpr rfl)
                  hcon0 (fun hm ↦ by have := (sd.mem_labels_toSequent_iff hsd).mp hm; omega) hev₁
              exact run_boxDB_loop φ sd hR hSat hNoStab ihChild (r0 + 1) (by omega)
                true sd₁ hsd₁ (fun _ ↦ hshort) (fun h ↦ Bool.noConfusion h) stk
            | false =>
              refine run_boxDB_loop φ sd hR hSat hNoStab ihChild (r0 + 1) (by omega)
                false sd₁ hsd₁ (fun h ↦ Bool.noConfusion h)
                (fun _ r' hr'lt hr' ψ' hbox' hget' ↦ ?_) stk
              by_cases heq : r' = r0
              · subst heq; obtain rfl : ψ' = ψ₀ := Formula.box.inj (hbox'.symm.trans hform0)
                exact hev₁
              · have hf := hmin0 r' (by omega)
                rw [leafBoxPred_def, hk0, evalState_def] at hf
                rw [show (2 : ℕ) = ([false, false] : List Bool).length from rfl,
                  seqConBit_encode hsd [false, false] stk le_rfl hr',
                  decide_eq_true (Nat.zero_le r'),
                  (isBoxRank_encodeFormula_iff hr').mpr ⟨ψ', hbox'⟩, hget'] at hf
                cases hf
          · have hStab : (sd.toSequent φ hsd).IsStable := ⟨hSat, fun x ψ hx hcon ↦ by
              have hxk : x = sd.k := (sd.isLeaf_toSequent_iff hsd).mp hx; subst hxk
              obtain ⟨_, r', hr', hform', hget'⟩ := (sd.mem_con_toSequent_iff hsd).mp hcon
              have hr0_f : nextLeafBox (encodeFormula φ) (evalState sd stk) 2 0 <
                  numCanon (encodeFormula φ) := by
                rw [nextLeafBox_def]
                exact findFirst_lt_iff.mpr ⟨r', hr', by
                  rw [leafBoxPred_def, hk0, evalState_def]
                  rw [show (2 : ℕ) = ([false, false] : List Bool).length from rfl,
                    seqConBit_encode hsd [false, false] stk le_rfl hr',
                    decide_eq_true (Nat.zero_le r'),
                    (isBoxRank_encodeFormula_iff hr').mpr ⟨ψ, hform'⟩, hget']; rfl⟩
              exact hr0 hr0_f⟩
            exact runBound_one hsd (.stable hStab)
              (step_eval_stable hsd stk hInitB hiL_nlt hiR_nlt hiB_nlt hr0) hlen0

/-- Explicit quartic polynomial $2 + (2X^2 + 3X) + (2X^2 + 3X)(2X^2 + 4X + 1)$ bounding the total
bit-length of every stack-machine configuration in terms of $N = |\mathsf{sufo}(\varphi)|$. -/
noncomputable def dfSpacePoly : Polynomial ℕ :=
  Polynomial.C 2 + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X) +
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X) *
      (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 1)

/-- Closed-form evaluation of `dfSpacePoly` at `n : ℕ`. -/
theorem eval_dfSpacePoly (n : ℕ) :
    dfSpacePoly.eval n =
      2 + (2 * n ^ 2 + 3 * n) + (2 * n ^ 2 + 3 * n) * (2 * n ^ 2 + 4 * n + 1) := by
  simp [dfSpacePoly]

/-- Halting, exact simulation, and quartic $O(|\mathsf{sufo}(\varphi)|^4)$ workspace bound for
the depth-first proof-search `while` loop on every formula `φ : Formula ℕ`. -/
theorem exists_whileHaltsAt_dfProve (φ : Formula ℕ) :
    ∃ t : ℕ, WhileHaltsAt dfProveInit dfProveStep φ t ∧
      (∀ s ≤ t, (whileState dfProveInit dfProveStep φ s).length ≤
        dfSpacePoly.eval φ.subformulas.card) ∧
      evalWhileBool dfProveInit dfProveStep φ = prove (TreeSequent.initSequent (0 : ℕ) φ) := by
  let N := numCanon (encodeFormula φ); let S := seqBits N; let F := frameBits N
  have hN_eq : N = φ.subformulas.card := numCanon_encodeFormula φ
  have hinit_eq : dfProveInit φ = evalState (LineSeqData.init N) [] := by
    simp [dfProveInit_def, dfProveInitRaw_def, evalState_def, LineSeqData.encode_def,
      LineSeqData.init_def, encodeUnary_def, N]
  obtain ⟨t, b, sdOut, hsdOut, hev, hne, hfin, hsp⟩ :=
    eval_from_evaluating φ (LineSeqData.init N) (LineSeqData.reachable_init φ) []
  have hst : ∀ s, whileState dfProveInit dfProveStep φ s =
      whileState (fun _ ↦ evalState (LineSeqData.init N) []) dfProveStep φ s :=
    fun s ↦ whileState_congr_init hinit_eq s
  have hhalt := step_ret_halt hsdOut b
  have hHalts : WhileHaltsAt dfProveInit dfProveStep φ t := by
    rw [whileHaltsAt_iff]
    exact ⟨by rw [hst t, hfin, hhalt]; rfl, fun k hk ↦ by rw [hst k]; exact hne k hk⟩
  have hS_eq : S = 2 * N ^ 2 + 3 * N := by
    dsimp only [S]; rw [seqBits_def, sq, Nat.add_mul, Nat.one_mul]; omega
  have hF_eq : F = 2 * N ^ 2 + 4 * N + 1 := by
    dsimp only [F]; rw [frameBits_def, seqBits_def, sq, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨t, hHalts, fun s hs ↦ ?_, ?_⟩
  · rw [hst s]
    have hle : (whileState (fun _ ↦ evalState (LineSeqData.init N) []) dfProveStep φ s).length ≤
        2 + S + (S - ((LineSeqData.init N).toSequent φ
          (LineSeqData.reachable_init φ).1).size) * F := by
      have hsp' := hsp s hs
      rw [List.length_nil, Nat.add_zero] at hsp'
      rw [← hS_eq] at hsp'; exact hsp'
    have hmul : (S - ((LineSeqData.init N).toSequent φ
        (LineSeqData.reachable_init φ).1).size) * F ≤ S * F :=
      Nat.mul_le_mul_right F (Nat.sub_le _ _)
    rw [eval_dfSpacePoly, ← hN_eq, ← hS_eq, ← hF_eq]; omega
  · rw [evalWhileBool_of_whileHaltsAt hHalts, hst t, hfin, hhalt]
    rw [LineSeqData.toSequent_init φ] at hev; simpa using hev.eq_prove

/-- Exact functional agreement of the depth-first `while`-loop machine with `prove` on
`TreeSequent.initSequent 0 φ`. -/
theorem evalWhileBool_dfProve (φ : Formula ℕ) :
    evalWhileBool dfProveInit dfProveStep φ = prove (TreeSequent.initSequent (0 : ℕ) φ) :=
  (exists_whileHaltsAt_dfProve φ).choose_spec.2.2

/-- Label-choice invariance of `prove` on initial sequents $\vdash x : \varphi$ over `ℕ`. -/
theorem prove_initSequent_eq_zero (x : ℕ) (φ : Formula ℕ) :
    prove (TreeSequent.initSequent x φ) = prove (TreeSequent.initSequent (0 : ℕ) φ) := by
  have hmap : (TreeSequent.initSequent x φ).mapLabels (Equiv.swap x 0) =
      TreeSequent.initSequent (0 : ℕ) φ := by
    ext ⟨a, b⟩
    · simp only [TreeSequent.mem_rel_mapLabels_iff, TreeSequent.rel_initSequent,
        Finset.notMem_empty]
    · simp only [TreeSequent.mem_ant_mapLabels_iff, TreeSequent.ant_initSequent,
        Finset.notMem_empty]
    · simp only [TreeSequent.mem_con_mapLabels_iff, TreeSequent.con_initSequent,
        Finset.mem_singleton, Prod.mk.injEq, Equiv.symm_swap, Equiv.swap_apply_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by split_ifs at h1 <;> omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], h2⟩⟩
  rw [← hmap, prove_mapLabels]

/-- Deterministic polynomial-space (`Turing.FinTM2`) computability of
`fun φ : Formula ℕ ↦ prove (TreeSequent.initSequent x φ)` for every label `x : ℕ`. -/
theorem computableInPolySpace_prove_initSequent (x : ℕ) :
    Computability.ComputableInPolySpace encodeFormula Computability.encodeBool
      (fun φ : Formula ℕ ↦ prove (TreeSequent.initSequent x φ)) := by
  refine (ComputableInPolySpace.evalWhileBool
    computableInPolyTime_dfProveInit.computableInPolySpace
    computableInPolyTime_dfProveStep.computableInPolySpace dfSpacePoly fun φ ↦ ?_).of_eq
      fun φ ↦ (evalWhileBool_dfProve φ).trans (prove_initSequent_eq_zero x φ).symm
  obtain ⟨t, ht, hsp, _⟩ := exists_whileHaltsAt_dfProve φ
  exact ⟨t, ht, fun s hs ↦ (hsp s hs).trans (dfSpacePoly.monotone_eval_nat
    (φ.card_subformulas_le_symbolLength.trans (symbolLength_le_length_encodeFormula φ)))⟩

/-- Membership of the `prove`-accepted formula language in `Computability.InPSPACE`. -/
theorem inPSPACE_proveAccepted (x : ℕ) :
    Computability.InPSPACE encodeFormula
      {φ : Formula ℕ | prove (TreeSequent.initSequent x φ) = true} := by
  rw [Computability.inPSPACE_iff]
  exact ⟨fun φ ↦ prove (TreeSequent.initSequent x φ), fun _ ↦ Iff.rfl,
    computableInPolySpace_prove_initSequent x⟩

end Papers.arxiv_2606_03484
