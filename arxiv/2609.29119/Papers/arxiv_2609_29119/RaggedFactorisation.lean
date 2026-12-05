module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.RouterBlocks
import Mathlib.Tactic

/-!
# Ragged Fourier Factorisation of Invertible Constant-Q Transforms (Theorem 1)

This module formalizes the dual-router block layer (`dualRouterBlockLayer`) and the complete
three-stage `LayeredCircuit` implementations of both the multi-band CQT analysis operator `T` and
the packed CQT synthesis operator `S` for Theorem 1 and Equations
(11)–(12) of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.dualRouterBlockLayer`,
  `Papers.arxiv_2609_29119.dualRouterBlockLayer_maxWidth_le`,
  `Papers.arxiv_2609_29119.dualRouterBlockLayer_eval`: genuine `BlockLayer` realization of the
  multi-band dual router `{u_λ}_λ ↦ ∑_λ R̃_λ u_λ` across unordered packed-pair blocks with real
  block width bounded by `factorisationWidthBound r (maxFanOut fb)`.
* `Papers.arxiv_2609_29119.cqtAnalysisCircuit`,
  `Papers.arxiv_2609_29119.packedSynthesisCircuit`,
  `Papers.arxiv_2609_29119.cqtAnalysisCircuit_eval`,
  `Papers.arxiv_2609_29119.packedSynthesisCircuit_eval`,
  `Papers.arxiv_2609_29119.ragged_fourier_factorisation`,
  `Papers.arxiv_2609_29119.ragged_fourier_factorisation_of_bandList`,
  `Papers.arxiv_2609_29119.ragged_fourier_factorisation_exampleMultiBandFilterbank`: three-stage
  layered circuits achieving exact depth `factorisationDepthBound r L fb.bandLen`, block width
  at most `factorisationWidthBound r (maxFanOut fb)`, exact evaluation of `cqtAnalysis` and
  `packedSynthesis`, exact round-trip inversion `S(T x) = x` under half-spectrum painlessness,
  concrete band-list factorisation without an abstract index type `Λ`, and instantiation on
  `exampleMultiBandFilterbank`.

## Source correspondence

* `\label{thm:factorisation}`, `\label{eq:width}` (Section 3.1, Theorem 1,
  Equations 11–12, lines 350–417) ↔ `dualRouterBlockLayer`, `dualRouterBlockLayer_maxWidth_le`,
  `dualRouterBlockLayer_eval`, `cqtAnalysisCircuit`, `packedSynthesisCircuit`,
  `cqtAnalysisCircuit_eval`, `packedSynthesisCircuit_eval`, `ragged_fourier_factorisation`,
  `ragged_fourier_factorisation_of_bandList`.
* `\label{sec:implementation}` (Section 4, concrete multi-band instantiation) ↔
  `ragged_fourier_factorisation_exampleMultiBandFilterbank`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 3b. Genuine Dual-Router `BlockLayer` -/

private def slotToBandPair {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    Σ l : Λ, Fin (fb.bandLen l) :=
  ⟨bandList[p.1], p.2⟩

private lemma slotToBandPair_injective {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hNodup : bandList.Nodup) :
    Function.Injective (slotToBandPair fb bandList) := by
  rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ heq
  dsimp [slotToBandPair] at heq
  have hi : i₁ = i₂ := Fin.ext ((hNodup.getElem_inj_iff).mp (Sigma.mk.inj_iff.mp heq).1)
  subst hi
  have hm : m₁ = m₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  subst hm
  rfl

private noncomputable def bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList)
    (s : Σ l : Λ, Fin (fb.bandLen l)) :
    Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i]) := by
  classical
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  let i : Fin bandList.length := ⟨bandList.idxOf s.1, hlt⟩
  exact ⟨i, Fin.cast (congrArg fb.bandLen (List.getElem_idxOf hlt).symm) s.2⟩

private lemma slotToBandPair_bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList) (s : Σ l : Λ, Fin (fb.bandLen l)) :
    slotToBandPair fb bandList (bandPairToSlot fb bandList hMem s) = s := by
  classical
  dsimp [slotToBandPair, bandPairToSlot]
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  have hi : bandList[bandList.idxOf s.1] = s.1 := List.getElem_idxOf hlt
  refine Sigma.ext hi ((Fin.heq_ext_iff (congrArg fb.bandLen hi)).mpr ?_)
  rfl

private lemma slotBin_bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList) (s : Σ l : Λ, Fin (fb.bandLen l)) :
    fb.slotBin bandList[(bandPairToSlot fb bandList hMem s).1]
        (bandPairToSlot fb bandList hMem s).2 = fb.slotBin s.1 s.2 ∧
      fb.window bandList[(bandPairToSlot fb bandList hMem s).1] = fb.window s.1 := by
  classical
  dsimp [bandPairToSlot]
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  have hi : bandList[bandList.idxOf s.1] = s.1 := List.getElem_idxOf hlt
  have haux : ∀ (l : Λ) (hl : l = s.1),
      fb.slotBin l (Fin.cast (congrArg fb.bandLen hl.symm) s.2) = fb.slotBin s.1 s.2 ∧
      fb.window l = fb.window s.1 := by
    rintro _ rfl; exact ⟨rfl, rfl⟩
  exact haux bandList[bandList.idxOf s.1] hi

private noncomputable def dualRouterMatA {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    Matrix (Fin (pairComplexCount L b)) (Fin (pairSlotList fb bandList b).length) ℂ :=
  Matrix.of fun c r ↦
    let p := (pairSlotList fb bandList b)[r]
    dualRouterMatrixA fb bandList[p.1] (packedPairEquiv L ⟨b, c⟩) p.2

private noncomputable def dualRouterMatB {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    Matrix (Fin (pairComplexCount L b)) (Fin (pairSlotList fb bandList b).length) ℂ :=
  Matrix.of fun c r ↦
    let p := (pairSlotList fb bandList b)[r]
    dualRouterMatrixB fb bandList[p.1] (packedPairEquiv L ⟨b, c⟩) p.2

private noncomputable def dualRouterInSrc {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ b : Fin (L / 2 + 1), Fin (2 * (pairSlotList fb bandList b).length)) :
    Option (Fin (2 * (bandList.map fb.bandLen).sum) × Bool) :=
  let u := unpackIndexEquiv (pairSlotList fb bandList p.1).length p.2
  let slotIdx := bandSlotEquiv fb bandList (pairSlotList fb bandList p.1)[u.1]
  some ((unpackIndexEquiv (bandList.map fb.bandLen).sum).symm (slotIdx, u.2), false)

private lemma dualRouterInSrc_noDup {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    ∀ p₁ p₂ i s₁ s₂,
      dualRouterInSrc fb bandList p₁ = some (i, s₁) →
      dualRouterInSrc fb bandList p₂ = some (i, s₂) → p₁ = p₂ := by
  intro p₁ p₂ i s₁ s₂ h₁ h₂
  dsimp only [dualRouterInSrc] at h₁ h₂
  have hpair := (unpackIndexEquiv _).symm.injective
    ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)
  have hslot := (bandSlotEquiv fb bandList).injective (Prod.mk.inj hpair).1
  have hq : (⟨p₁.1, (unpackIndexEquiv _ p₁.2).1⟩ :
      Σ b : Fin (L / 2 + 1), Fin (pairSlotList fb bandList b).length) =
      ⟨p₂.1, (unpackIndexEquiv _ p₂.2).1⟩ :=
    pairSlotList_getElem_injective fb bandList hslot
  have hb : p₁.1 = p₂.1 := (Sigma.mk.inj_iff.mp hq).1
  rcases p₁ with ⟨b₁, idx₁⟩
  rcases p₂ with ⟨b₂, idx₂⟩
  dsimp at hb
  subst hb
  have hr : (unpackIndexEquiv _ idx₁).1 = (unpackIndexEquiv _ idx₂).1 :=
    eq_of_heq (Sigma.mk.inj_iff.mp hq).2
  have hidx : idx₁ = idx₂ := (unpackIndexEquiv _).injective (Prod.ext hr (Prod.mk.inj hpair).2)
  subst hidx
  rfl

/-- Genuine `BlockLayer` realizing the multi-band dual router `{u_λ}_λ ↦ ∑_λ R̃_λ u_λ` with
`L / 2 + 1` independent blocks corresponding to the unordered packed pairs `{b, L - b}`. -/
noncomputable def dualRouterBlockLayer {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    BlockLayer (2 * (bandList.map fb.bandLen).sum) (2 * L) where
  numBlocks := L / 2 + 1
  inDim b := 2 * (pairSlotList fb bandList b).length
  outDim b := 2 * pairComplexCount L b
  mat b := conjLinearToRealMatrix (dualRouterMatA fb bandList b) (dualRouterMatB fb bandList b)
  inSrc := dualRouterInSrc fb bandList
  inNoDup := dualRouterInSrc_noDup fb bandList
  outSrc j := some ((routerInEquiv L).symm j, false)
  outNoDup _ _ _ _ _ h₁ h₂ :=
    (routerInEquiv L).symm.injective
      ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)

/-- The real block width of `dualRouterBlockLayer` is bounded by `factorisationWidthBound r D`. -/
theorem dualRouterBlockLayer_maxWidth_le {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList) :
    (dualRouterBlockLayer fb bandList).maxWidth ≤ factorisationWidthBound r (maxFanOut fb) := by
  rw [BlockLayer.maxWidth_def]
  refine Finset.sup_le fun b _ ↦ Nat.max_le.mpr ⟨?_, ?_⟩
  · dsimp [dualRouterBlockLayer]
    rw [length_pairSlotList_eq_pairFanOut fb bandList hNodup hMem b]
    exact le_trans (two_mul_pairFanOut_le_two_mul_maxFanOut fb (pairBaseIdx L b))
      (two_mul_fanOut_le_factorisationWidthBound r (maxFanOut fb))
  · dsimp [dualRouterBlockLayer]
    exact le_trans (two_mul_pairComplexCount_le_four L b)
      (four_le_factorisationWidthBound r (maxFanOut fb))

private lemma dualRouterMatrix_eq_zero_of_not_mem_pairActiveSlots {L : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ) (b : Fin (L / 2 + 1))
    (c : Fin (pairComplexCount L b)) (l : Λ) (m : Fin (fb.bandLen l))
    (hnot : (⟨l, m⟩ : Σ l' : Λ, Fin (fb.bandLen l')) ∉ pairActiveSlots fb (pairBaseIdx L b)) :
    dualRouterMatrixA fb l (packedPairEquiv L ⟨b, c⟩) m = 0 ∧
      dualRouterMatrixB fb l (packedPairEquiv L ⟨b, c⟩) m = 0 := by
  set q := packedPairEquiv L ⟨b, c⟩
  have hpairq : packedPair L q = packedPair L (pairBaseIdx L b) := by
    have h := (pairRep_modPackedIdx_eq L q.val b).mp (by
      rw [modPackedIdx_coe_fin]
      exact pairRep_packedPairEquiv L ⟨b, c⟩)
    rwa [modPackedIdx_coe_fin] at h
  have hcoeff : ∀ k' : Fin (2 * L),
      k'.val = q.val ∨ k'.val = L - q.val →
      halfSpectrumLinearCoeff fb l k' m = 0 ∧ halfSpectrumConjCoeff fb l k' m = 0 := by
    intro k' hk'
    have hpairk : packedPair L (modPackedIdx L k'.val) = packedPair L (pairBaseIdx L b) :=
      (packedPair_modPackedIdx_eq_of_eq_or_sub q k'.val hk').trans hpairq
    cases hslot : fb.slotBin l m with
    | none =>
      rw [halfSpectrumLinearCoeff_def, halfSpectrumConjCoeff_def]
      simp [selectionMatrix_apply, hslot]
    | some k =>
      by_cases hkk' : k = k'
      · subst hkk'
        have hw : fb.window l k = 0 := by
          by_contra hwnz
          apply hnot
          rw [mem_pairActiveSlots_iff]
          exact ⟨k, hslot, hwnz, hpairk⟩
        rw [halfSpectrumLinearCoeff_def, halfSpectrumConjCoeff_def]
        simp [dualWindow_def, hw]
      · have hne : (some k : Option (Fin (2 * L))) ≠ some k' := fun h ↦ hkk' (Option.some.inj h)
        rw [halfSpectrumLinearCoeff_def, halfSpectrumConjCoeff_def]
        simp [selectionMatrix_apply, hslot, hne]
  have h1 := hcoeff ⟨q.val, by omega⟩ (Or.inl rfl)
  have h2 := hcoeff ⟨L - q.val, by omega⟩ (Or.inr rfl)
  simp [dualRouterMatrixA_apply, dualRouterMatrixB_apply, h1.1, h1.2, h2.1, h2.2]

private lemma dualRouterBlockMat_eval {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList)
    (b : Fin (L / 2 + 1)) (c : Fin (pairComplexCount L b))
    (u : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    ((dualRouterMatA fb bandList b).mulVec
        (fun r ↦ let p := (pairSlotList fb bandList b)[r]; u bandList[p.1] p.2) +
      (dualRouterMatB fb bandList b).mulVec
        (star fun r ↦ let p := (pairSlotList fb bandList b)[r]; u bandList[p.1] p.2)) c =
      (∑ l : Λ, dualRouter fb l (u l)) (packedPairEquiv L ⟨b, c⟩) := by
  classical
  set q := packedPairEquiv L ⟨b, c⟩
  rw [Finset.sum_apply]
  have hrhs :
      (∑ l : Λ, dualRouter fb l (u l) q) =
        ∑ s : Σ l : Λ, Fin (fb.bandLen l),
          (dualRouterMatrixA fb s.1 q s.2 * u s.1 s.2 +
            dualRouterMatrixB fb s.1 q s.2 * star (u s.1 s.2)) := by
    have hsplit :
        (∑ l : Λ, dualRouter fb l (u l) q) =
          ∑ l : Λ, ∑ m : Fin (fb.bandLen l),
            (dualRouterMatrixA fb l q m * u l m + dualRouterMatrixB fb l q m * star (u l m)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [dualRouter_eq_conjLinearOp, conjLinearOp_def]
      simp [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    rw [hsplit]
    symm
    exact Fintype.sum_sigma fun s : Σ l : Λ, Fin (fb.bandLen l) ↦
      dualRouterMatrixA fb s.1 q s.2 * u s.1 s.2 + dualRouterMatrixB fb s.1 q s.2 * star (u s.1 s.2)
  rw [hrhs]
  have hsub :
      (∑ s : Σ l : Λ, Fin (fb.bandLen l),
        (dualRouterMatrixA fb s.1 q s.2 * u s.1 s.2 +
          dualRouterMatrixB fb s.1 q s.2 * star (u s.1 s.2))) =
      ∑ s ∈ pairActiveSlots fb (pairBaseIdx L b),
        (dualRouterMatrixA fb s.1 q s.2 * u s.1 s.2 +
          dualRouterMatrixB fb s.1 q s.2 * star (u s.1 s.2)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    have hz := dualRouterMatrix_eq_zero_of_not_mem_pairActiveSlots fb b c s.1 s.2 hs
    change dualRouterMatrixA fb s.1 q s.2 = 0 ∧ dualRouterMatrixB fb s.1 q s.2 = 0 at hz
    rw [hz.1, hz.2]
    simp
  rw [hsub]
  dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, dualRouterMatA, dualRouterMatB,
    Matrix.of_apply, Pi.star_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun (r : Fin (pairSlotList fb bandList b).length) _ ↦
      slotToBandPair fb bandList (pairSlotList fb bandList b)[r]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r _
    rcases (mem_pairSlotList_iff fb bandList b _).mp (List.getElem_mem r.isLt) with
      ⟨k, hslot, hw, hrep⟩
    rw [mem_pairActiveSlots_iff]
    exact ⟨k, hslot, hw, (pairRep_modPackedIdx_eq L k.val b).mp hrep⟩
  · intro r₁ _ r₂ _ heq
    have hp := slotToBandPair_injective fb bandList hNodup heq
    exact Fin.ext (((nodup_pairSlotList fb bandList b).getElem_inj_iff).mp hp)
  · intro s hs
    rw [mem_pairActiveSlots_iff] at hs
    rcases hs with ⟨k, hslot, hw, hpair⟩
    have hsb := slotBin_bandPairToSlot fb bandList hMem s
    have hp_mem : List.Mem (bandPairToSlot fb bandList hMem s) (pairSlotList fb bandList b) := by
      rw [mem_pairSlotList_iff, hsb.1, hsb.2]
      exact ⟨k, hslot, hw, (pairRep_modPackedIdx_eq L k.val b).mpr hpair⟩
    have hlt_r : (pairSlotList fb bandList b).idxOf (bandPairToSlot fb bandList hMem s) <
        (pairSlotList fb bandList b).length :=
      List.idxOf_lt_length_iff.mpr hp_mem
    let r : Fin (pairSlotList fb bandList b).length :=
      ⟨(pairSlotList fb bandList b).idxOf (bandPairToSlot fb bandList hMem s), hlt_r⟩
    refine ⟨r, Finset.mem_univ r, ?_⟩
    dsimp [r]
    rw [List.getElem_idxOf hlt_r]
    exact slotToBandPair_bandPairToSlot fb bandList hMem s

private lemma dualRouterBlockLayer_blockInput {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (u : (l : Λ) → Fin (fb.bandLen l) → ℂ)
    (b : Fin (L / 2 + 1)) (i : Fin (2 * (pairSlotList fb bandList b).length)) :
    BlockLayer.blockInput (dualRouterBlockLayer fb bandList) (packBandFamily fb bandList u) b i =
      unpackSignal (fun r : Fin (pairSlotList fb bandList b).length ↦
        let p := (pairSlotList fb bandList b)[r]; u bandList[p.1] p.2) i := by
  dsimp only [dualRouterBlockLayer]
  rw [BlockLayer.blockInput_def]
  change (match dualRouterInSrc fb bandList ⟨b, i⟩ with
    | none => 0
    | some (j, false) => packBandFamily fb bandList u j
    | some (j, true) => -packBandFamily fb bandList u j) = _
  dsimp only [dualRouterInSrc]
  rw [packBandFamily_def, unpackSignal_def, unpackSignal_def]
  dsimp only
  have hfst : (unpackIndexEquiv (pairSlotList fb bandList b).length i).1 =
      ⟨i.val / 2, by omega⟩ :=
    Fin.ext (unpackIndexEquiv_fst (pairSlotList fb bandList b).length i)
  set idxL := (unpackIndexEquiv (bandList.map fb.bandLen).sum).symm
    (bandSlotEquiv fb bandList
      (pairSlotList fb bandList b)[(unpackIndexEquiv (pairSlotList fb bandList b).length i).1],
     (unpackIndexEquiv (pairSlotList fb bandList b).length i).2)
  have hmod : idxL.val % 2 = i.val % 2 := by
    dsimp only [idxL]
    rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
    dsimp only
    omega
  have hdiv : idxL.val / 2 =
      (bandSlotEquiv fb bandList (pairSlotList fb bandList b)[(⟨i.val / 2, by omega⟩ :
        Fin (pairSlotList fb bandList b).length)]).val := by
    dsimp only [idxL]
    rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
    dsimp only
    simp only [hfst]
    omega
  have hslot :
      (bandSlotEquiv fb bandList).symm ⟨idxL.val / 2, by omega⟩ =
        (pairSlotList fb bandList b)[(⟨i.val / 2, by omega⟩ :
          Fin (pairSlotList fb bandList b).length)] := by
    apply (bandSlotEquiv fb bandList).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hdiv
  have hu : ∀ (q₁ q₂ : Σ k : Fin bandList.length, Fin (fb.bandLen bandList[k])),
      q₁ = q₂ → u bandList[q₁.1] q₁.2 = u bandList[q₂.1] q₂.2 := by
    rintro _ _ rfl; rfl
  simp only [hmod]
  split_ifs <;> exact congrArg _ (hu _ _ hslot)

/-- Exact evaluation of `dualRouterBlockLayer`: on any packed multi-band coefficient family
`packBandFamily fb bandList u`, it outputs `P⁻¹ (∑_λ R̃_λ u_λ)`. -/
theorem dualRouterBlockLayer_eval {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList)
    (u : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    (dualRouterBlockLayer fb bandList).eval (packBandFamily fb bandList u) =
      unpackSignal (∑ l : Λ, dualRouter fb l (u l)) := by
  ext j
  have hout : (dualRouterBlockLayer fb bandList).outSrc j =
      some ((routerInEquiv L).symm j, false) := rfl
  rw [BlockLayer.eval_def, hout]
  dsimp only
  set pOut := (routerInEquiv L).symm j
  have hbo : (dualRouterBlockLayer fb bandList).blockOutput (packBandFamily fb bandList u) pOut.1
      pOut.2 = ((dualRouterBlockLayer fb bandList).mat pOut.1).mulVec
        ((dualRouterBlockLayer fb bandList).blockInput (packBandFamily fb bandList u) pOut.1)
        pOut.2 :=
    congrFun (BlockLayer.blockOutput_def (dualRouterBlockLayer fb bandList)
      (packBandFamily fb bandList u) pOut.1) pOut.2
  rw [hbo]
  have hbi : BlockLayer.blockInput (dualRouterBlockLayer fb bandList)
      (packBandFamily fb bandList u) pOut.1 =
      unpackSignal (fun r : Fin (pairSlotList fb bandList pOut.1).length ↦
        let p := (pairSlotList fb bandList pOut.1)[r]; u bandList[p.1] p.2) :=
    funext (dualRouterBlockLayer_blockInput fb bandList u pOut.1)
  rw [hbi]
  have hmat := congrArg unpackSignal
    (packSignal_conjLinearToRealMatrix_mulVec
      (dualRouterMatA fb bandList pOut.1) (dualRouterMatB fb bandList pOut.1)
      (fun r ↦ let p := (pairSlotList fb bandList pOut.1)[r]; u bandList[p.1] p.2))
  rw [unpackSignal_packSignal] at hmat
  change (conjLinearToRealMatrix (dualRouterMatA fb bandList pOut.1)
      (dualRouterMatB fb bandList pOut.1)).mulVec
      (unpackSignal (fun r : Fin (pairSlotList fb bandList pOut.1).length ↦
        let p := (pairSlotList fb bandList pOut.1)[r]; u bandList[p.1] p.2)) pOut.2 = _
  rw [hmat]
  have hval := congrArg (fun v ↦ unpackSignal v pOut.2)
    (funext fun c ↦ dualRouterBlockMat_eval fb bandList hNodup hMem pOut.1 c u)
  dsimp only at hval
  rw [hval]
  have hj : routerInEquiv L pOut = j := Equiv.apply_symm_apply _ _
  rw [← hj, routerInEquiv_apply, unpackSignal_def, unpackSignal_def]
  dsimp only
  have hfst : (unpackIndexEquiv (pairComplexCount L pOut.1) pOut.2).1 =
      ⟨pOut.2.val / 2, by omega⟩ :=
    Fin.ext (unpackIndexEquiv_fst (pairComplexCount L pOut.1) pOut.2)
  have hmod : ((unpackIndexEquiv L).symm
      (packedPairEquiv L ⟨pOut.1, (unpackIndexEquiv (pairComplexCount L pOut.1) pOut.2).1⟩,
        (unpackIndexEquiv (pairComplexCount L pOut.1) pOut.2).2)).val % 2 = pOut.2.val % 2 := by
    rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
    dsimp only
    omega
  have hdiv : ((unpackIndexEquiv L).symm
      (packedPairEquiv L ⟨pOut.1, (unpackIndexEquiv (pairComplexCount L pOut.1) pOut.2).1⟩,
        (unpackIndexEquiv (pairComplexCount L pOut.1) pOut.2).2)).val / 2 =
      (packedPairEquiv L ⟨pOut.1,
        (⟨pOut.2.val / 2, by omega⟩ : Fin (pairComplexCount L pOut.1))⟩).val := by
    rw [unpackIndexEquiv_symm_val, hfst, unpackIndexEquiv_snd]
    dsimp only
    omega
  simp only [hmod]
  split_ifs <;>
    exact congrArg _ (congrArg (∑ l : Λ, dualRouter fb l (u l)) (Fin.ext hdiv.symm))

/-! ### 4. Three-Stage Factored CQT Circuits and Theorem 1 -/

private noncomputable def maxBandRadixDepth (r : ℕ) {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) : ℕ :=
  Finset.sup Finset.univ fun l ↦ radixDepth r (fb.bandLen l)

private lemma radixFactors_prod {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) : factors.prod = n :=
  ((isRadixFactorisation_iff r n factors).mp hf).2

private lemma radixFactors_pos {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) : ∀ m ∈ factors, 0 < m :=
  fun m hm ↦ by have := (((isRadixFactorisation_iff r n factors).mp hf).1 m hm).1; omega

/-- Three-stage layered circuit implementing the multi-band CQT analysis operator `T` from
Theorem 1: packed length-`L` FFT (`dftCircuit`), packed-pair router (`routerBlockLayer`), and
parallel band IFFTs (`directSumList invDftCircuit`). -/
noncomputable def cqtAnalysisCircuit {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (factorsL : List ℕ) (hfL : IsRadixFactorisation r L factorsL)
    (factorsM : Λ → List ℕ) (hfM : ∀ l : Λ, IsRadixFactorisation r (fb.bandLen l) (factorsM l))
    (hlenM : ∀ l : Λ, (factorsM l).length = radixDepth r (fb.bandLen l)) :
    LayeredCircuit (2 * L) (2 * (bandList.map fb.bandLen).sum) :=
  let stage1 := (dftCircuit factorsL).castDims
    (congrArg (2 * ·) (radixFactors_prod hfL)) (congrArg (2 * ·) (radixFactors_prod hfL))
  let stage2 := LayeredCircuit.single (routerBlockLayer fb bandList)
  let bandCirc : (l : Λ) → LayeredCircuit (2 * fb.bandLen l) (2 * fb.bandLen l) := fun l ↦
    (invDftCircuit (factorsM l)).castDims
      (congrArg (2 * ·) (radixFactors_prod (hfM l))) (congrArg (2 * ·) (radixFactors_prod (hfM l)))
  let stage3 := (LayeredCircuit.directSumList (fun l ↦ 2 * fb.bandLen l) bandCirc
    (maxBandRadixDepth r fb) bandList (fun l _ ↦ by
      rw [LayeredCircuit.depth_castDims, invDftCircuit_depth, hlenM l]
      exact Finset.le_sup (f := fun i ↦ radixDepth r (fb.bandLen i)) (Finset.mem_univ l))).castDims
    (sum_map_two_mul bandList fb.bandLen) (sum_map_two_mul bandList fb.bandLen)
  (stage1.comp stage2).comp stage3

/-- Three-stage layered circuit implementing the packed CQT synthesis operator `S` from
Theorem 1: parallel band FFTs (`directSumList dftCircuit`), packed-pair dual router
(`dualRouterBlockLayer`), and packed length-`L` IFFT (`invDftCircuit`). -/
noncomputable def packedSynthesisCircuit {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (factorsL : List ℕ) (hfL : IsRadixFactorisation r L factorsL)
    (factorsM : Λ → List ℕ) (hfM : ∀ l : Λ, IsRadixFactorisation r (fb.bandLen l) (factorsM l))
    (hlenM : ∀ l : Λ, (factorsM l).length = radixDepth r (fb.bandLen l)) :
    LayeredCircuit (2 * (bandList.map fb.bandLen).sum) (2 * L) :=
  let bandCirc : (l : Λ) → LayeredCircuit (2 * fb.bandLen l) (2 * fb.bandLen l) := fun l ↦
    (dftCircuit (factorsM l)).castDims
      (congrArg (2 * ·) (radixFactors_prod (hfM l))) (congrArg (2 * ·) (radixFactors_prod (hfM l)))
  let stage1 := (LayeredCircuit.directSumList (fun l ↦ 2 * fb.bandLen l) bandCirc
    (maxBandRadixDepth r fb) bandList (fun l _ ↦ by
      rw [LayeredCircuit.depth_castDims, dftCircuit_depth, hlenM l]
      exact Finset.le_sup (f := fun i ↦ radixDepth r (fb.bandLen i)) (Finset.mem_univ l))).castDims
    (sum_map_two_mul bandList fb.bandLen) (sum_map_two_mul bandList fb.bandLen)
  let stage2 := LayeredCircuit.single (dualRouterBlockLayer fb bandList)
  let stage3 := (invDftCircuit factorsL).castDims
    (congrArg (2 * ·) (radixFactors_prod hfL)) (congrArg (2 * ·) (radixFactors_prod hfL))
  (stage1.comp stage2).comp stage3

private lemma eval_cast_squareCircuit {m n : ℕ} (hm : m = n)
    (c : LayeredCircuit (2 * m) (2 * m)) (M : Matrix (Fin m) (Fin m) ℂ)
    (hc : ∀ w : Fin m → ℂ, packSignal (c.eval (unpackSignal w)) = M.mulVec w)
    (v : Fin n → ℂ) :
    packSignal ((c.castDims (congrArg (2 * ·) hm) (congrArg (2 * ·) hm)).eval
      (unpackSignal v)) =
      fun k : Fin n ↦ (M.mulVec (fun j : Fin m ↦ v (finCongr hm j))) ((finCongr hm).symm k) := by
  let e : Fin m ≃ Fin n := finCongr hm
  have hunp : (fun i : Fin (2 * m) ↦
      unpackSignal v (finCongr (congrArg (2 * ·) hm) i)) = unpackSignal (fun j ↦ v (e j)) := by
    ext i
    simp only [unpackSignal_def, finCongr_apply, Fin.val_cast, e]
    split_ifs <;> rfl
  ext k
  rw [packSignal_apply, LayeredCircuit.eval_castDims, LayeredCircuit.eval_castDims, hunp]
  have h0 := congrFun (congrArg unpackSignal (hc (fun j ↦ v (e j))))
    ⟨2 * (e.symm k).val, by omega⟩
  have h1 := congrFun (congrArg unpackSignal (hc (fun j ↦ v (e j))))
    ⟨2 * (e.symm k).val + 1, by omega⟩
  rw [unpackSignal_packSignal, unpackSignal_even] at h0
  rw [unpackSignal_packSignal, unpackSignal_odd] at h1
  have hc0 : (finCongr (congrArg (2 * ·) hm).symm ⟨2 * k.val, by omega⟩ : Fin (2 * m)) =
      ⟨2 * (e.symm k).val, by omega⟩ := Fin.ext (by simp [e])
  have hc1 : (finCongr (congrArg (2 * ·) hm).symm ⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) =
      ⟨2 * (e.symm k).val + 1, by omega⟩ := Fin.ext (by simp [e])
  rw [hc0, hc1, h0, h1, mul_comm Complex.I, Complex.re_add_im]

private lemma eval_cast_dftCircuit {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) (v : Fin n → ℂ) :
    packSignal (((dftCircuit factors).castDims
      (congrArg (2 * ·) (radixFactors_prod hf))
      (congrArg (2 * ·) (radixFactors_prod hf))).eval (unpackSignal v)) =
      (dftMatrix n).mulVec v := by
  have hm := radixFactors_prod hf
  rw [eval_cast_squareCircuit hm (dftCircuit factors) (dftMatrix factors.prod)
    (dftCircuit_eval (radixFactors_pos hf)) v]
  ext k
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp (finCongr hm).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dftMatrix_apply, dftMatrix_apply]
  congr 1
  have hprod : (factors.prod : ℂ) = (n : ℂ) := congrArg Nat.cast hm
  rw [hprod]
  rfl

private lemma eval_cast_invDftCircuit {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) (v : Fin n → ℂ) :
    packSignal (((invDftCircuit factors).castDims
      (congrArg (2 * ·) (radixFactors_prod hf))
      (congrArg (2 * ·) (radixFactors_prod hf))).eval (unpackSignal v)) =
      (invDftMatrix n).mulVec v := by
  have hm := radixFactors_prod hf
  rw [eval_cast_squareCircuit hm (invDftCircuit factors) (invDftMatrix factors.prod)
    (invDftCircuit_eval (radixFactors_pos hf)) v]
  ext k
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp (finCongr hm).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [invDftMatrix_apply, invDftMatrix_apply]
  have hprod : (factors.prod : ℂ) = (n : ℂ) := congrArg Nat.cast hm
  rw [hprod]
  rfl

/-- Exact evaluation of `cqtAnalysisCircuit` on any real input signal `x : Fin (2 * L) → ℝ`. -/
theorem cqtAnalysisCircuit_eval {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (factorsL : List ℕ) (hfL : IsRadixFactorisation r L factorsL)
    (factorsM : Λ → List ℕ) (hfM : ∀ l : Λ, IsRadixFactorisation r (fb.bandLen l) (factorsM l))
    (hlenM : ∀ l : Λ, (factorsM l).length = radixDepth r (fb.bandLen l))
    (x : Fin (2 * L) → ℝ) :
    (cqtAnalysisCircuit fb bandList factorsL hfL factorsM hfM hlenM).eval x =
      packBandFamily fb bandList (cqtAnalysis fb x) := by
  dsimp only [cqtAnalysisCircuit]
  rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, LayeredCircuit.eval_single]
  have h1 :
      ((dftCircuit factorsL).castDims
        (congrArg (2 * ·) (radixFactors_prod hfL))
        (congrArg (2 * ·) (radixFactors_prod hfL))).eval x =
        unpackSignal (packedSpectrum x) := by
    conv_lhs => rw [← unpackSignal_packSignal x]
    have h := congrArg unpackSignal (eval_cast_dftCircuit hfL (packSignal x))
    rwa [unpackSignal_packSignal, ← packedSpectrum_def] at h
  rw [h1, routerBlockLayer_eval, directSumList_eval_packBandFamily fb bandList
    (fun l ↦ (invDftCircuit (factorsM l)).castDims
      (congrArg (2 * ·) (radixFactors_prod (hfM l)))
      (congrArg (2 * ·) (radixFactors_prod (hfM l))))
    (fun l ↦ invDftMatrix (fb.bandLen l))
    (fun l _ v ↦ eval_cast_invDftCircuit (hfM l) v)]
  congr 1
  ext l m
  rw [bandRouter_packedSpectrum_eq_bandSpectrum, cqtAnalysis_apply, bandAnalysis_def]

/-- Exact evaluation of `packedSynthesisCircuit` on any packed multi-band coefficient family
`packBandFamily fb bandList c`. -/
theorem packedSynthesisCircuit_eval {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList)
    (factorsL : List ℕ) (hfL : IsRadixFactorisation r L factorsL)
    (factorsM : Λ → List ℕ) (hfM : ∀ l : Λ, IsRadixFactorisation r (fb.bandLen l) (factorsM l))
    (hlenM : ∀ l : Λ, (factorsM l).length = radixDepth r (fb.bandLen l))
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    (packedSynthesisCircuit fb bandList factorsL hfL factorsM hfM hlenM).eval
      (packBandFamily fb bandList c) = packedSynthesis fb c := by
  dsimp only [packedSynthesisCircuit]
  rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, LayeredCircuit.eval_single,
    directSumList_eval_packBandFamily fb bandList
      (fun l ↦ (dftCircuit (factorsM l)).castDims
        (congrArg (2 * ·) (radixFactors_prod (hfM l)))
        (congrArg (2 * ·) (radixFactors_prod (hfM l))))
      (fun l ↦ dftMatrix (fb.bandLen l))
      (fun l _ v ↦ eval_cast_dftCircuit (hfM l) v),
    dualRouterBlockLayer_eval fb bandList hNodup hMem]
  have h3 := congrArg unpackSignal
    (eval_cast_invDftCircuit hfL
      (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (c l))))
  rw [unpackSignal_packSignal] at h3
  rw [h3, packedSynthesis_def]

private lemma ragged_fourier_factorisation_for_list {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList)
    (hL : IsRadixFactorable r L) (hM : ∀ l : Λ, IsRadixFactorable r (fb.bandLen l)) :
    ∃ (cAna : LayeredCircuit (2 * L) (2 * (bandList.map fb.bandLen).sum))
      (cSyn : LayeredCircuit (2 * (bandList.map fb.bandLen).sum) (2 * L)),
      cAna.depth = factorisationDepthBound r L fb.bandLen ∧
      cAna.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      cSyn.depth = factorisationDepthBound r L fb.bandLen ∧
      cSyn.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      (∀ x : Fin (2 * L) → ℝ,
        unpackBandFamily fb bandList (cAna.eval x) = cqtAnalysis fb x) ∧
      (∀ c : (l : Λ) → Fin (fb.bandLen l) → ℂ,
        cSyn.eval (packBandFamily fb bandList c) = packedSynthesis fb c) ∧
      (IsPainlessHalfSpectrum fb → ∀ x : Fin (2 * L) → ℝ, cSyn.eval (cAna.eval x) = x) := by
  rcases radixDepth_spec hL with ⟨factorsL, hfL, hlenL⟩
  have hspecM : ∀ l : Λ, ∃ factors : List ℕ,
      IsRadixFactorisation r (fb.bandLen l) factors ∧
        factors.length = radixDepth r (fb.bandLen l) :=
    fun l ↦ radixDepth_spec (hM l)
  choose factorsM hfM hlenM using hspecM
  let cAna := cqtAnalysisCircuit fb bandList factorsL hfL factorsM hfM hlenM
  let cSyn := packedSynthesisCircuit fb bandList factorsL hfL factorsM hfM hlenM
  refine ⟨cAna, cSyn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [cAna, cqtAnalysisCircuit]
    rw [factorisationDepthBound_def]
    simp [hlenL, maxBandRadixDepth]
  · dsimp [cAna, cqtAnalysisCircuit]
    refine le_trans (LayeredCircuit.width_comp_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
    · refine le_trans (LayeredCircuit.width_comp_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · rw [LayeredCircuit.width_castDims]
        exact le_trans (dftCircuit_width_le hfL)
          (two_mul_radix_le_factorisationWidthBound r (maxFanOut fb))
      · rw [LayeredCircuit.width_single]
        exact routerBlockLayer_maxWidth_le fb bandList hNodup hMem
    · rw [LayeredCircuit.width_castDims]
      refine le_trans (LayeredCircuit.width_directSumList_le _ _ _ (2 * r) _ _ fun l _ ↦ ?_) ?_
      · rw [LayeredCircuit.width_castDims]
        exact invDftCircuit_width_le (hfM l)
      · exact Nat.max_le.mpr ⟨two_mul_radix_le_factorisationWidthBound r (maxFanOut fb),
          le_trans (by decide : 1 ≤ 4) (four_le_factorisationWidthBound r (maxFanOut fb))⟩
  · dsimp [cSyn, packedSynthesisCircuit]
    rw [factorisationDepthBound_def]
    simp only [LayeredCircuit.depth_comp, LayeredCircuit.depth_castDims,
      LayeredCircuit.depth_directSumList, LayeredCircuit.depth_single, invDftCircuit_depth, hlenL,
      maxBandRadixDepth]
    omega
  · dsimp [cSyn, packedSynthesisCircuit]
    refine le_trans (LayeredCircuit.width_comp_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
    · refine le_trans (LayeredCircuit.width_comp_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · rw [LayeredCircuit.width_castDims]
        refine le_trans (LayeredCircuit.width_directSumList_le _ _ _ (2 * r) _ _ fun l _ ↦ ?_) ?_
        · rw [LayeredCircuit.width_castDims]
          exact dftCircuit_width_le (hfM l)
        · exact Nat.max_le.mpr ⟨two_mul_radix_le_factorisationWidthBound r (maxFanOut fb),
            le_trans (by decide : 1 ≤ 4) (four_le_factorisationWidthBound r (maxFanOut fb))⟩
      · rw [LayeredCircuit.width_single]
        exact dualRouterBlockLayer_maxWidth_le fb bandList hNodup hMem
    · rw [LayeredCircuit.width_castDims]
      exact le_trans (invDftCircuit_width_le hfL)
        (two_mul_radix_le_factorisationWidthBound r (maxFanOut fb))
  · intro x
    rw [cqtAnalysisCircuit_eval, unpackBandFamily_packBandFamily fb bandList hMem]
  · intro c
    exact packedSynthesisCircuit_eval fb bandList hNodup hMem factorsL hfL factorsM hfM hlenM c
  · intro hpainless x
    dsimp [cAna, cSyn]
    rw [cqtAnalysisCircuit_eval,
      packedSynthesisCircuit_eval fb bandList hNodup hMem factorsL hfL factorsM hfM hlenM,
      packedSynthesis_cqtAnalysis fb hpainless x]

/-- **Theorem 1** (`\label{thm:factorisation}`, Equations 11–12 of Franchino, Moliner, and
Välimäki): for any multi-band CQT filterbank whose packed length `L` and band lengths `M_λ` are
radix-`r` factorable, both CQT analysis `T` and packed synthesis `S` admit explicit three-stage
layered circuits of sequential depth `τ_r(L) + 1 + max_λ τ_r(M_λ)` and real block width at most
`max {2r, 4, 2D}`, achieving exact round-trip reconstruction `S(T x) = x` under half-spectrum
painlessness. -/
theorem ragged_fourier_factorisation {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hL : IsRadixFactorable r L)
    (hM : ∀ l : Λ, IsRadixFactorable r (fb.bandLen l)) :
    ∃ (bandList : List Λ) (_ : bandList.Nodup) (_ : ∀ l : Λ, l ∈ bandList)
      (cAna : LayeredCircuit (2 * L) (2 * (bandList.map fb.bandLen).sum))
      (cSyn : LayeredCircuit (2 * (bandList.map fb.bandLen).sum) (2 * L)),
      cAna.depth = factorisationDepthBound r L fb.bandLen ∧
      cAna.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      cSyn.depth = factorisationDepthBound r L fb.bandLen ∧
      cSyn.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      (∀ x : Fin (2 * L) → ℝ,
        unpackBandFamily fb bandList (cAna.eval x) = cqtAnalysis fb x) ∧
      (∀ c : (l : Λ) → Fin (fb.bandLen l) → ℂ,
        cSyn.eval (packBandFamily fb bandList c) = packedSynthesis fb c) ∧
      (IsPainlessHalfSpectrum fb → ∀ x : Fin (2 * L) → ℝ, cSyn.eval (cAna.eval x) = x) := by
  classical
  let bandList : List Λ := Finset.univ.toList
  have hNodup : bandList.Nodup := Finset.nodup_toList Finset.univ
  have hMem : ∀ l : Λ, l ∈ bandList := fun l ↦ Finset.mem_toList.mpr (Finset.mem_univ l)
  rcases ragged_fourier_factorisation_for_list fb bandList hNodup hMem hL hM with
    ⟨cAna, cSyn, hAnaD, hAnaW, hSynD, hSynW, hAnaE, hSynE, hInv⟩
  exact ⟨bandList, hNodup, hMem, cAna, cSyn, hAnaD, hAnaW, hSynD, hSynW, hAnaE, hSynE, hInv⟩

/-- Summing `l[i]` over `List.finRange l.length` recovers `l.sum`. -/
theorem sum_map_finRange_getElem (l : List ℕ) :
    ((List.finRange l.length).map fun i ↦ l[i]).sum = l.sum := by
  simp

/-- **Theorem 1** for a concrete finite list of CQT bands specified
directly by their lengths `bandLens : List ℕ`, spectral windows, and slot assignments (without
needing an abstract index type `Λ`): constructs explicit three-stage layered circuits
`cAna : LayeredCircuit (2 * L) (2 * bandLens.sum)` and
`cSyn : LayeredCircuit (2 * bandLens.sum) (2 * L)` matching `cqtAnalysis` and `packedSynthesis`
with depth `factorisationDepthBound r L fb.bandLen`, block width at most
`factorisationWidthBound r (maxFanOut fb)`, and exact round-trip reconstruction under half-spectrum
painlessness. -/
theorem ragged_fourier_factorisation_of_bandList {L r : ℕ} [NeZero L]
    (bandLens : List ℕ)
    (window : Fin bandLens.length → Fin (2 * L) → ℝ)
    (slotBin : (i : Fin bandLens.length) → Fin bandLens[i] → Option (Fin (2 * L)))
    (hL : IsRadixFactorable r L) (hM : ∀ M ∈ bandLens, IsRadixFactorable r M) :
    let fb : CQTFilterbank L (Fin bandLens.length) := ⟨fun i ↦ bandLens[i], window, slotBin⟩
    ∃ (cAna : LayeredCircuit (2 * L) (2 * bandLens.sum))
      (cSyn : LayeredCircuit (2 * bandLens.sum) (2 * L)),
      cAna.depth = factorisationDepthBound r L fb.bandLen ∧
      cAna.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      cSyn.depth = factorisationDepthBound r L fb.bandLen ∧
      cSyn.width ≤ factorisationWidthBound r (maxFanOut fb) ∧
      (∀ x : Fin (2 * L) → ℝ,
        unpackBandFamily fb (List.finRange bandLens.length)
          (fun j ↦ cAna.eval x
            (finCongr (congrArg (2 * ·) (sum_map_finRange_getElem bandLens)) j)) =
          cqtAnalysis fb x) ∧
      (∀ c : (i : Fin bandLens.length) → Fin (fb.bandLen i) → ℂ,
        cSyn.eval (fun j ↦ packBandFamily fb (List.finRange bandLens.length) c
            (finCongr (congrArg (2 * ·) (sum_map_finRange_getElem bandLens).symm) j)) =
          packedSynthesis fb c) ∧
      (IsPainlessHalfSpectrum fb → ∀ x : Fin (2 * L) → ℝ, cSyn.eval (cAna.eval x) = x) := by
  intro fb
  have hsum : ((List.finRange bandLens.length).map fb.bandLen).sum = bandLens.sum :=
    sum_map_finRange_getElem bandLens
  have h2sum : 2 * ((List.finRange bandLens.length).map fb.bandLen).sum = 2 * bandLens.sum :=
    congrArg (2 * ·) hsum
  have hM' : ∀ i : Fin bandLens.length, IsRadixFactorable r (fb.bandLen i) :=
    fun i ↦ hM bandLens[i] (List.getElem_mem i.isLt)
  rcases ragged_fourier_factorisation_for_list fb (List.finRange bandLens.length)
      (List.nodup_finRange bandLens.length) (fun i ↦ List.mem_finRange i) hL hM' with
    ⟨cAna₀, cSyn₀, hAnaD, hAnaW, hSynD, hSynW, hAnaE, hSynE, hInv⟩
  let cAna : LayeredCircuit (2 * L) (2 * bandLens.sum) := cAna₀.castDims rfl h2sum
  let cSyn : LayeredCircuit (2 * bandLens.sum) (2 * L) := cSyn₀.castDims h2sum rfl
  refine ⟨cAna, cSyn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cAna] using hAnaD
  · simpa [cAna] using hAnaW
  · simpa [cSyn] using hSynD
  · simpa [cSyn] using hSynW
  · intro x
    have heval : (fun j ↦ cAna.eval x (finCongr h2sum j)) = cAna₀.eval x := by
      ext j
      simp only [cAna, LayeredCircuit.eval_castDims, finCongr_apply]
      congr 1
    exact (congrArg (unpackBandFamily fb (List.finRange bandLens.length)) heval).trans (hAnaE x)
  · intro c
    have heval : cSyn.eval (fun j ↦ packBandFamily fb (List.finRange bandLens.length) c
        (finCongr h2sum.symm j)) =
          cSyn₀.eval (packBandFamily fb (List.finRange bandLens.length) c) := by
      ext j
      simp only [cSyn, LayeredCircuit.eval_castDims, finCongr_apply]
      congr 1
    rw [heval]
    exact hSynE c
  · intro hpainless x
    have hcomp : cSyn.eval (cAna.eval x) = cSyn₀.eval (cAna₀.eval x) := by
      ext j
      simp only [cSyn, cAna, LayeredCircuit.eval_castDims, finCongr_apply]
      congr 1
    rw [hcomp]
    exact hInv hpainless x

/-- Non-vacuity instantiation of Theorem 1 (`ragged_fourier_factorisation`) on the concrete
ragged two-band filterbank `exampleMultiBandFilterbank` (`L = 2`, `r = 2`, `M_0 = 2`, `M_1 = 4`),
establishing exact round-trip circuit reconstruction `cSyn.eval (cAna.eval x) = x` for every
`x : Fin 4 → ℝ`. -/
theorem ragged_fourier_factorisation_exampleMultiBandFilterbank :
    ∃ (bandList : List (Fin 2)) (_ : bandList.Nodup) (_ : ∀ l : Fin 2, l ∈ bandList)
      (cAna : LayeredCircuit 4 (2 * (bandList.map exampleMultiBandFilterbank.bandLen).sum))
      (cSyn : LayeredCircuit (2 * (bandList.map exampleMultiBandFilterbank.bandLen).sum) 4),
      cAna.depth = factorisationDepthBound 2 2 exampleMultiBandFilterbank.bandLen ∧
      cAna.width ≤ factorisationWidthBound 2 (maxFanOut exampleMultiBandFilterbank) ∧
      cSyn.depth = factorisationDepthBound 2 2 exampleMultiBandFilterbank.bandLen ∧
      cSyn.width ≤ factorisationWidthBound 2 (maxFanOut exampleMultiBandFilterbank) ∧
      (∀ x : Fin 4 → ℝ,
        unpackBandFamily exampleMultiBandFilterbank bandList (cAna.eval x) =
          cqtAnalysis exampleMultiBandFilterbank x) ∧
      (∀ c : (l : Fin 2) → Fin (exampleMultiBandFilterbank.bandLen l) → ℂ,
        cSyn.eval (packBandFamily exampleMultiBandFilterbank bandList c) =
          packedSynthesis exampleMultiBandFilterbank c) ∧
      (∀ x : Fin 4 → ℝ, cSyn.eval (cAna.eval x) = x) := by
  have hrad := isRadixFactorable_exampleMultiBandFilterbank
  rcases ragged_fourier_factorisation exampleMultiBandFilterbank hrad.1 hrad.2 with
    ⟨bandList, hNodup, hMem, cAna, cSyn, hAnaD, hAnaW, hSynD, hSynW, hAnaE, hSynE, hInv⟩
  exact ⟨bandList, hNodup, hMem, cAna, cSyn, hAnaD, hAnaW, hSynD, hSynW, hAnaE, hSynE,
    hInv isPainlessHalfSpectrum_exampleMultiBandFilterbank⟩

end Papers.arxiv_2609_29119
