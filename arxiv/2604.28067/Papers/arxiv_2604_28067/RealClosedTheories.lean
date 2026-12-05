module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Hallucination, abstention,
   and computable inseparability", arXiv:2604.28067 (v2), https://arxiv.org/abs/2604.28067v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28067.TheoryResponders
public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2604_28067.RealClosedCompleteness
import Papers.arxiv_2604_28067.RealClosedSupport
import PaperLib.ModelTheory.Decidability.EffectiveProof
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Real Closed Fields: Decidability and Computable Responders

This module formalizes the Section 4 Remark decidable-theory responders for real closed fields from
Takuma Imamura, *"Hallucination, abstention, and computable inseparability"* (`arXiv:2604.28067v2`),
under standard Lean axioms. Building on `Papers.arxiv_2604_28067.TheoryResponders`,
`RealClosedCompleteness`, and `RealClosedSupport`, it establishes decidability of the theorem and
refutation sets and constructs sound, complete computable responders for both the ordered-field
theory `Theory.RCF` (`Language.ring.sum Language.order`) and the complete pure-ring theory of the
reals `Language.ring.completeTheory ℝ`.

## Main declarations

- `Papers.arxiv_2604_28067.rcf_decidable_and_responder`: decidability and computable
  sound/complete responder for `Theory.RCF`.
- `Papers.arxiv_2604_28067.ring_completeTheory_real_decidable_and_responder`: decidability and
  computable sound/complete responder for `Language.ring.completeTheory ℝ`.

## Source correspondence

- `hallucination.tex` (Section 4, Remark):
  - Decidable theories and computable responders instantiated on real closed fields:
    `rcf_decidable_and_responder`, `ring_completeTheory_real_decidable_and_responder`.
-/

public section

namespace Papers.arxiv_2604_28067

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- **Real closed fields (`Theory.RCF`).** The first-order theory of real closed ordered fields
has decidable theorem and refutation sets and admits a computable responder sound and complete on
all sentences of `Language.ring.sum Language.order`. -/
theorem rcf_decidable_and_responder :
    ComputablePred (· ∈ theoremSet Theory.RCF) ∧
      ComputablePred (· ∈ refutationSet Theory.RCF) ∧
      ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet Theory.RCF) (refutationSet Theory.RCF) ∧
      ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
        Computable q ∧ Function.Injective q ∧ Computable F ∧
        IsSoundOn q (theoremSet Theory.RCF) F ∧
        IsCompleteOn q {n | isSentenceCode (Language.ring.sum Language.order) n} F :=
  decidable_and_responder_of_theory rcf_isSatisfiable rcf_isComplete rcf_isDecidable

private instance instOrderedStructureRingOrder (M : Type*) [LE M] [Language.ring.Structure M] :
    @OrderedStructure (Language.ring.sum Language.order) M _ _
      (@Language.sumStructure Language.ring Language.order M _ (orderStructure M)) :=
  let _ := orderStructure M
  ⟨fun x ↦ (congrFun (relMap_sumInr (L₁ := Language.ring) leSymb) x).to_iff⟩

private theorem ring_completeTheory_real_isDecidable :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    (Language.ring.completeTheory ℝ).IsDecidable := by
  intro _
  let _ := Language.orderStructure ℝ
  set rZero := ComputableLanguage.encodeFunc (L := Language.ring) FirstOrder.Ring.zeroFunc
  set rOne := ComputableLanguage.encodeFunc (L := Language.ring) FirstOrder.Ring.oneFunc
  set rAdd := ComputableLanguage.encodeFunc (L := Language.ring) FirstOrder.Ring.addFunc
  set orZero := ComputableLanguage.encodeFunc
    (L := Language.ring.sum Language.order) (Sum.inl FirstOrder.Ring.zeroFunc)
  set orOne := ComputableLanguage.encodeFunc
    (L := Language.ring.sum Language.order) (Sum.inl FirstOrder.Ring.oneFunc)
  set orNeg := ComputableLanguage.encodeFunc
    (L := Language.ring.sum Language.order) (Sum.inl FirstOrder.Ring.negFunc)
  set orAdd := ComputableLanguage.encodeFunc
    (L := Language.ring.sum Language.order) (Sum.inl FirstOrder.Ring.addFunc)
  set orMul := ComputableLanguage.encodeFunc
    (L := Language.ring.sum Language.order) (Sum.inl FirstOrder.Ring.mulFunc)
  let gf : ℕ → ℕ → ℕ := fun n c ↦
    if n = 0 then (if c = rZero then orZero else orOne)
    else if n = 1 then orNeg
    else if c = rAdd then orAdd else orMul
  have hgf : Primrec₂ gf :=
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const rZero))
        (Primrec.const orZero) (Primrec.const orOne))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
        (Primrec.const orNeg)
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const rAdd))
          (Primrec.const orAdd) (Primrec.const orMul)))).to₂
  refine Theory.isDecidable_of_lhom
    (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order)
    gf (fun _ _ ↦ 0) hgf (Primrec₂.const 0) ?_ (fun r ↦ r.elim) ?_ rcf_isDecidable
  · intro n f
    cases f with
    | zero => simp only [gf, ↓reduceIte, rZero, orZero]; rfl
    | one =>
      have hne : ComputableLanguage.encodeFunc (L := Language.ring) FirstOrder.Ring.oneFunc ≠
          rZero := fun h ↦ by cases ComputableLanguage.encodeFunc_injective h
      simp only [gf, ↓reduceIte, hne, orOne]; rfl
    | neg => simp only [gf, Nat.reduceEqDiff, ↓reduceIte, orNeg]; rfl
    | add => simp only [gf, Nat.reduceEqDiff, ↓reduceIte, rAdd, orAdd]; rfl
    | mul =>
      have hne : ComputableLanguage.encodeFunc (L := Language.ring) FirstOrder.Ring.mulFunc ≠
          rAdd := fun h ↦ by cases ComputableLanguage.encodeFunc_injective h
      simp only [gf, Nat.reduceEqDiff, ↓reduceIte, hne, orMul]; rfl
  · intro σ
    let φ : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl
    rw [(Theory.completeTheory_isDeductivelyClosed ℝ).models_iff_mem,
      Language.mem_completeTheory, ← LHom.realize_onSentence ℝ φ σ]
    set τ := φ.onSentence σ
    constructor
    · intro hR
      rcases rcf_isComplete.2 τ with h | hnot
      · exact h
      · have hRnot : ℝ ⊨ ∼τ :=
          (Theory.models_sentence_iff.mp hnot) (Theory.ModelType.of Theory.RCF ℝ)
        exact ((Sentence.realize_not ℝ).mp hRnot hR).elim
    · intro hmod
      exact (Theory.models_sentence_iff.mp hmod) (Theory.ModelType.of Theory.RCF ℝ)

/-- **Real closed fields in the pure ring language (`(ℝ, +, *, -, 0, 1)`).**
`Language.ring.completeTheory ℝ` has decidable theorem and refutation sets and admits a computable
responder sound and complete on all `Language.ring` sentences. -/
theorem ring_completeTheory_real_decidable_and_responder :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
    ComputablePred (· ∈ theoremSet (Language.ring.completeTheory ℝ)) ∧
      ComputablePred (· ∈ refutationSet (Language.ring.completeTheory ℝ)) ∧
      ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet (Language.ring.completeTheory ℝ))
        (refutationSet (Language.ring.completeTheory ℝ)) ∧
      ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
        Computable q ∧ Function.Injective q ∧ Computable F ∧
        IsSoundOn q (theoremSet (Language.ring.completeTheory ℝ)) F ∧
        IsCompleteOn q {n | isSentenceCode Language.ring n} F := by
  intro _
  exact decidable_and_responder_of_theory (Theory.Model.isSatisfiable ℝ)
    (completeTheory_isComplete ℝ) ring_completeTheory_real_isDecidable

end Papers.arxiv_2604_28067
