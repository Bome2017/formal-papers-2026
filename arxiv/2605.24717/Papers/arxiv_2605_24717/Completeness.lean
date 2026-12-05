module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Giuseppe Greco,
   Alessandra Palmigiano, Mario Piazza, Andrea Sabatini, "Refutation calculi for lattice-based
   logics: from display to tableaux", arXiv:2605.24717, https://arxiv.org/abs/2605.24717.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Concept
public import Papers.arxiv_2605_24717.AlgebraicSemantics

/-!
# Cut Elimination, Concept-Lattice Completeness, and Polarity Completion for LE-Calculi

This module proves syntactic concept-lattice completeness and algebraic cut elimination for the
proper display calculus $\mathrm{D.LE}$, together with Gehrke filter-ideal polarity completion,
algebraic completeness of $\mathbf{L}_{\mathrm{LE}}$, and conservativity of $\mathrm{D.LE}$ and
$\mathbf{L}_{\mathrm{LE}}^*$ over $\mathbf{L}_{\mathrm{LE}}$ from `arXiv:2605.24717`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_24717.cutFreeConceptAlgebra`, `Sequent.valid_iff_dleCutFreeDeriv`,
  `Sequent.valid_iff_dleDeriv`, `DLEDeriv.cut_elimination`: syntactic concept-lattice completeness
  and algebraic cut elimination for $\mathrm{D.LE}$.
- `Papers.arxiv_2605_24717.BasicLEFilter`, `BasicLEIdeal`, `polarityAlgebra`,
  `BasicLEDeriv.iff_valid`, `BasicLEDeriv.iff_dleDeriv`, `BasicLEDeriv.iff_dleCutFreeDeriv`,
  `BasicLEDeriv.iff_residuatedLEDeriv`: Gehrke filter-ideal polarity completion, completeness of
  $\mathbf{L}_{\mathrm{LE}}$, and conservativity of $\mathrm{D.LE}$ and
  $\mathbf{L}_{\mathrm{LE}}^*$.

## Source correspondence

- Section 2, Preliminaries (completeness of $\mathrm{D.LE}$ w.r.t. complete $\mathcal{L}$-algebras
  and cut elimination for $\mathrm{D.LE}$): `cutFreeConceptAlgebra`,
  `Sequent.valid_iff_dleCutFreeDeriv`, `Sequent.valid_iff_dleDeriv`, `DLEDeriv.cut_elimination`.
- Section 4, Corollary 1 (`cor:completeness`: completeness of $\mathbf{L}_{\mathrm{LE}}$ and
  conservativity of $\mathrm{D.LE}$ and $\mathbf{L}_{\mathrm{LE}}^*$): `polarityAlgebra`,
  `BasicLEDeriv.iff_valid`, `BasicLEDeriv.iff_dleDeriv`, `BasicLEDeriv.iff_dleCutFreeDeriv`,
  `BasicLEDeriv.iff_residuatedLEDeriv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24717

universe u v w

private theorem turnstilePol_le_trans {α : Type*} [Preorder α] (e : Polarity) {a b c : α}
    (h₁ : turnstilePol (· ≤ ·) e a b) (h₂ : turnstilePol (· ≤ ·) e b c) :
    turnstilePol (· ≤ ·) e a c := by cases e <;> [exact le_trans h₁ h₂; exact le_trans h₂ h₁]

/-! ### Syntactic concept-lattice completeness and cut elimination for $\mathrm{D.LE}$ -/

/-- Cut-free derivability polarity relation on precedent and succedent display structures. -/
@[expose] def cutFreeRel {F G : Type*} (L : LESignature F G) (AtProp : Type*)
    (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) : Prop := DLECutFreeDeriv L ⟨X, Y⟩
/-- Formal concept lattice of cut-free $\underline{\mathrm{D.LE}}$-derivability. -/
abbrev CutFreeConcept {F G : Type*} (L : LESignature F G) (AtProp : Type*) :=
  Concept (PrecStruct L AtProp) (SuccStruct L AtProp) (cutFreeRel L AtProp)

/-- Canonical embedding of display structures into `CutFreeConcept`. -/
@[expose] def embedStruct {F G AtProp : Type*} {L : LESignature F G} :
    ∀ {s : Side}, Struct L AtProp s → CutFreeConcept L AtProp
  | .prec, X => Concept.ofObject (cutFreeRel L AtProp) X
  | .succ, Y => Concept.ofAttribute (cutFreeRel L AtProp) Y

/-- Syntactic concept operation interpreting $f \in \mathcal{F}$ via `Concept.ofObjects`. -/
def cutFreeOpF {F G AtProp : Type*} {L : LESignature F G} (f : F)
    (c : Fin (L.arityF f) → CutFreeConcept L AtProp) : CutFreeConcept L AtProp :=
  Concept.ofObjects (cutFreeRel L AtProp)
    { X | ∃ args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec),
        (∀ k, turnstilePol (· ≤ ·) (L.epsF f k) (embedStruct (args k)) (c k)) ∧ X = .hatF f args }

/-- Syntactic concept operation interpreting $g \in \mathcal{G}$ via `Concept.ofAttributes`. -/
def cutFreeOpG {F G AtProp : Type*} {L : LESignature F G} (g : G)
    (c : Fin (L.arityG g) → CutFreeConcept L AtProp) : CutFreeConcept L AtProp :=
  Concept.ofAttributes (cutFreeRel L AtProp)
    { Y | ∃ args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ),
        (∀ k, turnstilePol (· ≤ ·) (L.epsG g k) (c k) (embedStruct (args k))) ∧ Y = .checkG g args }

section CutFreeCompleteness
variable {F G AtProp : Type*} {L : LESignature F G}

@[simp, grind =] theorem cutFreeRel_iff (X : PrecStruct L AtProp) (Y : SuccStruct L AtProp) :
    cutFreeRel L AtProp X Y ↔ DLECutFreeDeriv L ⟨X, Y⟩ := Iff.rfl
@[simp, grind =] theorem embedStruct_prec (X : PrecStruct L AtProp) :
    embedStruct X = Concept.ofObject (cutFreeRel L AtProp) X := rfl
@[simp, grind =] theorem embedStruct_succ (Y : SuccStruct L AtProp) :
    embedStruct Y = Concept.ofAttribute (cutFreeRel L AtProp) Y := rfl
@[grind =] theorem embedStruct_prec_le_succ_iff (X : PrecStruct L AtProp)
    (Y : SuccStruct L AtProp) : embedStruct X ≤ embedStruct Y ↔ DLECutFreeDeriv L ⟨X, Y⟩ :=
  Concept.ofObject_le_ofAttribute_iff

private theorem mem_extent_iff_embed_le (X : PrecStruct L AtProp) (d : CutFreeConcept L AtProp) :
    X ∈ d.extent ↔ embedStruct X ≤ d := by
  rw [embedStruct_prec, Concept.ofObjects_le_iff, Set.singleton_subset_iff]
private theorem mem_intent_iff_le_embed (Y : SuccStruct L AtProp) (d : CutFreeConcept L AtProp) :
    Y ∈ d.intent ↔ d ≤ embedStruct Y := by
  rw [embedStruct_succ, Concept.le_ofAttributes_iff, Set.singleton_subset_iff]
private theorem le_iff_forall_le_embed (c₁ c₂ : CutFreeConcept L AtProp) :
    c₁ ≤ c₂ ↔ ∀ Y : SuccStruct L AtProp, c₂ ≤ embedStruct Y → c₁ ≤ embedStruct Y := by
  rw [← Concept.intent_subset_intent_iff]
  exact ⟨fun h Y hY ↦ (mem_intent_iff_le_embed Y c₁).mp (h ((mem_intent_iff_le_embed Y c₂).mpr hY)),
    fun h Y hY ↦ (mem_intent_iff_le_embed Y c₁).mpr (h Y ((mem_intent_iff_le_embed Y c₂).mp hY))⟩
private theorem le_iff_forall_embed_le (c₁ c₂ : CutFreeConcept L AtProp) :
    c₁ ≤ c₂ ↔ ∀ X : PrecStruct L AtProp, embedStruct X ≤ c₁ → embedStruct X ≤ c₂ := by
  rw [← Concept.extent_subset_extent_iff]
  exact ⟨fun h X hX ↦ (mem_extent_iff_embed_le X c₂).mp (h ((mem_extent_iff_embed_le X c₁).mpr hX)),
    fun h X hX ↦ (mem_extent_iff_embed_le X c₂).mpr (h X ((mem_extent_iff_embed_le X c₁).mp hX))⟩
private theorem embed_prec_le_of_rule {X₁ X₂ : PrecStruct L AtProp}
    (hr : ∀ Y : SuccStruct L AtProp, DLECutFreeDeriv L ⟨X₂, Y⟩ → DLECutFreeDeriv L ⟨X₁, Y⟩) :
    embedStruct X₁ ≤ embedStruct X₂ :=
  (le_iff_forall_le_embed _ _).mpr fun Y hY ↦
    (embedStruct_prec_le_succ_iff _ _).mpr (hr Y ((embedStruct_prec_le_succ_iff _ _).mp hY))
private theorem embed_succ_le_of_rule {Y₁ Y₂ : SuccStruct L AtProp}
    (hr : ∀ X : PrecStruct L AtProp, DLECutFreeDeriv L ⟨X, Y₁⟩ → DLECutFreeDeriv L ⟨X, Y₂⟩) :
    embedStruct Y₁ ≤ embedStruct Y₂ :=
  (le_iff_forall_embed_le _ _).mpr fun X hX ↦
    (embedStruct_prec_le_succ_iff _ _).mpr (hr X ((embedStruct_prec_le_succ_iff _ _).mp hX))
private theorem turnstilePol_embedStruct_iff (e : Polarity)
    (U : Struct L AtProp (Side.act e .prec)) (V : Struct L AtProp (Side.act e .succ)) :
    turnstilePol (· ≤ ·) e (embedStruct U) (embedStruct V) ↔
      DLECutFreeDeriv L (Sequent.ofPol e U V) := by
  cases e <;> exact embedStruct_prec_le_succ_iff _ _
private theorem turnstilePol_le_embedStruct_iff (e : Polarity)
    (d : CutFreeConcept L AtProp) (Z : Struct L AtProp (Side.act e .succ)) :
    turnstilePol (· ≤ ·) e d (embedStruct Z) ↔ ∀ X : Struct L AtProp (Side.act e .prec),
      turnstilePol (· ≤ ·) e (embedStruct X) d → DLECutFreeDeriv L (Sequent.ofPol e X Z) := by
  cases e with
  | pos => exact (le_iff_forall_embed_le d (embedStruct Z)).trans
             (forall₂_congr fun X _ ↦ embedStruct_prec_le_succ_iff X Z)
  | dual => exact (le_iff_forall_le_embed (embedStruct Z) d).trans
              (forall₂_congr fun X _ ↦ embedStruct_prec_le_succ_iff Z X)
private theorem turnstilePol_embedStruct_le_iff (e : Polarity)
    (W : Struct L AtProp (Side.act e .prec)) (d : CutFreeConcept L AtProp) :
    turnstilePol (· ≤ ·) e (embedStruct W) d ↔ ∀ Y : Struct L AtProp (Side.act e .succ),
      turnstilePol (· ≤ ·) e d (embedStruct Y) → DLECutFreeDeriv L (Sequent.ofPol e W Y) := by
  cases e with
  | pos => exact (le_iff_forall_le_embed (embedStruct W) d).trans
             (forall₂_congr fun Y _ ↦ embedStruct_prec_le_succ_iff W Y)
  | dual => exact (le_iff_forall_embed_le d (embedStruct W)).trans
              (forall₂_congr fun Y _ ↦ embedStruct_prec_le_succ_iff Y W)

private theorem cutFreeOpF_le_iff (f : F) (c : Fin (L.arityF f) → CutFreeConcept L AtProp)
    (d : CutFreeConcept L AtProp) : cutFreeOpF f c ≤ d ↔
      ∀ args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec),
        (∀ k, turnstilePol (· ≤ ·) (L.epsF f k) (embedStruct (args k)) (c k)) →
          embedStruct (.hatF f args) ≤ d := by
  rw [cutFreeOpF, Concept.ofObjects_le_iff]
  exact ⟨fun h args hargs ↦
      (mem_extent_iff_embed_le _ _).mp (@h (.hatF f args) ⟨args, hargs, rfl⟩),
    fun h _ ⟨args, hargs, hX⟩ ↦ hX ▸ (mem_extent_iff_embed_le _ _).mpr (h args hargs)⟩
private theorem embed_hatF_le_cutFreeOpF (f : F)
    (args : (k : Fin (L.arityF f)) → Struct L AtProp (Side.act (L.epsF f k) .prec))
    (c : Fin (L.arityF f) → CutFreeConcept L AtProp)
    (h : ∀ k, turnstilePol (· ≤ ·) (L.epsF f k) (embedStruct (args k)) (c k)) :
    embedStruct (.hatF f args) ≤ cutFreeOpF f c := (cutFreeOpF_le_iff f c _).mp le_rfl args h
private theorem le_cutFreeOpG_iff (g : G) (c : Fin (L.arityG g) → CutFreeConcept L AtProp)
    (d : CutFreeConcept L AtProp) : d ≤ cutFreeOpG g c ↔
      ∀ args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ),
        (∀ k, turnstilePol (· ≤ ·) (L.epsG g k) (c k) (embedStruct (args k))) →
          d ≤ embedStruct (.checkG g args) := by
  rw [cutFreeOpG, Concept.le_ofAttributes_iff]
  exact ⟨fun h args hargs ↦
      (mem_intent_iff_le_embed _ _).mp (@h (.checkG g args) ⟨args, hargs, rfl⟩),
    fun h _ ⟨args, hargs, hY⟩ ↦ hY ▸ (mem_intent_iff_le_embed _ _).mpr (h args hargs)⟩
private theorem cutFreeOpG_le_embed_checkG (g : G)
    (args : (k : Fin (L.arityG g)) → Struct L AtProp (Side.act (L.epsG g k) .succ))
    (c : Fin (L.arityG g) → CutFreeConcept L AtProp)
    (h : ∀ k, turnstilePol (· ≤ ·) (L.epsG g k) (c k) (embedStruct (args k))) :
    cutFreeOpG g c ≤ embedStruct (.checkG g args) := (le_cutFreeOpG_iff g c _).mp le_rfl args h

private theorem cutFreeOpF_mono_coord (f : F) (i : Fin (L.arityF f))
    (c : Fin (L.arityF f) → CutFreeConcept L AtProp) {a b : CutFreeConcept L AtProp}
    (hab : turnstilePol (· ≤ ·) (L.epsF f i) a b) :
    cutFreeOpF f (updateArg c i a) ≤ cutFreeOpF f (updateArg c i b) := by
  rw [cutFreeOpF_le_iff]; intro args hargs; refine embed_hatF_le_cutFreeOpF f args _ fun k ↦ ?_
  by_cases hk : k = i
  · subst hk; simpa using turnstilePol_le_trans (L.epsF f k) (by simpa using hargs k) hab
  · simpa [hk] using hargs k
private theorem cutFreeOpG_mono_coord (g : G) (j : Fin (L.arityG g))
    (c : Fin (L.arityG g) → CutFreeConcept L AtProp) {a b : CutFreeConcept L AtProp}
    (hab : turnstilePol (· ≤ ·) (L.epsG g j) a b) :
    cutFreeOpG g (updateArg c j a) ≤ cutFreeOpG g (updateArg c j b) := by
  rw [le_cutFreeOpG_iff]; intro args hargs; refine cutFreeOpG_le_embed_checkG g args _ fun k ↦ ?_
  by_cases hk : k = j
  · subst hk; simpa using turnstilePol_le_trans (L.epsG g k) hab (by simpa using hargs k)
  · simpa [hk] using hargs k

private theorem cutFreeOpF_complete (f : F) (i : Fin (L.arityF f))
    (c : Fin (L.arityF f) → CutFreeConcept L AtProp) (S : Set (CutFreeConcept L AtProp))
    (M : CutFreeConcept L AtProp) (hub : ∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsF f i) d M)
    (hlub : ∀ Z, (∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsF f i) d Z) →
      turnstilePol (· ≤ ·) (L.epsF f i) M Z) :
    cutFreeOpF f (updateArg c i M) = ⨆ d ∈ S, cutFreeOpF f (updateArg c i d) := by
  refine le_antisymm ?_ (iSup₂_le fun d hd ↦ cutFreeOpF_mono_coord f i c (hub d hd))
  rw [cutFreeOpF_le_iff]; intro args hargs; rw [le_iff_forall_le_embed]; intro Y hY
  have hall : ∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsF f i) d
      (embedStruct (.sharpF f i (fun k _ ↦ args k) Y)) := fun d hd ↦ by
    rw [turnstilePol_le_embedStruct_iff]; intro X hXd
    have hhat : embedStruct (.hatF f (plugF i (fun k _ ↦ args k) X)) ≤ embedStruct Y := by
      refine ((cutFreeOpF_le_iff f _ _).mp ((le_iSup₂_of_le d hd le_rfl).trans hY)) _ fun k ↦ ?_
      by_cases hk : k = i; · subst hk; simpa using hXd
      · simpa [hk] using hargs k
    rw [embedStruct_prec_le_succ_iff] at hhat
    simpa [plugF_restrict] using DLECutFreeDeriv.display (DisplayStep.hatFToSharpF f i _ Y) hhat
  have hstep := turnstilePol_le_trans (L.epsF f i) (by simpa using hargs i) (hlub _ hall)
  rw [embedStruct_prec_le_succ_iff]
  simpa using DLECutFreeDeriv.display (DisplayStep.sharpFToHatF f i (fun k _ ↦ args k) (args i) Y)
    ((turnstilePol_embedStruct_iff _ _ _).mp hstep)

private theorem cutFreeOpG_complete (g : G) (j : Fin (L.arityG g))
    (c : Fin (L.arityG g) → CutFreeConcept L AtProp) (S : Set (CutFreeConcept L AtProp))
    (M : CutFreeConcept L AtProp) (hlb : ∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsG g j) M d)
    (hglb : ∀ Z, (∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsG g j) Z d) →
      turnstilePol (· ≤ ·) (L.epsG g j) Z M) :
    cutFreeOpG g (updateArg c j M) = ⨅ d ∈ S, cutFreeOpG g (updateArg c j d) := by
  refine le_antisymm (le_iInf₂ fun d hd ↦ cutFreeOpG_mono_coord g j c (hlb d hd)) ?_
  rw [le_cutFreeOpG_iff]; intro args hargs; rw [le_iff_forall_embed_le]; intro X hX
  have hall : ∀ d ∈ S, turnstilePol (· ≤ ·) (L.epsG g j)
      (embedStruct (.flatG g j (fun k _ ↦ args k) X)) d := fun d hd ↦ by
    rw [turnstilePol_embedStruct_le_iff]; intro Y hdY
    have hchk : embedStruct X ≤ embedStruct (.checkG g (plugG j (fun k _ ↦ args k) Y)) := by
      refine ((le_cutFreeOpG_iff g _ _).mp (hX.trans (iInf₂_le_of_le d hd le_rfl))) _ fun k ↦ ?_
      by_cases hk : k = j; · subst hk; simpa using hdY
      · simpa [hk] using hargs k
    rw [embedStruct_prec_le_succ_iff] at hchk
    simpa [plugG_restrict] using DLECutFreeDeriv.display (DisplayStep.checkGToFlatG g j X _) hchk
  have hstep := turnstilePol_le_trans (L.epsG g j) (hglb _ hall) (by simpa using hargs j)
  rw [embedStruct_prec_le_succ_iff]
  simpa using DLECutFreeDeriv.display (DisplayStep.flatGToCheckG g j X (fun k _ ↦ args k) (args j))
    ((turnstilePol_embedStruct_iff _ _ _).mp hstep)

/-- Syntactic complete $\mathcal{L}$-algebra over `CutFreeConcept L AtProp`, proving completeness
of cut-free $\underline{\mathrm{D.LE}}$ with respect to complete $\mathcal{L}$-algebras. -/
@[expose] def cutFreeConceptAlgebra (L : LESignature F G) (AtProp : Type*) :
    CompleteLEAlgebra L (CutFreeConcept L AtProp) where
  opF := cutFreeOpF
  opG := cutFreeOpG
  opF_sSup_pos f i hi c S := by
    refine cutFreeOpF_complete f i c S (sSup S) (fun _ hd ↦ ?_) (fun _ h ↦ ?_)
    · rw [hi]; exact le_sSup hd
    · rw [hi]; exact sSup_le fun d hd ↦ by simpa [hi] using h d hd
  opF_sInf_dual f i hi c S := by
    refine cutFreeOpF_complete f i c S (sInf S) (fun _ hd ↦ ?_) (fun _ h ↦ ?_)
    · rw [hi]; exact sInf_le hd
    · rw [hi]; exact le_sInf fun d hd ↦ by simpa [hi] using h d hd
  opG_sInf_pos g j hj c S := by
    refine cutFreeOpG_complete g j c S (sInf S) (fun _ hd ↦ ?_) (fun _ h ↦ ?_)
    · rw [hj]; exact sInf_le hd
    · rw [hj]; exact le_sInf fun d hd ↦ by simpa [hj] using h d hd
  opG_sSup_dual g j hj c S := by
    refine cutFreeOpG_complete g j c S (sSup S) (fun _ hd ↦ ?_) (fun _ h ↦ ?_)
    · rw [hj]; exact le_sSup hd
    · rw [hj]; exact sSup_le fun d hd ↦ by simpa [hj] using h d hd

@[simp, grind =] theorem cutFreeConceptAlgebra_opF (f : F)
    (c : Fin (L.arityF f) → CutFreeConcept L AtProp) :
    (cutFreeConceptAlgebra L AtProp).opF f c = cutFreeOpF f c := rfl
@[simp, grind =] theorem cutFreeConceptAlgebra_opG (g : G)
    (c : Fin (L.arityG g) → CutFreeConcept L AtProp) :
    (cutFreeConceptAlgebra L AtProp).opG g c = cutFreeOpG g c := rfl

/-- Canonical atomic valuation in `cutFreeConceptAlgebra`, mapping `p` to the object concept of the
precedent formula `p`. -/
@[expose] def cutFreeVal (L : LESignature F G) (AtProp : Type*) (p : AtProp) :
    CutFreeConcept L AtProp :=
  embedStruct (.fml .prec (.var p))

@[simp, grind =] theorem cutFreeVal_apply (p : AtProp) :
    cutFreeVal L AtProp p = embedStruct (.fml .prec (.var p)) := rfl

private theorem bounds_pol_prec (e : Polarity) {φ : Formula L AtProp} {c : CutFreeConcept L AtProp}
    (h : embedStruct (.fml .prec φ) ≤ c ∧ c ≤ embedStruct (.fml .succ φ)) :
    turnstilePol (· ≤ ·) e (embedStruct (.fml (Side.act e .prec) φ)) c := by
  cases e <;> [exact h.1; exact h.2]
private theorem bounds_pol_succ (e : Polarity) {φ : Formula L AtProp} {c : CutFreeConcept L AtProp}
    (h : embedStruct (.fml .prec φ) ≤ c ∧ c ≤ embedStruct (.fml .succ φ)) :
    turnstilePol (· ≤ ·) e c (embedStruct (.fml (Side.act e .succ) φ)) := by
  cases e <;> [exact h.2; exact h.1]

/-- Syntactic approximation lemma for formulas in `cutFreeConceptAlgebra`: every formula sits
between its precedent object concept and its succedent attribute concept. -/
theorem cutFreeConceptAlgebra_evalFormula_bounds (φ : Formula L AtProp) :
    embedStruct (.fml .prec φ) ≤
        (cutFreeConceptAlgebra L AtProp).evalFormula (cutFreeVal L AtProp) φ ∧
      (cutFreeConceptAlgebra L AtProp).evalFormula (cutFreeVal L AtProp) φ ≤
        embedStruct (.fml .succ φ) := by
  let alg := cutFreeConceptAlgebra L AtProp; let v₀ := cutFreeVal L AtProp
  induction φ with
  | var p =>
    simp only [CompleteLEAlgebra.evalFormula_var, cutFreeVal_apply]
    exact ⟨le_rfl, (embedStruct_prec_le_succ_iff _ _).mpr (.idVar p)⟩
  | bot =>
    simp only [CompleteLEAlgebra.evalFormula_bot]
    exact ⟨(le_iff_forall_le_embed _ _).mpr fun Y _ ↦
      (embedStruct_prec_le_succ_iff _ _).mpr (.botW Y .botL), bot_le⟩
  | top =>
    simp only [CompleteLEAlgebra.evalFormula_top]
    exact ⟨le_top, (le_iff_forall_embed_le _ _).mpr fun X _ ↦
      (embedStruct_prec_le_succ_iff _ _).mpr (.topW X .topR)⟩
  | inf ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CompleteLEAlgebra.evalFormula_inf]
    refine ⟨le_inf ((embed_prec_le_of_rule fun _ ↦ .infL1 ψ₂).trans ih₁.1)
      ((embed_prec_le_of_rule fun _ ↦ .infL2 ψ₁).trans ih₂.1),
      (inf_le_inf ih₁.2 ih₂.2).trans ((le_iff_forall_embed_le _ _).mpr fun _ hX ↦ ?_)⟩
    obtain ⟨h₁, h₂⟩ := le_inf_iff.mp hX
    exact (embedStruct_prec_le_succ_iff _ _).mpr
      (.infR ((embedStruct_prec_le_succ_iff _ _).mp h₁) ((embedStruct_prec_le_succ_iff _ _).mp h₂))
  | sup ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CompleteLEAlgebra.evalFormula_sup]
    refine ⟨((le_iff_forall_le_embed _ _).mpr fun _ hY ↦ ?_).trans (sup_le_sup ih₁.1 ih₂.1),
      sup_le (ih₁.2.trans (embed_succ_le_of_rule fun _ ↦ .supR1 ψ₂))
        (ih₂.2.trans (embed_succ_le_of_rule fun _ ↦ .supR2 ψ₁))⟩
    obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hY
    exact (embedStruct_prec_le_succ_iff _ _).mpr
      (.supL ((embedStruct_prec_le_succ_iff _ _).mp h₁) ((embedStruct_prec_le_succ_iff _ _).mp h₂))
  | opF f φs ih =>
    simp only [CompleteLEAlgebra.evalFormula_opF, cutFreeConceptAlgebra_opF]
    refine ⟨(embed_prec_le_of_rule fun _ ↦ .opFL f φs).trans
      (embed_hatF_le_cutFreeOpF f _ _ fun k ↦ bounds_pol_prec (L.epsF f k) (ih k)),
      (cutFreeOpF_le_iff f (fun k ↦ alg.evalFormula v₀ (φs k)) _).mpr fun args hargs ↦ ?_⟩
    rw [embedStruct_prec_le_succ_iff]
    exact .opFR f args φs fun k ↦ (turnstilePol_embedStruct_iff _ _ _).mp
      (turnstilePol_le_trans (L.epsF f k) (hargs k) (bounds_pol_succ (L.epsF f k) (ih k)))
  | opG g φs ih =>
    simp only [CompleteLEAlgebra.evalFormula_opG, cutFreeConceptAlgebra_opG]
    refine ⟨(le_cutFreeOpG_iff g (fun k ↦ alg.evalFormula v₀ (φs k)) _).mpr fun args hargs ↦ ?_,
      (cutFreeOpG_le_embed_checkG g _ _ fun k ↦ bounds_pol_succ (L.epsG g k) (ih k)).trans
        (embed_succ_le_of_rule fun _ ↦ .opGR g φs)⟩
    rw [embedStruct_prec_le_succ_iff]
    exact .opGL g φs args fun k ↦ (turnstilePol_embedStruct_iff _ _ _).mp
      (turnstilePol_le_trans (L.epsG g k) (bounds_pol_prec (L.epsG g k) (ih k)) (hargs k))

private def sideBound {s : Side} (U : Struct L AtProp s) : Prop :=
  match s with
  | .prec => embedStruct U ≤ (cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) U
  | .succ => (cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) U ≤ embedStruct U
private theorem sideBound_act_prec {e : Polarity} (U : Struct L AtProp (Side.act e .prec)) :
    sideBound U ↔ turnstilePol (· ≤ ·) e (embedStruct U)
      ((cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) U) := by cases e <;> rfl
private theorem sideBound_act_succ {e : Polarity} (V : Struct L AtProp (Side.act e .succ)) :
    sideBound V ↔ turnstilePol (· ≤ ·) e
      ((cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) V) (embedStruct V) := by
  cases e <;> rfl

private theorem cutFreeConceptAlgebra_sideBound :
    ∀ {s : Side} (U : Struct L AtProp s), sideBound U := by
  intro s U; let alg := cutFreeConceptAlgebra L AtProp
  induction U with
  | fml s φ => cases s <;> [exact (cutFreeConceptAlgebra_evalFormula_bounds φ).1;
      exact (cutFreeConceptAlgebra_evalFormula_bounds φ).2]
  | unit s => cases s <;> [exact le_top; exact bot_le]
  | hatF f args ih =>
    simp only [sideBound, CompleteLEAlgebra.evalStruct_hatF, cutFreeConceptAlgebra_opF]
    exact embed_hatF_le_cutFreeOpF f args _ fun k ↦ (sideBound_act_prec (args k)).mp (ih k)
  | checkG g args ih =>
    simp only [sideBound, CompleteLEAlgebra.evalStruct_checkG, cutFreeConceptAlgebra_opG]
    exact cutFreeOpG_le_embed_checkG g args _ fun k ↦ (sideBound_act_succ (args k)).mp (ih k)
  | sharpF f i pas act ihp iha =>
    rw [sideBound_act_succ, CompleteLEAlgebra.evalStruct_sharpF]
    refine CompleteLEAlgebra.turnstilePol_sharpF_of_forall alg f i _ _
      (embedStruct (.sharpF f i pas act)) fun x hx ↦ ?_
    rw [cutFreeConceptAlgebra_opF] at hx
    rw [turnstilePol_le_embedStruct_iff]; intro X hXx
    have hhat : embedStruct (.hatF f (plugF i pas X)) ≤ embedStruct act := by
      refine (embed_hatF_le_cutFreeOpF f (plugF i pas X) _ ?_).trans (hx.trans iha)
      intro k; by_cases hk : k = i; · subst hk; simpa using hXx
      · simpa [hk] using (sideBound_act_prec (pas k hk)).mp (ihp k hk)
    rw [embedStruct_prec_le_succ_iff] at hhat
    simpa using DLECutFreeDeriv.display (DisplayStep.hatFToSharpF f i (plugF i pas X) act) hhat
  | flatG g j pas act ihp iha =>
    rw [sideBound_act_prec, CompleteLEAlgebra.evalStruct_flatG]
    refine CompleteLEAlgebra.turnstilePol_flatG_of_forall alg g j _ _
      (embedStruct (.flatG g j pas act)) fun y hy ↦ ?_
    rw [cutFreeConceptAlgebra_opG] at hy
    rw [turnstilePol_embedStruct_le_iff]; intro Y hyY
    have hchk : embedStruct act ≤ embedStruct (.checkG g (plugG j pas Y)) := by
      refine iha.trans (hy.trans (cutFreeOpG_le_embed_checkG g (plugG j pas Y) _ ?_))
      intro k; by_cases hk : k = j; · subst hk; simpa using hyY
      · simpa [hk] using (sideBound_act_succ (pas k hk)).mp (ihp k hk)
    rw [embedStruct_prec_le_succ_iff] at hchk
    simpa using DLECutFreeDeriv.display (DisplayStep.checkGToFlatG g j act (plugG j pas Y)) hchk

/-- Syntactic approximation lemma for precedent display structures in `cutFreeConceptAlgebra`. -/
theorem cutFreeConceptAlgebra_evalStruct_prec (X : PrecStruct L AtProp) :
    embedStruct X ≤ (cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) X :=
  cutFreeConceptAlgebra_sideBound X
/-- Dual syntactic approximation lemma for succedent display structures in
`cutFreeConceptAlgebra`. -/
theorem cutFreeConceptAlgebra_evalStruct_succ (Y : SuccStruct L AtProp) :
    (cutFreeConceptAlgebra L AtProp).evalStruct (cutFreeVal L AtProp) Y ≤ embedStruct Y :=
  cutFreeConceptAlgebra_sideBound Y

end CutFreeCompleteness

/-- Algebraic soundness and completeness of cut-free $\underline{\mathrm{D.LE}}$ with respect to
complete $\mathcal{L}$-algebras. -/
theorem Sequent.valid_iff_dleCutFreeDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} : Sequent.Valid L S ↔ DLECutFreeDeriv L S := by
  refine ⟨fun h ↦ ?_, DLECutFreeDeriv.valid⟩
  have hval := h (CutFreeConcept L AtProp) (cutFreeConceptAlgebra L AtProp) (cutFreeVal L AtProp)
  exact (embedStruct_prec_le_succ_iff S.lhs S.rhs).mp
    ((cutFreeConceptAlgebra_evalStruct_prec S.lhs).trans
      (hval.trans (cutFreeConceptAlgebra_evalStruct_succ S.rhs)))

/-- Algebraic soundness and completeness of $\mathrm{D.LE}$ with respect to complete
$\mathcal{L}$-algebras. -/
theorem Sequent.valid_iff_dleDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} : Sequent.Valid L S ↔ DLEDeriv L S :=
  ⟨fun h ↦ (Sequent.valid_iff_dleCutFreeDeriv.mp h).toDLEDeriv, DLEDeriv.valid⟩

/-- Cut elimination for the proper display calculus $\mathrm{D.LE}$: every sequent derivable in
$\mathrm{D.LE}$ has a cut-free derivation in $\underline{\mathrm{D.LE}}$. -/
theorem DLEDeriv.cut_elimination {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {S : Sequent L AtProp} : DLEDeriv L S ↔ DLECutFreeDeriv L S :=
  ⟨fun h ↦ Sequent.valid_iff_dleCutFreeDeriv.mp h.valid, DLECutFreeDeriv.toDLEDeriv⟩

/-! ### Gehrke filter-ideal polarity completion and completeness of $\mathbf{L}_{\mathrm{LE}}$ -/

/-- Deductive filter of $\mathcal{L}_{\mathrm{LE}}$-formulas with respect to
$\mathbf{L}_{\mathrm{LE}}$. -/
@[ext]
structure BasicLEFilter {F G : Type*} (L : LESignature F G) (AtProp : Type*) where
  /-- Underlying set of formulas in the filter. -/
  carrier : Set (Formula L AtProp)
  /-- Filters contain $\top$. -/
  top_mem : .top ∈ carrier
  /-- Filters are upward-closed under $\mathbf{L}_{\mathrm{LE}}$-derivability. -/
  upward : ∀ {φ ψ : Formula L AtProp}, φ ∈ carrier → BasicLEDeriv L φ ψ → ψ ∈ carrier
  /-- Filters are closed under binary meet $\wedge$. -/
  inf_mem : ∀ {φ ψ : Formula L AtProp}, φ ∈ carrier → ψ ∈ carrier → .inf φ ψ ∈ carrier

/-- Deductive ideal of $\mathcal{L}_{\mathrm{LE}}$-formulas with respect to
$\mathbf{L}_{\mathrm{LE}}$. -/
@[ext]
structure BasicLEIdeal {F G : Type*} (L : LESignature F G) (AtProp : Type*) where
  /-- Underlying set of formulas in the ideal. -/
  carrier : Set (Formula L AtProp)
  /-- Ideals contain $\bot$. -/
  bot_mem : .bot ∈ carrier
  /-- Ideals are downward-closed under $\mathbf{L}_{\mathrm{LE}}$-derivability. -/
  downward : ∀ {φ ψ : Formula L AtProp}, ψ ∈ carrier → BasicLEDeriv L φ ψ → φ ∈ carrier
  /-- Ideals are closed under binary join $\vee$. -/
  sup_mem : ∀ {φ ψ : Formula L AtProp}, φ ∈ carrier → ψ ∈ carrier → .sup φ ψ ∈ carrier

/-- Filter-ideal non-disjointness polarity relation for the canonical extension of
$\mathbf{L}_{\mathrm{LE}}$. -/
@[expose] def polarityRel {F G : Type*} (L : LESignature F G) (AtProp : Type*)
    (Flt : BasicLEFilter L AtProp) (Idl : BasicLEIdeal L AtProp) : Prop :=
  (Flt.carrier ∩ Idl.carrier).Nonempty
/-- Gehrke polarity concept lattice over deductive filters and ideals of
$\mathbf{L}_{\mathrm{LE}}$. -/
abbrev PolarityConcept {F G : Type*} (L : LESignature F G) (AtProp : Type*) :=
  Concept (BasicLEFilter L AtProp) (BasicLEIdeal L AtProp) (polarityRel L AtProp)

section PolarityCompletion
variable {F G AtProp : Type*} {L : LESignature F G}

/-- Principal filter $\uparrow \varphi = \{ \psi \mid \varphi \vdash \psi \}$ in
$\mathbf{L}_{\mathrm{LE}}$. -/
@[expose] def principalFilter (φ : Formula L AtProp) : BasicLEFilter L AtProp where
  carrier := { ψ | BasicLEDeriv L φ ψ }
  top_mem := .topR φ
  upward h₁ h₂ := .trans h₁ h₂
  inf_mem h₁ h₂ := .infR h₁ h₂

/-- Principal ideal $\downarrow \psi = \{ \varphi \mid \varphi \vdash \psi \}$ in
$\mathbf{L}_{\mathrm{LE}}$. -/
@[expose] def principalIdeal (ψ : Formula L AtProp) : BasicLEIdeal L AtProp where
  carrier := { φ | BasicLEDeriv L φ ψ }
  bot_mem := .botL ψ
  downward h₁ h₂ := .trans h₂ h₁
  sup_mem h₁ h₂ := .supL h₁ h₂

/-- Principal concept associated with a formula $\varphi$. -/
@[expose] def principalConcept (φ : Formula L AtProp) : PolarityConcept L AtProp where
  extent := { Flt | φ ∈ Flt.carrier }
  intent := { Idl | φ ∈ Idl.carrier }
  upperPolar_extent := by
    ext Idl; simp only [mem_upperPolar_iff, polarityRel, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hI Flt hF ↦ ⟨φ, hF, hI⟩⟩
    obtain ⟨χ, hχ₁, hχ₂⟩ := @h (principalFilter φ) (.refl φ); exact Idl.downward hχ₂ hχ₁
  lowerPolar_intent := by
    ext Flt; simp only [mem_lowerPolar_iff, polarityRel, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hF Idl hI ↦ ⟨φ, hF, hI⟩⟩
    obtain ⟨χ, hχ₁, hχ₂⟩ := @h (principalIdeal φ) (.refl φ); exact Flt.upward hχ₁ hχ₂

@[simp, grind =] theorem principalConcept_extent (φ : Formula L AtProp) :
    (principalConcept φ : PolarityConcept L AtProp).extent = { Flt | φ ∈ Flt.carrier } := rfl
@[simp, grind =] theorem principalConcept_intent (φ : Formula L AtProp) :
    (principalConcept φ : PolarityConcept L AtProp).intent = { Idl | φ ∈ Idl.carrier } := rfl
/-- Order-faithfulness of `principalConcept` with respect to `BasicLEDeriv`. -/
@[simp, grind =] theorem principalConcept_le_iff (φ ψ : Formula L AtProp) :
    (principalConcept φ : PolarityConcept L AtProp) ≤ principalConcept ψ ↔ BasicLEDeriv L φ ψ := by
  rw [← Concept.extent_subset_extent_iff]
  exact ⟨fun h ↦ @h (principalFilter φ) (.refl φ), fun h Flt hF ↦ Flt.upward hF h⟩

/-- Polarized point type: deductive filters for `pos`, deductive ideals for `dual`. -/
@[expose] def PolPoint (L : LESignature F G) (AtProp : Type*) : Polarity → Type _
  | .pos => BasicLEFilter L AtProp
  | .dual => BasicLEIdeal L AtProp
/-- Membership of a formula in a polarized point (`BasicLEFilter` or `BasicLEIdeal`). -/
@[expose] def memPolPoint : ∀ (e : Polarity), Formula L AtProp → PolPoint L AtProp e → Prop
  | .pos, φ, Flt => φ ∈ Flt.carrier
  | .dual, φ, Idl => φ ∈ Idl.carrier
/-- Polarized component of a `PolarityConcept`: `extent` for `pos` and `intent` for `dual`. -/
@[expose] def conceptPolSet : ∀ (e : Polarity), PolarityConcept L AtProp → Set (PolPoint L AtProp e)
  | .pos, c => c.extent
  | .dual, c => c.intent

private def principalPolPoint : ∀ (e : Polarity), Formula L AtProp → PolPoint L AtProp e
  | .pos, φ => principalFilter φ
  | .dual, φ => principalIdeal φ
private theorem memPolPoint_topPol (e : Polarity) (p : PolPoint L AtProp e) :
    memPolPoint e (Formula.topPol e) p := by
  cases e <;> [exact p.top_mem; exact p.bot_mem]
private theorem memPolPoint_infPol (e : Polarity) {φ ψ : Formula L AtProp} {p : PolPoint L AtProp e}
    (h₁ : memPolPoint e φ p) (h₂ : memPolPoint e ψ p) :
    memPolPoint e (Formula.infPol e φ ψ) p := by
  cases e <;> [exact p.inf_mem h₁ h₂; exact p.sup_mem h₁ h₂]
private theorem turnstilePol_infPol_left (e : Polarity) (φ ψ : Formula L AtProp) :
    turnstilePol (BasicLEDeriv L) e (Formula.infPol e φ ψ) φ := by
  cases e <;> [exact .infL1 φ ψ; exact .supR1 φ ψ]
private theorem turnstilePol_infPol_right (e : Polarity) (φ ψ : Formula L AtProp) :
    turnstilePol (BasicLEDeriv L) e (Formula.infPol e φ ψ) ψ := by
  cases e <;> [exact .infL2 φ ψ; exact .supR2 φ ψ]
private theorem mem_conceptPolSet_principal (e : Polarity) (φ : Formula L AtProp)
    (p : PolPoint L AtProp e) : p ∈ conceptPolSet e (principalConcept φ) ↔ memPolPoint e φ p := by
  cases e <;> rfl
private theorem memPolPoint_principal_iff (e : Polarity) (φ ψ : Formula L AtProp) :
    memPolPoint e ψ (principalPolPoint e φ) ↔ turnstilePol (BasicLEDeriv L) e φ ψ := by
  cases e <;> rfl

private def plugPol {n : ℕ} {β : Fin n → Polarity} (i : Fin n)
    (u : (k : Fin n) → PolPoint L AtProp (β k)) {e : Polarity} (he : β i = e)
    (x : PolPoint L AtProp e) (k : Fin n) : PolPoint L AtProp (β k) :=
  if hk : k = i then hk ▸ he.symm ▸ x else u k
private theorem memPolPoint_plugPol_self {n : ℕ} {β : Fin n → Polarity} (i : Fin n)
    (u : (k : Fin n) → PolPoint L AtProp (β k)) {e : Polarity} (he : β i = e)
    (x : PolPoint L AtProp e) (φ : Formula L AtProp) :
    memPolPoint (β i) φ (plugPol i u he x i) ↔ memPolPoint e φ x := by cases he; simp [plugPol]
private theorem plugPol_ne {n : ℕ} {β : Fin n → Polarity} (i k : Fin n)
    (u : (k : Fin n) → PolPoint L AtProp (β k)) {e : Polarity} (he : β i = e)
    (x : PolPoint L AtProp e) (hk : k ≠ i) : plugPol i u he x k = u k := by simp [plugPol, hk]

private theorem forall_plugPol_iff {n : ℕ} {β : Fin n → Polarity} (i : Fin n)
    {e : Polarity} (he : β i = e) (c : Fin n → PolarityConcept L AtProp)
    (M : PolarityConcept L AtProp) (Q : ((k : Fin n) → PolPoint L AtProp (β k)) → Prop) :
    (∀ u : (k : Fin n) → PolPoint L AtProp (β k),
      (∀ k, u k ∈ conceptPolSet (β k) (updateArg c i M k)) → Q u) ↔
      ∀ u : (k : Fin n) → PolPoint L AtProp (β k),
        (∀ k, k ≠ i → u k ∈ conceptPolSet (β k) (c k)) →
          ∀ x ∈ conceptPolSet e M, Q (plugPol i u he x) := by
  refine ⟨fun h u hu x hx ↦ h (plugPol i u he x) fun k ↦ ?_, fun h u hu ↦ ?_⟩
  · by_cases hk : k = i; · subst hk; cases he; simpa [plugPol] using hx
    · simpa [plugPol, hk] using hu k hk
  · let x : PolPoint L AtProp e := he ▸ u i
    have hx : x ∈ conceptPolSet e M := by
      have hi := hu i; simp only [updateArg_self] at hi; cases he; exact hi
    have heq : plugPol i u he x = u := by
      funext k; unfold plugPol; split_ifs with hk; · subst hk; cases he; rfl
      · rfl
    exact heq ▸ h u (fun k hk ↦ by simpa [hk] using hu k) x hx

private theorem sSup_extent_forall_iff {E : Set (BasicLEFilter L AtProp)}
    (hE : Order.IsExtent (polarityRel L AtProp) E) (S : Set (PolarityConcept L AtProp)) :
    (∀ Flt ∈ (sSup S).extent, Flt ∈ E) ↔ ∀ d ∈ S, ∀ Flt ∈ d.extent, Flt ∈ E := by
  let cE : PolarityConcept L AtProp := Concept.ofIsExtent (polarityRel L AtProp) E hE
  change (sSup S).extent ⊆ cE.extent ↔ ∀ d ∈ S, d.extent ⊆ cE.extent
  simp only [Concept.extent_subset_extent_iff, sSup_le_iff]
private theorem sInf_intent_forall_iff {T : Set (BasicLEIdeal L AtProp)}
    (hT : Order.IsIntent (polarityRel L AtProp) T) (S : Set (PolarityConcept L AtProp)) :
    (∀ Idl ∈ (sInf S).intent, Idl ∈ T) ↔ ∀ d ∈ S, ∀ Idl ∈ d.intent, Idl ∈ T := by
  let cT : PolarityConcept L AtProp := Concept.ofIsIntent (polarityRel L AtProp) T hT
  change (sInf S).intent ⊆ cT.intent ↔ ∀ d ∈ S, d.intent ⊆ cT.intent
  simp only [Concept.intent_subset_intent_iff, le_sInf_iff]

/-- Galois-stable relational lift of $f \in \mathcal{F}$ on ideals and polarized filter/ideal
tuples. -/
def relF (f : F) (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) : Prop :=
  ∃ φs : Fin (L.arityF f) → Formula L AtProp,
    (∀ k, memPolPoint (L.epsF f k) (φs k) (u k)) ∧ .opF f φs ∈ Idl.carrier
/-- Galois-stable relational lift of $g \in \mathcal{G}$ on filters and dual-polarized filter/ideal
tuples. -/
def relG (g : G) (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) : Prop :=
  ∃ φs : Fin (L.arityG g) → Formula L AtProp,
    (∀ k, memPolPoint (L.epsG g k).opp (φs k) (v k)) ∧ .opG g φs ∈ Flt.carrier

private theorem isIntent_relF (f : F)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) :
    Order.IsIntent (polarityRel L AtProp) { Idl | relF f Idl u } := by
  let Flt₀ : BasicLEFilter L AtProp :=
    { carrier := { ψ | ∃ φs : Fin (L.arityF f) → Formula L AtProp,
        (∀ k, memPolPoint (L.epsF f k) (φs k) (u k)) ∧ BasicLEDeriv L (.opF f φs) ψ }
      top_mem := ⟨fun k ↦ Formula.topPol (L.epsF f k),
        fun k ↦ memPolPoint_topPol _ (u k), .topR _⟩
      upward := fun ⟨φs, hφs, hder⟩ hle ↦ ⟨φs, hφs, .trans hder hle⟩
      inf_mem := fun ⟨φs₁, h₁, hd₁⟩ ⟨φs₂, h₂, hd₂⟩ ↦
        ⟨fun k ↦ Formula.infPol (L.epsF f k) (φs₁ k) (φs₂ k),
          fun k ↦ memPolPoint_infPol _ (h₁ k) (h₂ k),
          .infR (.trans (BasicLEDeriv.monoF_all f fun _ ↦ turnstilePol_infPol_left _ _ _) hd₁)
            (.trans (BasicLEDeriv.monoF_all f fun _ ↦ turnstilePol_infPol_right _ _ _) hd₂)⟩ }
  refine ⟨{Flt₀}, ?_⟩; ext Idl
  simp only [mem_upperPolar_singleton, polarityRel, Flt₀, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_ofPred_eq, relF]
  exact ⟨fun ⟨_, ⟨φs, hφs, hd⟩, hI⟩ ↦ ⟨φs, hφs, Idl.downward hI hd⟩,
    fun ⟨φs, hφs, hI⟩ ↦ ⟨.opF f φs, ⟨φs, hφs, .refl _⟩, hI⟩⟩

private theorem isExtent_relG (g : G)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) :
    Order.IsExtent (polarityRel L AtProp) { Flt | relG g Flt v } := by
  let Idl₀ : BasicLEIdeal L AtProp :=
    { carrier := { χ | ∃ φs : Fin (L.arityG g) → Formula L AtProp,
        (∀ k, memPolPoint (L.epsG g k).opp (φs k) (v k)) ∧ BasicLEDeriv L χ (.opG g φs) }
      bot_mem := ⟨fun k ↦ Formula.topPol (L.epsG g k).opp,
        fun k ↦ memPolPoint_topPol _ (v k), .botL _⟩
      downward := fun ⟨φs, hφs, hder⟩ hle ↦ ⟨φs, hφs, .trans hle hder⟩
      sup_mem := fun ⟨φs₁, h₁, hd₁⟩ ⟨φs₂, h₂, hd₂⟩ ↦
        ⟨fun k ↦ Formula.infPol (L.epsG g k).opp (φs₁ k) (φs₂ k),
          fun k ↦ memPolPoint_infPol _ (h₁ k) (h₂ k),
          .supL (.trans hd₁ (BasicLEDeriv.monoG_all g fun _ ↦ by
              rw [← turnstilePol_opp]; exact turnstilePol_infPol_left _ _ _))
            (.trans hd₂ (BasicLEDeriv.monoG_all g fun _ ↦ by
              rw [← turnstilePol_opp]; exact turnstilePol_infPol_right _ _ _))⟩ }
  refine ⟨{Idl₀}, ?_⟩; ext Flt
  simp only [mem_lowerPolar_singleton, polarityRel, Idl₀, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_ofPred_eq, relG]
  exact ⟨fun ⟨_, hF, φs, hφs, hd⟩ ↦ ⟨φs, hφs, Flt.upward hF hd⟩,
    fun ⟨φs, hφs, hF⟩ ↦ ⟨.opG g φs, hF, φs, hφs, .refl _⟩⟩

private def sliceCarrierF (f : F) (i : Fin (L.arityF f)) (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) : Set (Formula L AtProp) :=
  { χ | ∃ args : Fin (L.arityF f) → Formula L AtProp,
      (∀ k, k ≠ i → memPolPoint (L.epsF f k) (args k) (u k)) ∧
        .opF f (updateArg args i χ) ∈ Idl.carrier }
private def sliceCarrierG (g : G) (j : Fin (L.arityG g)) (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) : Set (Formula L AtProp) :=
  { χ | ∃ args : Fin (L.arityG g) → Formula L AtProp,
      (∀ k, k ≠ j → memPolPoint (L.epsG g k).opp (args k) (v k)) ∧
        .opG g (updateArg args j χ) ∈ Flt.carrier }

private theorem relF_plugPol_iff {f : F} (i : Fin (L.arityF f)) {e : Polarity}
    (he : L.epsF f i = e) (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) (x : PolPoint L AtProp e) :
    relF f Idl (plugPol i u he x) ↔ ∃ χ, memPolPoint e χ x ∧ χ ∈ sliceCarrierF f i Idl u := by
  refine ⟨fun ⟨φs, hφs, hI⟩ ↦ ⟨φs i, (memPolPoint_plugPol_self i u he x (φs i)).mp (hφs i), φs,
    fun k hk ↦ by simpa [plugPol_ne i k u he x hk] using hφs k, by simpa using hI⟩, ?_⟩
  rintro ⟨χ, hχ, args, hargs, hI⟩; refine ⟨updateArg args i χ, fun k ↦ ?_, hI⟩
  by_cases hk : k = i
  · subst hk; simp only [updateArg_self]; exact (memPolPoint_plugPol_self k u he x χ).mpr hχ
  · simpa [hk, plugPol_ne i k u he x hk] using hargs k hk

private theorem relG_plugPol_iff {g : G} (j : Fin (L.arityG g)) {e : Polarity}
    (he : (L.epsG g j).opp = e) (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) (x : PolPoint L AtProp e) :
    relG g Flt (plugPol j v he x) ↔ ∃ χ, memPolPoint e χ x ∧ χ ∈ sliceCarrierG g j Flt v := by
  refine ⟨fun ⟨φs, hφs, hF⟩ ↦ ⟨φs j, (memPolPoint_plugPol_self j v he x (φs j)).mp (hφs j), φs,
    fun k hk ↦ by simpa [plugPol_ne j k v he x hk] using hφs k, by simpa using hF⟩, ?_⟩
  rintro ⟨χ, hχ, args, hargs, hF⟩; refine ⟨updateArg args j χ, fun k ↦ ?_, hF⟩
  by_cases hk : k = j
  · subst hk; simp only [updateArg_self]; exact (memPolPoint_plugPol_self k v he x χ).mpr hχ
  · simpa [hk, plugPol_ne j k v he x hk] using hargs k hk

private theorem sliceCarrierF_botPol (f : F) (i : Fin (L.arityF f)) (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) :
    Formula.botPol (L.epsF f i) ∈ sliceCarrierF f i Idl u :=
  ⟨fun k ↦ Formula.topPol (L.epsF f k), fun k _ ↦ memPolPoint_topPol _ (u k),
    Idl.downward Idl.bot_mem (.opFBot f i fun k ↦ Formula.topPol (AtProp := AtProp) (L.epsF f k))⟩

private theorem sliceCarrierF_supPol (f : F) (i : Fin (L.arityF f)) (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) {ψ₁ ψ₂ : Formula L AtProp}
    (h₁ : ψ₁ ∈ sliceCarrierF f i Idl u) (h₂ : ψ₂ ∈ sliceCarrierF f i Idl u) :
    Formula.supPol (L.epsF f i) ψ₁ ψ₂ ∈ sliceCarrierF f i Idl u := by
  obtain ⟨args₁, hp₁, hI₁⟩ := h₁; obtain ⟨args₂, hp₂, hI₂⟩ := h₂
  let args₃ := fun k ↦ Formula.infPol (L.epsF f k) (args₁ k) (args₂ k)
  have hm (args₀ : Fin (L.arityF f) → Formula L AtProp) (ψ : Formula L AtProp)
      (hstep : ∀ k, turnstilePol (BasicLEDeriv L) (L.epsF f k) (args₃ k) (args₀ k)) :
      BasicLEDeriv L (.opF f (updateArg args₃ i ψ)) (.opF f (updateArg args₀ i ψ)) :=
    BasicLEDeriv.monoF_all f fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [updateArg_self]; cases L.epsF f k <;> exact .refl _
      · simpa [hk] using hstep k
  exact ⟨args₃, fun k hk ↦ memPolPoint_infPol _ (hp₁ k hk) (hp₂ k hk),
    Idl.downward (Idl.sup_mem
      (Idl.downward hI₁ (hm args₁ ψ₁ fun _ ↦ turnstilePol_infPol_left _ _ _))
      (Idl.downward hI₂ (hm args₂ ψ₂ fun _ ↦ turnstilePol_infPol_right _ _ _)))
      (.opFDistr f i args₃ ψ₁ ψ₂)⟩

private theorem sliceCarrierG_topPol (g : G) (j : Fin (L.arityG g)) (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) :
    Formula.topPol (L.epsG g j) ∈ sliceCarrierG g j Flt v :=
  ⟨fun k ↦ Formula.topPol (L.epsG g k).opp, fun k _ ↦ memPolPoint_topPol _ (v k), Flt.upward
    Flt.top_mem (.opGTop g j fun k ↦ Formula.topPol (AtProp := AtProp) (L.epsG g k).opp)⟩

private theorem sliceCarrierG_infPol (g : G) (j : Fin (L.arityG g)) (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) {ψ₁ ψ₂ : Formula L AtProp}
    (h₁ : ψ₁ ∈ sliceCarrierG g j Flt v) (h₂ : ψ₂ ∈ sliceCarrierG g j Flt v) :
    Formula.infPol (L.epsG g j) ψ₁ ψ₂ ∈ sliceCarrierG g j Flt v := by
  obtain ⟨args₁, hp₁, hF₁⟩ := h₁; obtain ⟨args₂, hp₂, hF₂⟩ := h₂
  let args₃ := fun k ↦ Formula.infPol (L.epsG g k).opp (args₁ k) (args₂ k)
  have hm (args₀ : Fin (L.arityG g) → Formula L AtProp) (ψ : Formula L AtProp)
      (hstep : ∀ k, turnstilePol (BasicLEDeriv L) (L.epsG g k).opp (args₃ k) (args₀ k)) :
      BasicLEDeriv L (.opG g (updateArg args₀ j ψ)) (.opG g (updateArg args₃ j ψ)) :=
    BasicLEDeriv.monoG_all g fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp only [updateArg_self]; cases L.epsG g k <;> exact .refl _
      · rw [← turnstilePol_opp]; simpa [hk] using hstep k
  exact ⟨args₃, fun k hk ↦ memPolPoint_infPol _ (hp₁ k hk) (hp₂ k hk),
    Flt.upward (Flt.inf_mem
      (Flt.upward hF₁ (hm args₁ ψ₁ fun _ ↦ turnstilePol_infPol_left _ _ _))
      (Flt.upward hF₂ (hm args₂ ψ₂ fun _ ↦ turnstilePol_infPol_right _ _ _)))
      (.opGDistr g j args₃ ψ₁ ψ₂)⟩

private theorem isExtent_relF_slice_pos (f : F) (i : Fin (L.arityF f)) (hi : L.epsF f i = .pos)
    (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) :
    Order.IsExtent (polarityRel L AtProp) { Flt | relF f Idl (plugPol i u hi Flt) } := by
  let Idl₀ : BasicLEIdeal L AtProp :=
    { carrier := sliceCarrierF f i Idl u
      bot_mem := by simpa [hi] using sliceCarrierF_botPol f i Idl u
      downward := fun ⟨args, hargs, hI⟩ hle ↦
        ⟨args, hargs, Idl.downward hI (.monoF f i args (by simpa [hi] using hle))⟩
      sup_mem := fun h₁ h₂ ↦ by simpa [hi] using sliceCarrierF_supPol f i Idl u h₁ h₂ }
  refine ⟨{Idl₀}, ?_⟩; ext Flt
  rw [mem_lowerPolar_singleton, Set.mem_ofPred_eq, relF_plugPol_iff i hi Idl u Flt]; rfl

private theorem isIntent_relF_slice_dual (f : F) (i : Fin (L.arityF f)) (hi : L.epsF f i = .dual)
    (Idl : BasicLEIdeal L AtProp)
    (u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k)) :
    Order.IsIntent (polarityRel L AtProp) { Idl' | relF f Idl (plugPol i u hi Idl') } := by
  let Flt₀ : BasicLEFilter L AtProp :=
    { carrier := sliceCarrierF f i Idl u
      top_mem := by simpa [hi] using sliceCarrierF_botPol f i Idl u
      upward := fun ⟨args, hargs, hI⟩ hle ↦
        ⟨args, hargs, Idl.downward hI (.monoF f i args (by simpa [hi] using hle))⟩
      inf_mem := fun h₁ h₂ ↦ by simpa [hi] using sliceCarrierF_supPol f i Idl u h₁ h₂ }
  refine ⟨{Flt₀}, ?_⟩; ext Idl'
  rw [mem_upperPolar_singleton, Set.mem_ofPred_eq, relF_plugPol_iff i hi Idl u Idl']
  exact ⟨fun ⟨χ, h₁, h₂⟩ ↦ ⟨χ, h₂, h₁⟩, fun ⟨χ, h₁, h₂⟩ ↦ ⟨χ, h₂, h₁⟩⟩

private theorem isIntent_relG_slice_pos (g : G) (j : Fin (L.arityG g)) (hj : L.epsG g j = .pos)
    (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) :
    Order.IsIntent (polarityRel L AtProp)
      { Idl | relG g Flt (plugPol (e := .dual) j v (by simp [hj]) Idl) } := by
  let Flt₀ : BasicLEFilter L AtProp :=
    { carrier := sliceCarrierG g j Flt v
      top_mem := by simpa [hj] using sliceCarrierG_topPol g j Flt v
      upward := fun ⟨args, hargs, hF⟩ hle ↦
        ⟨args, hargs, Flt.upward hF (.monoG g j args (by simpa [hj] using hle))⟩
      inf_mem := fun h₁ h₂ ↦ by simpa [hj] using sliceCarrierG_infPol g j Flt v h₁ h₂ }
  refine ⟨{Flt₀}, ?_⟩; ext Idl
  rw [mem_upperPolar_singleton, Set.mem_ofPred_eq,
    relG_plugPol_iff (e := .dual) j (by simp [hj]) Flt v Idl]
  exact ⟨fun ⟨χ, h₁, h₂⟩ ↦ ⟨χ, h₂, h₁⟩, fun ⟨χ, h₁, h₂⟩ ↦ ⟨χ, h₂, h₁⟩⟩

private theorem isExtent_relG_slice_dual (g : G) (j : Fin (L.arityG g)) (hj : L.epsG g j = .dual)
    (Flt : BasicLEFilter L AtProp)
    (v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp) :
    Order.IsExtent (polarityRel L AtProp)
      { Flt' | relG g Flt (plugPol (e := .pos) j v (by simp [hj]) Flt') } := by
  let Idl₀ : BasicLEIdeal L AtProp :=
    { carrier := sliceCarrierG g j Flt v
      bot_mem := by simpa [hj] using sliceCarrierG_topPol g j Flt v
      downward := fun ⟨args, hargs, hF⟩ hle ↦
        ⟨args, hargs, Flt.upward hF (.monoG g j args (by simpa [hj] using hle))⟩
      sup_mem := fun h₁ h₂ ↦ by simpa [hj] using sliceCarrierG_infPol g j Flt v h₁ h₂ }
  refine ⟨{Idl₀}, ?_⟩; ext Flt'
  rw [mem_lowerPolar_singleton, Set.mem_ofPred_eq,
    relG_plugPol_iff (e := .pos) j (by simp [hj]) Flt v Flt']; rfl

private theorem isIntent_forall₂ {ι : Sort*} {κ : ι → Prop} {P : ι → BasicLEIdeal L AtProp → Prop}
    (h : ∀ x, Order.IsIntent (polarityRel L AtProp) { Idl | P x Idl }) :
    Order.IsIntent (polarityRel L AtProp) { Idl | ∀ x, κ x → P x Idl } := by
  have heq : { Idl | ∀ x, κ x → P x Idl } = ⋂ (x) (_ : κ x), { Idl | P x Idl } := by ext; simp
  exact heq ▸ Order.IsIntent.iInter₂ _ fun x _ ↦ h x
private theorem isExtent_forall₂ {ι : Sort*} {κ : ι → Prop} {P : ι → BasicLEFilter L AtProp → Prop}
    (h : ∀ x, Order.IsExtent (polarityRel L AtProp) { Flt | P x Flt }) :
    Order.IsExtent (polarityRel L AtProp) { Flt | ∀ x, κ x → P x Flt } := by
  have heq : { Flt | ∀ x, κ x → P x Flt } = ⋂ (x) (_ : κ x), { Flt | P x Flt } := by ext; simp
  exact heq ▸ Order.IsExtent.iInter₂ _ fun x _ ↦ h x

/-- Canonical Gehrke polarity operation interpreting $f \in \mathcal{F}$ via
`Concept.ofIsIntent`. -/
def polarityOpF (f : F) (c : Fin (L.arityF f) → PolarityConcept L AtProp) :
    PolarityConcept L AtProp :=
  Concept.ofIsIntent (polarityRel L AtProp)
    { Idl | ∀ u : (k : Fin (L.arityF f)) → PolPoint L AtProp (L.epsF f k),
        (∀ k, u k ∈ conceptPolSet (L.epsF f k) (c k)) → relF f Idl u }
    (isIntent_forall₂ fun u ↦ isIntent_relF f u)

/-- Canonical Gehrke polarity operation interpreting $g \in \mathcal{G}$ via
`Concept.ofIsExtent`. -/
def polarityOpG (g : G) (c : Fin (L.arityG g) → PolarityConcept L AtProp) :
    PolarityConcept L AtProp :=
  Concept.ofIsExtent (polarityRel L AtProp)
    { Flt | ∀ v : (k : Fin (L.arityG g)) → PolPoint L AtProp (L.epsG g k).opp,
        (∀ k, v k ∈ conceptPolSet (L.epsG g k).opp (c k)) → relG g Flt v }
    (isExtent_forall₂ fun v ↦ isExtent_relG g v)

/-- Canonical Gehrke filter-ideal polarity complete $\mathcal{L}$-algebra for
$\mathbf{L}_{\mathrm{LE}}$. -/
@[expose] def polarityAlgebra (L : LESignature F G) (AtProp : Type*) :
    CompleteLEAlgebra L (PolarityConcept L AtProp) where
  opF := polarityOpF
  opG := polarityOpG
  opF_sSup_pos := by
    intro f i hi c S; apply Concept.ext'; ext Idl
    simp only [polarityOpF, Concept.intent_ofIsIntent, Concept.intent_iSup, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rw [forall_plugPol_iff i hi c (sSup S)]; simp_rw [forall_plugPol_iff i hi c]
    exact ⟨fun h d hd u hu ↦
      (sSup_extent_forall_iff (isExtent_relF_slice_pos f i hi Idl u) S).mp (h u hu) d hd,
      fun h u hu ↦ (sSup_extent_forall_iff (isExtent_relF_slice_pos f i hi Idl u) S).mpr
        fun d hd ↦ h d hd u hu⟩
  opF_sInf_dual := by
    intro f i hi c S; apply Concept.ext'; ext Idl
    simp only [polarityOpF, Concept.intent_ofIsIntent, Concept.intent_iSup, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rw [forall_plugPol_iff i hi c (sInf S)]; simp_rw [forall_plugPol_iff i hi c]
    exact ⟨fun h d hd u hu ↦
      (sInf_intent_forall_iff (isIntent_relF_slice_dual f i hi Idl u) S).mp (h u hu) d hd,
      fun h u hu ↦ (sInf_intent_forall_iff (isIntent_relF_slice_dual f i hi Idl u) S).mpr
        fun d hd ↦ h d hd u hu⟩
  opG_sInf_pos := by
    intro g j hj c S; have hjo : (fun k ↦ (L.epsG g k).opp) j = .dual := by simp [hj]
    apply Concept.ext; ext Flt
    simp only [polarityOpG, Concept.extent_ofIsExtent, Concept.extent_iInf, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rw [forall_plugPol_iff (β := fun k ↦ (L.epsG g k).opp) j hjo c (sInf S)]
    simp_rw [forall_plugPol_iff (β := fun k ↦ (L.epsG g k).opp) j hjo c]
    exact ⟨fun h d hd v hv ↦
      (sInf_intent_forall_iff (isIntent_relG_slice_pos g j hj Flt v) S).mp (h v hv) d hd,
      fun h v hv ↦ (sInf_intent_forall_iff (isIntent_relG_slice_pos g j hj Flt v) S).mpr
        fun d hd ↦ h d hd v hv⟩
  opG_sSup_dual := by
    intro g j hj c S; have hjo : (fun k ↦ (L.epsG g k).opp) j = .pos := by simp [hj]
    apply Concept.ext; ext Flt
    simp only [polarityOpG, Concept.extent_ofIsExtent, Concept.extent_iInf, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rw [forall_plugPol_iff (β := fun k ↦ (L.epsG g k).opp) j hjo c (sSup S)]
    simp_rw [forall_plugPol_iff (β := fun k ↦ (L.epsG g k).opp) j hjo c]
    exact ⟨fun h d hd v hv ↦
      (sSup_extent_forall_iff (isExtent_relG_slice_dual g j hj Flt v) S).mp (h v hv) d hd,
      fun h v hv ↦ (sSup_extent_forall_iff (isExtent_relG_slice_dual g j hj Flt v) S).mpr
        fun d hd ↦ h d hd v hv⟩

@[simp, grind =] theorem polarityAlgebra_opF (f : F)
    (c : Fin (L.arityF f) → PolarityConcept L AtProp) :
    (polarityAlgebra L AtProp).opF f c = polarityOpF f c := rfl
@[simp, grind =] theorem polarityAlgebra_opG (g : G)
    (c : Fin (L.arityG g) → PolarityConcept L AtProp) :
    (polarityAlgebra L AtProp).opG g c = polarityOpG g c := rfl

/-- Canonical atomic valuation in `polarityAlgebra`, mapping `p` to `principalConcept (.var p)`. -/
@[expose] def polarityVal (L : LESignature F G) (AtProp : Type*) (p : AtProp) :
    PolarityConcept L AtProp :=
  principalConcept (.var p)

@[simp, grind =] theorem polarityVal_apply (p : AtProp) :
    polarityVal L AtProp p = principalConcept (.var p) := rfl

/-- Truth lemma for the Gehrke polarity completion: every $\mathcal{L}_{\mathrm{LE}}$-formula
evaluates in `polarityAlgebra` under `polarityVal` to its exact `principalConcept`. -/
@[simp, grind =] theorem polarityAlgebra_evalFormula (φ : Formula L AtProp) :
    (polarityAlgebra L AtProp).evalFormula (polarityVal L AtProp) φ = principalConcept φ := by
  induction φ with
  | var _ => simp
  | bot => apply Concept.ext'; ext Idl; simp [Idl.bot_mem]
  | top => apply Concept.ext; ext Flt; simp [Flt.top_mem]
  | inf ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CompleteLEAlgebra.evalFormula_inf, ih₁, ih₂]; apply Concept.ext; ext Flt
    simp only [Concept.extent_inf, Set.mem_inter_iff, principalConcept_extent, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Flt.inf_mem h₁ h₂,
      fun h ↦ ⟨Flt.upward h (.infL1 ψ₁ ψ₂), Flt.upward h (.infL2 ψ₁ ψ₂)⟩⟩
  | sup ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [CompleteLEAlgebra.evalFormula_sup, ih₁, ih₂]; apply Concept.ext'; ext Idl
    simp only [Concept.intent_sup, Set.mem_inter_iff, principalConcept_intent, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ Idl.sup_mem h₁ h₂,
      fun h ↦ ⟨Idl.downward h (.supR1 ψ₁ ψ₂), Idl.downward h (.supR2 ψ₁ ψ₂)⟩⟩
  | opF f φs ih =>
    simp only [CompleteLEAlgebra.evalFormula_opF, polarityAlgebra_opF, ih]
    apply Concept.ext'; ext Idl
    simp only [polarityOpF, Concept.intent_ofIsIntent, Set.mem_ofPred_eq, principalConcept_intent]
    simp_rw [mem_conceptPolSet_principal]
    refine ⟨fun h ↦ ?_, fun hI u hu ↦ ⟨φs, hu, hI⟩⟩
    obtain ⟨ψs, hψs, hI⟩ := h (fun k ↦ principalPolPoint (L.epsF f k) (φs k)) fun k ↦ by
      rw [memPolPoint_principal_iff]; cases L.epsF f k <;> exact .refl _
    exact Idl.downward hI (BasicLEDeriv.monoF_all f fun k ↦
      (memPolPoint_principal_iff (L.epsF f k) (φs k) (ψs k)).mp (hψs k))
  | opG g φs ih =>
    simp only [CompleteLEAlgebra.evalFormula_opG, polarityAlgebra_opG, ih]
    apply Concept.ext; ext Flt
    simp only [polarityOpG, Concept.extent_ofIsExtent, Set.mem_ofPred_eq, principalConcept_extent]
    simp_rw [mem_conceptPolSet_principal]
    refine ⟨fun h ↦ ?_, fun hF v hv ↦ ⟨φs, hv, hF⟩⟩
    obtain ⟨ψs, hψs, hF⟩ := h (fun k ↦ principalPolPoint (L.epsG g k).opp (φs k)) fun k ↦ by
      rw [memPolPoint_principal_iff]; cases (L.epsG g k).opp <;> exact .refl _
    refine Flt.upward hF (BasicLEDeriv.monoG_all g fun k ↦ ?_)
    rw [← turnstilePol_opp]
    exact (memPolPoint_principal_iff (L.epsG g k).opp (φs k) (ψs k)).mp (hψs k)

end PolarityCompletion

/-- Soundness and completeness of the basic normal logic $\mathbf{L}_{\mathrm{LE}}$ with respect to
complete $\mathcal{L}$-algebras. -/
theorem BasicLEDeriv.iff_valid {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {φ ψ : Formula L AtProp} :
    BasicLEDeriv L φ ψ ↔ Sequent.Valid L ⟨.fml .prec φ, .fml .succ ψ⟩ := by
  refine ⟨BasicLEDeriv.valid, fun h ↦ ?_⟩
  have hval := h (PolarityConcept L AtProp) (polarityAlgebra L AtProp) (polarityVal L AtProp)
  simpa using hval

/-- Conservativity and equivalence of the proper display calculus $\mathrm{D.LE}$ over the basic
normal logic $\mathbf{L}_{\mathrm{LE}}$ on formula sequents. -/
theorem BasicLEDeriv.iff_dleDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {φ ψ : Formula L AtProp} :
    BasicLEDeriv L φ ψ ↔ DLEDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ :=
  BasicLEDeriv.iff_valid.trans Sequent.valid_iff_dleDeriv

/-- Conservativity and equivalence of cut-free $\underline{\mathrm{D.LE}}$ over the basic normal
logic $\mathbf{L}_{\mathrm{LE}}$ on formula sequents. -/
theorem BasicLEDeriv.iff_dleCutFreeDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {φ ψ : Formula L AtProp} :
    BasicLEDeriv L φ ψ ↔ DLECutFreeDeriv L ⟨.fml .prec φ, .fml .succ ψ⟩ :=
  BasicLEDeriv.iff_valid.trans Sequent.valid_iff_dleCutFreeDeriv

/-- Conservativity of the basic fully residuated logic $\mathbf{L}_{\mathrm{LE}}^*$ over the basic
normal logic $\mathbf{L}_{\mathrm{LE}}$. -/
theorem BasicLEDeriv.iff_residuatedLEDeriv {F : Type u} {G : Type v} {AtProp : Type w}
    {L : LESignature F G} {φ ψ : Formula L AtProp} :
    BasicLEDeriv L φ ψ ↔ ResiduatedLEDeriv L φ.toExpanded ψ.toExpanded := by
  refine ⟨BasicLEDeriv.toResiduated, fun h ↦ ?_⟩
  have hval := h.validIn (polarityAlgebra L AtProp) (polarityVal L AtProp)
  simpa using hval

end Papers.arxiv_2605_24717
