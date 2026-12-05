module

public import Papers.arxiv_2608_07319.KnotShadow

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Selected Undercrossings, Marked Occurrence Words, and Cyclic Arcs

This module formalizes selected undercrossing sets $\mathrm{Sel}(\alpha)$, marked
$\mathrm{O}/\mathrm{U}$-occurrence words $W_\alpha$, alternating states, cyclic intervals on
$\mathrm{Fin}\, m$, cyclic arcs of $\mathrm{Sel}(\alpha)$, and cyclic consecutiveness from
Subsection 2.2 and Subsection 3.1 of Bo Chen, Jinbo Geng, and Zerui Wu,
*Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`).

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.underOcc`,
  `Papers.arxiv_2608_07319.KnotShadow.overOcc`,
  `Papers.arxiv_2608_07319.KnotShadow.selectedSet`: state-dependent undercrossing and
  overcrossing positions $u_i, o_i$ and $\mathrm{Sel}(\alpha)$.
* `Papers.arxiv_2608_07319.CrossingMark`,
  `Papers.arxiv_2608_07319.KnotShadow.markedWord`,
  `Papers.arxiv_2608_07319.KnotShadow.IsAlternatingState`,
  `Papers.arxiv_2608_07319.KnotShadow.evenUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.oddUnderAltState`,
  `Papers.arxiv_2608_07319.KnotShadow.card_alternatingStates`: marked occurrence word $W_\alpha$,
  alternating states, and the exact count of $2$ alternating states for $0 < s$.
* `Papers.arxiv_2608_07319.openCyclicInterval`,
  `Papers.arxiv_2608_07319.cyclicForwardDist`,
  `Papers.arxiv_2608_07319.IsCyclicArc`,
  `Papers.arxiv_2608_07319.card_cyclicArcs_eq_card`,
  `Papers.arxiv_2608_07319.AreCyclicallyConsecutive`: cyclic intervals, cyclic arcs cutting
  $S^1$ into $|\mathrm{Sel}(\alpha)| = s$ arcs, and cyclic consecutiveness.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 238–276 and 459–463):
  * Selected occurrences and $\mathrm{Sel}(\alpha)$ (lines 238–259, 459–460):
    `KnotShadow.underOcc`, `KnotShadow.overOcc`, `KnotShadow.selectedSet`.
  * `\label{def:marked-word}` (lines 260–270): `CrossingMark`, `KnotShadow.markedWord`,
    `KnotShadow.IsAlternatingState`, `KnotShadow.evenUnderAltState`,
    `KnotShadow.oddUnderAltState`, `KnotShadow.card_alternatingStates`.
  * `\label{def:arc}` and cyclic consecutiveness (lines 272–276, 461–463):
    `openCyclicInterval`, `cyclicForwardDist`, `IsCyclicArc`, `card_cyclicArcs_eq_card`,
    `AreCyclicallyConsecutive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Over/under occurrence mark in the marked occurrence word $W_\alpha$: `U` for a selected
undercrossing occurrence in $\mathrm{Sel}(\alpha)$, and `O` for an overcrossing occurrence. -/
inductive CrossingMark where
  /-- Undercrossing mark $\mathrm{U}$. -/
  | U
  /-- Overcrossing mark $\mathrm{O}$. -/
  | O
  deriving DecidableEq, Repr

/-- Finite-type instance on `CrossingMark`. -/
instance instFintypeCrossingMark : Fintype CrossingMark where
  elems := {.U, .O}
  complete := fun | .U | .O => by simp

namespace KnotShadow
section MarkedWordAndAlternating
variable {s : ℕ} (G : KnotShadow s)

/-- The undercrossing occurrence position $u_i \in \mathrm{Fin}(2s)$ selected by state $\alpha$. -/
noncomputable def underOcc (α : Fin s → ZMod 2) (i : Fin s) : Fin (2 * s) :=
  if α i = 0 then G.firstOcc i else G.secondOcc i
theorem underOcc_def (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc α i = if α i = 0 then G.firstOcc i else G.secondOcc i := by rfl

/-- The overcrossing occurrence position $o_i \in \mathrm{Fin}(2s)$ in state $\alpha$. -/
noncomputable def overOcc (α : Fin s → ZMod 2) (i : Fin s) : Fin (2 * s) :=
  if α i = 0 then G.secondOcc i else G.firstOcc i
theorem overOcc_def (α : Fin s → ZMod 2) (i : Fin s) :
    G.overOcc α i = if α i = 0 then G.secondOcc i else G.firstOcc i := by rfl

@[simp, grind =] theorem word_underOcc (α : Fin s → ZMod 2) (i : Fin s) :
    G.word (G.underOcc α i) = i := by rw [underOcc_def]; split_ifs <;> simp
@[simp, grind =] theorem word_overOcc (α : Fin s → ZMod 2) (i : Fin s) :
    G.word (G.overOcc α i) = i := by rw [overOcc_def]; split_ifs <;> simp
@[simp, grind =] theorem partner_underOcc (α : Fin s → ZMod 2) (i : Fin s) :
    G.partner.val (G.underOcc α i) = G.overOcc α i := by
  rw [underOcc_def, overOcc_def]; split_ifs <;> simp
@[simp, grind =] theorem partner_overOcc (α : Fin s → ZMod 2) (i : Fin s) :
    G.partner.val (G.overOcc α i) = G.underOcc α i := by
  rw [underOcc_def, overOcc_def]; split_ifs <;> simp

@[simp, grind =] theorem diagram_over_underOcc (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).over (G.underOcc α i) = false := by
  rw [underOcc_def]; rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]
@[simp, grind =] theorem diagram_over_overOcc (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).over (G.overOcc α i) = true := by
  rw [overOcc_def]; rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

@[simp] theorem underOcc_ne_overOcc_all (α : Fin s → ZMod 2) (i j : Fin s) :
    G.underOcc α i ≠ G.overOcc α j := by
  intro h; have ho := congrArg (G.diagram α).over h; simp at ho
theorem underOcc_ne_overOcc (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc α i ≠ G.overOcc α i := G.underOcc_ne_overOcc_all α i i

/-- `G.underOcc α` is injective on crossings. -/
theorem underOcc_injective (α : Fin s → ZMod 2) : Function.Injective (G.underOcc α) :=
  fun _ _ h ↦ by simpa using congrArg G.word h
@[simp] theorem underOcc_inj (α : Fin s → ZMod 2) {i j : Fin s} :
    G.underOcc α i = G.underOcc α j ↔ i = j := (G.underOcc_injective α).eq_iff

/-- `G.overOcc α` is injective on crossings. -/
theorem overOcc_injective (α : Fin s → ZMod 2) : Function.Injective (G.overOcc α) :=
  fun _ _ h ↦ by simpa using congrArg G.word h
@[simp] theorem overOcc_inj (α : Fin s → ZMod 2) {i j : Fin s} :
    G.overOcc α i = G.overOcc α j ↔ i = j := (G.overOcc_injective α).eq_iff

/-- `G.underOcc α i` coincides with `(G.diagram α).underVisit i`. -/
theorem underOcc_eq_underVisit_diagram (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc α i = (G.diagram α).underVisit i :=
  BasedOrientedGaussCode.eq_underVisit_iff.mpr
    ⟨by rw [diagram_visit, word_underOcc], G.diagram_over_underOcc α i⟩

/-- `G.overOcc α i` coincides with `(G.diagram α).overVisit i`. -/
theorem overOcc_eq_overVisit_diagram (α : Fin s → ZMod 2) (i : Fin s) :
    G.overOcc α i = (G.diagram α).overVisit i :=
  BasedOrientedGaussCode.eq_overVisit_iff.mpr
    ⟨by rw [diagram_visit, word_overOcc], G.diagram_over_overOcc α i⟩

@[simp, grind =] theorem diagram_underVisit (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).underVisit i = G.underOcc α i := (G.underOcc_eq_underVisit_diagram α i).symm
@[simp, grind =] theorem diagram_overVisit (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).overVisit i = G.overOcc α i := (G.overOcc_eq_overVisit_diagram α i).symm

@[simp, grind =] theorem underOcc_add_single_self (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc (α + Pi.single i 1) i = G.overOcc α i := by
  rw [underOcc_def, overOcc_def, Pi.add_apply, Pi.single_eq_same]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, zmod2_one_add_one]
@[simp, grind =] theorem overOcc_add_single_self (α : Fin s → ZMod 2) (i : Fin s) :
    G.overOcc (α + Pi.single i 1) i = G.underOcc α i := by
  rw [underOcc_def, overOcc_def, Pi.add_apply, Pi.single_eq_same]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, zmod2_one_add_one]
@[simp] theorem underOcc_add_single_of_ne (α : Fin s → ZMod 2) {c i : Fin s} (h : i ≠ c) :
    G.underOcc (α + Pi.single c 1) i = G.underOcc α i := by
  rw [underOcc_def, underOcc_def, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
@[simp] theorem overOcc_add_single_of_ne (α : Fin s → ZMod 2) {c i : Fin s} (h : i ≠ c) :
    G.overOcc (α + Pi.single c 1) i = G.overOcc α i := by
  rw [overOcc_def, overOcc_def, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
@[simp, grind =] theorem underOcc_add_allOnesState (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc (α + allOnesState s) i = G.overOcc α i := by
  rw [underOcc_def, overOcc_def, Pi.add_apply, allOnesState_apply]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, zmod2_one_add_one]
@[simp, grind =] theorem overOcc_add_allOnesState (α : Fin s → ZMod 2) (i : Fin s) :
    G.overOcc (α + allOnesState s) i = G.underOcc α i := by
  rw [underOcc_def, overOcc_def, Pi.add_apply, allOnesState_apply]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h, zmod2_one_add_one]

/-- Position `r` carries crossing label `i` iff `r = G.underOcc α i` or `r = G.overOcc α i`. -/
theorem word_eq_iff_eq_underOcc_or_overOcc (α : Fin s → ZMod 2) (r : Fin (2 * s)) (i : Fin s) :
    G.word r = i ↔ r = G.underOcc α i ∨ r = G.overOcc α i := by
  rw [word_eq_iff_eq_firstOcc_or_secondOcc, underOcc_def, overOcc_def]; split_ifs <;> tauto

/-- Selected set $\mathrm{Sel}(\alpha) \subseteq \mathrm{Fin}(2s)$ of undercrossing positions. -/
noncomputable def selectedSet (α : Fin s → ZMod 2) : Finset (Fin (2 * s)) :=
  Finset.univ.image (G.underOcc α)
theorem selectedSet_def (α : Fin s → ZMod 2) :
    G.selectedSet α = Finset.univ.image (G.underOcc α) := by rfl

/-- Position `r` belongs to `G.selectedSet α` iff `r = G.underOcc α (G.word r)`. -/
@[grind =] theorem mem_selectedSet_iff (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    r ∈ G.selectedSet α ↔ r = G.underOcc α (G.word r) := by
  rw [selectedSet_def, Finset.mem_image]
  refine ⟨fun ⟨i, _, hi⟩ ↦ by rw [← hi, word_underOcc],
    fun h ↦ ⟨G.word r, Finset.mem_univ _, h.symm⟩⟩

/-- Position `r` belongs to `G.selectedSet α` iff `(G.diagram α).over r = false`. -/
theorem mem_selectedSet_iff_over_eq_false (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    r ∈ G.selectedSet α ↔ (G.diagram α).over r = false := by
  rw [mem_selectedSet_iff, underOcc_eq_underVisit_diagram, BasedOrientedGaussCode.eq_underVisit_iff,
    diagram_visit]; simp

@[simp] theorem underOcc_mem_selectedSet (α : Fin s → ZMod 2) (i : Fin s) :
    G.underOcc α i ∈ G.selectedSet α := Finset.mem_image_of_mem _ (Finset.mem_univ i)
@[simp] theorem overOcc_notMem_selectedSet (α : Fin s → ZMod 2) (i : Fin s) :
    G.overOcc α i ∉ G.selectedSet α := by
  rw [mem_selectedSet_iff_over_eq_false, diagram_over_overOcc]; decide
@[simp, grind =] theorem partner_mem_selectedSet_iff (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    G.partner.val r ∈ G.selectedSet α ↔ r ∉ G.selectedSet α := by
  rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_iff_over_eq_false, ← G.diagram_partner α,
    (G.diagram α).over_partner]; cases (G.diagram α).over r <;> simp

@[simp, grind =] theorem card_selectedSet (α : Fin s → ZMod 2) : (G.selectedSet α).card = s := by
  rw [selectedSet_def, Finset.card_image_of_injective Finset.univ (G.underOcc_injective α),
    Finset.card_fin]
@[simp, grind =] theorem card_compl_selectedSet (α : Fin s → ZMod 2) :
    (G.selectedSet α)ᶜ.card = s := by
  have h := Finset.card_add_card_compl (G.selectedSet α)
  rw [card_selectedSet, Fintype.card_fin] at h; omega

@[simp, grind =] theorem selectedSet_add_allOnesState (α : Fin s → ZMod 2) :
    G.selectedSet (α + allOnesState s) = (G.selectedSet α)ᶜ := by
  ext r; rw [Finset.mem_compl, mem_selectedSet_iff_over_eq_false, mem_selectedSet_iff_over_eq_false,
    diagram_add_allOnesState, BasedOrientedGaussCode.over_switchAll]
  cases (G.diagram α).over r <;> simp

/-- `G.selectedSet` is injective on binary states. -/
theorem selectedSet_injective : Function.Injective G.selectedSet := by
  intro α β h; apply G.diagram_injective
  refine BasedOrientedGaussCode.ext (by simp) (funext fun r ↦ ?_) (funext fun i ↦ ?_)
  · have hmem : r ∈ G.selectedSet α ↔ r ∈ G.selectedSet β := by rw [h]
    rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_iff_over_eq_false] at hmem
    cases hα : (G.diagram α).over r <;> cases hβ : (G.diagram β).over r <;> simp_all
  · have hmem : G.firstOcc i ∈ G.selectedSet α ↔ G.firstOcc i ∈ G.selectedSet β := by rw [h]
    rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_iff_over_eq_false,
      diagram_over_firstOcc, diagram_over_firstOcc] at hmem
    rw [diagram_sign, diagram_sign]
    rcases zmod2_eq_zero_or_one (α i) with hα | hα <;>
      rcases zmod2_eq_zero_or_one (β i) with hβ | hβ <;> simp_all

@[simp] theorem selectedSet_inj {α β : Fin s → ZMod 2} :
    G.selectedSet α = G.selectedSet β ↔ α = β := G.selectedSet_injective.eq_iff

/-- `G.word` is injective on `G.selectedSet α`. -/
theorem word_injOn_selectedSet (α : Fin s → ZMod 2) : Set.InjOn G.word (G.selectedSet α) := by
  intro u hu v hv hw; rw [Finset.mem_coe, mem_selectedSet_iff] at hu hv; rw [hu, hv, hw]

/-- Marked occurrence word $W_\alpha : \mathrm{Fin}(2s) \to \mathrm{CrossingMark} \times
\mathrm{Fin}\, s$. -/
noncomputable def markedWord (α : Fin s → ZMod 2) (r : Fin (2 * s)) : CrossingMark × Fin s :=
  (if r ∈ G.selectedSet α then .U else .O, G.word r)
theorem markedWord_def (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    G.markedWord α r = (if r ∈ G.selectedSet α then .U else .O, G.word r) := by rfl
@[simp, grind =] theorem markedWord_fst (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    (G.markedWord α r).1 = if r ∈ G.selectedSet α then .U else .O := by rfl
@[simp, grind =] theorem markedWord_snd (α : Fin s → ZMod 2) (r : Fin (2 * s)) :
    (G.markedWord α r).2 = G.word r := by rfl
@[simp, grind =] theorem markedWord_eq_U_iff (α : Fin s → ZMod 2) (r : Fin (2 * s)) (i : Fin s) :
    G.markedWord α r = (.U, i) ↔ r ∈ G.selectedSet α ∧ G.word r = i := by
  rw [markedWord_def, Prod.mk.injEq]; by_cases h : r ∈ G.selectedSet α <;> simp [h]
@[simp, grind =] theorem markedWord_eq_O_iff (α : Fin s → ZMod 2) (r : Fin (2 * s)) (i : Fin s) :
    G.markedWord α r = (.O, i) ↔ r ∉ G.selectedSet α ∧ G.word r = i := by
  rw [markedWord_def, Prod.mk.injEq]; by_cases h : r ∈ G.selectedSet α <;> simp [h]

/-- A state $\alpha$ on $G$ is **alternating** when cyclically adjacent marks in $W_\alpha$ differ.
-/
def IsAlternatingState (α : Fin s → ZMod 2) : Prop :=
  ∀ r : Fin (2 * s), (G.markedWord α (finRotate (2 * s) r)).1 ≠ (G.markedWord α r).1
theorem isAlternatingState_def (α : Fin s → ZMod 2) : G.IsAlternatingState α =
      ∀ r : Fin (2 * s), (G.markedWord α (finRotate (2 * s) r)).1 ≠ (G.markedWord α r).1 := by rfl

/-- Characterization of `G.IsAlternatingState α` via cyclic alternation of `G.selectedSet α`. -/
theorem isAlternatingState_iff_selectedSet (α : Fin s → ZMod 2) : G.IsAlternatingState α ↔
      ∀ r : Fin (2 * s), (finRotate (2 * s) r ∈ G.selectedSet α ↔ r ∉ G.selectedSet α) := by
  rw [isAlternatingState_def]; refine forall_congr' fun r ↦ ?_
  rw [markedWord_fst, markedWord_fst]
  by_cases h1 : finRotate (2 * s) r ∈ G.selectedSet α <;>
    by_cases h2 : r ∈ G.selectedSet α <;> simp_all

/-- A state `α` is alternating on `G` iff `G.diagram α` is an alternating Gauss code. -/
theorem isAlternatingState_iff_diagram (α : Fin s → ZMod 2) :
    G.IsAlternatingState α ↔ (G.diagram α).IsAlternating := by
  rw [isAlternatingState_iff_selectedSet, BasedOrientedGaussCode.isAlternating_def]
  refine forall_congr' fun r ↦ ?_
  rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_iff_over_eq_false]
  cases (G.diagram α).over (finRotate (2 * s) r) <;> cases (G.diagram α).over r <;> simp

/-- Computable decidability of `G.IsAlternatingState`. -/
instance instDecidablePredIsAlternatingState : DecidablePred G.IsAlternatingState :=
  fun α ↦ decidable_of_iff (G.diagram α).IsAlternating (G.isAlternatingState_iff_diagram α).symm

@[simp, grind =] theorem isAlternatingState_add_allOnesState_iff (α : Fin s → ZMod 2) :
    G.IsAlternatingState (α + allOnesState s) ↔ G.IsAlternatingState α := by
  rw [isAlternatingState_iff_diagram, isAlternatingState_iff_diagram, diagram_add_allOnesState,
    BasedOrientedGaussCode.isAlternating_switchAll_iff]

/-- Alternating state on `G` selecting all even-indexed occurrence positions as undercrossings. -/
noncomputable def evenUnderAltState : Fin s → ZMod 2 :=
  fun i ↦ if Even (G.firstOcc i).val then 0 else 1
theorem evenUnderAltState_def :
    G.evenUnderAltState = fun i ↦ if Even (G.firstOcc i).val then 0 else 1 := by rfl

/-- Alternating state on `G` selecting all odd-indexed occurrence positions as undercrossings. -/
noncomputable def oddUnderAltState : Fin s → ZMod 2 := G.evenUnderAltState + allOnesState s
theorem oddUnderAltState_def : G.oddUnderAltState = G.evenUnderAltState + allOnesState s := by rfl

@[simp, grind =] theorem mem_selectedSet_evenUnderAltState (r : Fin (2 * s)) :
    r ∈ G.selectedSet G.evenUnderAltState ↔ Even r.val := by
  rw [mem_selectedSet_iff]; set i := G.word r
  have hpar : Even (G.secondOcc i).val ↔ ¬ Even (G.firstOcc i).val := by
    have hodd := Nat.odd_iff.mp (G.odd_firstOcc_add_secondOcc i)
    rw [Nat.even_iff, Nat.even_iff]; omega
  rcases (G.word_eq_iff_eq_firstOcc_or_secondOcc r i).mp rfl with hr | hr
  · rw [hr, underOcc_def, evenUnderAltState_def]
    by_cases he : Even (G.firstOcc i).val <;> simp [he, G.firstOcc_ne_secondOcc i]
  · rw [hr, underOcc_def, evenUnderAltState_def, hpar]
    by_cases he : Even (G.firstOcc i).val <;> simp [he, (G.firstOcc_ne_secondOcc i).symm]

@[simp, grind =] theorem mem_selectedSet_oddUnderAltState (r : Fin (2 * s)) :
    r ∈ G.selectedSet G.oddUnderAltState ↔ Odd r.val := by
  rw [oddUnderAltState_def, selectedSet_add_allOnesState, Finset.mem_compl,
    mem_selectedSet_evenUnderAltState, Nat.not_even_iff_odd]

@[simp] theorem isAlternatingState_evenUnderAltState :
    G.IsAlternatingState G.evenUnderAltState := by
  rw [isAlternatingState_iff_selectedSet]; intro r
  rw [mem_selectedSet_evenUnderAltState, mem_selectedSet_evenUnderAltState]
  by_cases hwrap : r.val + 1 = 2 * s
  · have hrot : (finRotate (2 * s) r).val = 0 := by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap]
    have hnot : ¬ Even r.val := by rw [Nat.even_iff]; omega
    rw [hrot]; simp [hnot]
  · have hr := r.isLt; rw [Fin.coe_finRotate_of_add_one_lt (by omega), Nat.even_add_one]

@[simp] theorem isAlternatingState_oddUnderAltState : G.IsAlternatingState G.oddUnderAltState := by
  rw [oddUnderAltState_def, isAlternatingState_add_allOnesState_iff]
  exact G.isAlternatingState_evenUnderAltState

/-- Whenever `0 < s`, `G.evenUnderAltState` and `G.oddUnderAltState` are distinct states. -/
theorem evenUnderAltState_ne_oddUnderAltState (hs : 0 < s) :
    G.evenUnderAltState ≠ G.oddUnderAltState := by
  intro h; have h0 := congrFun h ⟨0, hs⟩
  rw [oddUnderAltState_def, Pi.add_apply, allOnesState_apply] at h0
  rcases zmod2_eq_zero_or_one (G.evenUnderAltState ⟨0, hs⟩) with hx | hx <;> rw [hx] at h0 <;>
    exact absurd h0 (by decide)

/-- On any shadow with `0 < s` crossings, the alternating states are precisely
`G.evenUnderAltState` and `G.oddUnderAltState`. -/
theorem isAlternatingState_iff_eq_even_or_odd (hs : 0 < s) (α : Fin s → ZMod 2) :
    G.IsAlternatingState α ↔ α = G.evenUnderAltState ∨ α = G.oddUnderAltState := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ G.isAlternatingState_evenUnderAltState)
    (fun h ↦ h ▸ G.isAlternatingState_oddUnderAltState)⟩
  have hdiag := (G.isAlternatingState_iff_diagram α).mp hα
  let r₀ : Fin (2 * s) := ⟨0, Nat.mul_pos zero_lt_two hs⟩
  cases ho : (G.diagram α).over r₀
  · left; apply G.selectedSet_injective; ext r
    rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_evenUnderAltState,
      BasedOrientedGaussCode.over_eq_of_isAlternating hdiag hs r, ho]
    by_cases he : Even r.val <;> simp [he]
  · right; apply G.selectedSet_injective; ext r
    rw [mem_selectedSet_iff_over_eq_false, mem_selectedSet_oddUnderAltState,
      BasedOrientedGaussCode.over_eq_of_isAlternating hdiag hs r, ho, ← Nat.not_even_iff_odd]
    by_cases he : Even r.val <;> simp [he]

/-- Every classical knot shadow with `0 < s` crossings has exactly `2` alternating states. -/
theorem card_alternatingStates (hs : 0 < s) :
    (Finset.univ.filter G.IsAlternatingState).card = 2 := by
  have hset : Finset.univ.filter G.IsAlternatingState =
      {G.evenUnderAltState, G.oddUnderAltState} := by
    ext α; simp [G.isAlternatingState_iff_eq_even_or_odd hs α]
  rw [hset, Finset.card_pair (G.evenUnderAltState_ne_oddUnderAltState hs)]

end MarkedWordAndAlternating
end KnotShadow

section CyclicOrder

/-- Open cyclic interval $(u, v)_{\mathrm{cyc}} \subseteq \mathrm{Fin}\, m$ along `Fin m`. -/
@[expose] def openCyclicInterval {m : ℕ} (u v : Fin m) : Finset (Fin m) :=
  if u < v then Finset.univ.filter (fun x ↦ u < x ∧ x < v)
  else Finset.univ.filter (fun x ↦ u < x ∨ x < v)
theorem openCyclicInterval_def {m : ℕ} (u v : Fin m) :
    openCyclicInterval u v = if u < v then Finset.univ.filter (fun x ↦ u < x ∧ x < v)
      else Finset.univ.filter (fun x ↦ u < x ∨ x < v) := by rfl

@[simp, grind =] theorem mem_openCyclicInterval_iff {m : ℕ} {u v x : Fin m} :
    x ∈ openCyclicInterval u v ↔ if u < v then u < x ∧ x < v else u < x ∨ x < v := by
  rw [openCyclicInterval_def]; split_ifs <;> simp
theorem left_notMem_openCyclicInterval {m : ℕ} (u v : Fin m) :
    u ∉ openCyclicInterval u v := by
  rw [mem_openCyclicInterval_iff]; split_ifs with huv <;> simp [huv]
theorem right_notMem_openCyclicInterval {m : ℕ} (u v : Fin m) :
    v ∉ openCyclicInterval u v := by
  rw [mem_openCyclicInterval_iff]; split_ifs with huv <;> simp [huv]
@[simp] theorem openCyclicInterval_self {m : ℕ} (u : Fin m) :
    openCyclicInterval u u = Finset.univ.erase u := by
  ext x; simp only [mem_openCyclicInterval_iff, lt_irrefl, ↓reduceIte, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h.symm⟩

/-- No point lies in the open cyclic interval from `u` to its cyclic successor `finRotate m u`. -/
theorem openCyclicInterval_finRotate {m : ℕ} (u : Fin m) :
    openCyclicInterval u (finRotate m u) = ∅ := by
  ext x; simp only [mem_openCyclicInterval_iff, Finset.notMem_empty, iff_false]
  have hu := u.isLt; have hx := x.isLt; have hrot := Fin.coe_finRotate_eq_ite u
  split_ifs with hlt <;> rw [Fin.lt_def, hrot] at hlt <;> simp only [Fin.lt_def, hrot] <;>
    split_ifs at hlt ⊢ <;> omega

/-- For distinct points `u ≠ v`, `openCyclicInterval u v` and `openCyclicInterval v u` are disjoint.
-/
theorem disjoint_openCyclicInterval_symm {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    Disjoint (openCyclicInterval u v) (openCyclicInterval v u) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_openCyclicInterval_iff] at hx1 hx2
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp only [hlt, ↓reduceIte, not_lt_of_gt hlt] at hx1 hx2
    exact hx2.elim (lt_asymm hx1.2) (lt_asymm hx1.1)
  · simp only [hgt, ↓reduceIte, not_lt_of_gt hgt] at hx1 hx2
    exact hx1.elim (fun h ↦ lt_asymm h hx2.2) (fun h ↦ lt_asymm h hx2.1)

/-- For distinct points `u ≠ v`, `openCyclicInterval u v ∪ openCyclicInterval v u` is
`Finset.univ \ {u, v}`. -/
theorem openCyclicInterval_union_symm {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    openCyclicInterval u v ∪ openCyclicInterval v u = Finset.univ \ {u, v} := by
  ext x; simp only [Finset.mem_union, mem_openCyclicInterval_iff, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp only [hlt, ↓reduceIte, not_lt_of_gt hlt]; rw [Fin.lt_def] at hlt
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  · simp only [hgt, ↓reduceIte, not_lt_of_gt hgt]; rw [Fin.lt_def] at hgt
    simp only [Fin.lt_def, Fin.ext_iff]; omega

theorem rev_mem_openCyclicInterval_rev_iff {m : ℕ} (u v x : Fin m) :
    x.rev ∈ openCyclicInterval u.rev v.rev ↔ x ∈ openCyclicInterval v u := by
  simp only [mem_openCyclicInterval_iff, Fin.rev_lt_rev]
  by_cases hvu : v < u <;> simp [hvu, and_comm, or_comm]

/-- Cyclic forward distance `(v - u) mod m` in `{0, ..., m - 1}` along `Fin m`. -/
def cyclicForwardDist {m : ℕ} (u v : Fin m) : ℕ := (v.val + m - u.val) % m
theorem cyclicForwardDist_def {m : ℕ} (u v : Fin m) :
    cyclicForwardDist u v = (v.val + m - u.val) % m := by rfl

/-- Explicit piecewise formula for `cyclicForwardDist`. -/
theorem cyclicForwardDist_eq_ite {m : ℕ} (u v : Fin m) :
    cyclicForwardDist u v = if u ≤ v then v.val - u.val else v.val + m - u.val := by
  rw [cyclicForwardDist_def]; have hu := u.isLt; have hv := v.isLt
  split_ifs with hle
  · rw [Fin.le_def] at hle; have heq : v.val + m - u.val = (v.val - u.val) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Fin.le_def] at hle; exact Nat.mod_eq_of_lt (by omega)

theorem cyclicForwardDist_lt {m : ℕ} (u v : Fin m) : cyclicForwardDist u v < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)
@[simp] theorem cyclicForwardDist_self {m : ℕ} (u : Fin m) :
    cyclicForwardDist u u = 0 := by rw [cyclicForwardDist_eq_ite]; simp
@[simp] theorem cyclicForwardDist_eq_zero_iff {m : ℕ} {u v : Fin m} :
    cyclicForwardDist u v = 0 ↔ v = u := by
  rw [cyclicForwardDist_eq_ite, Fin.ext_iff]; have hu := u.isLt; have hv := v.isLt
  split_ifs with hle <;> rw [Fin.le_def] at hle <;> omega
theorem cyclicForwardDist_pos_iff {m : ℕ} {u v : Fin m} :
    0 < cyclicForwardDist u v ↔ v ≠ u := Nat.pos_iff_ne_zero.trans cyclicForwardDist_eq_zero_iff.not

/-- `cyclicForwardDist u` is injective in its second argument. -/
theorem cyclicForwardDist_injective {m : ℕ} (u : Fin m) :
    Function.Injective (cyclicForwardDist u) := by
  intro v₁ v₂ h; rw [cyclicForwardDist_eq_ite, cyclicForwardDist_eq_ite] at h
  have hu := u.isLt; have hv₁ := v₁.isLt; have hv₂ := v₂.isLt; ext
  split_ifs at h with h1 h2 h2 <;> simp only [Fin.le_def] at h1 h2 <;> omega

/-- Cyclic forward distance is invariant under `finRotate m`. -/
theorem cyclicForwardDist_finRotate {m : ℕ} (u v : Fin m) :
    cyclicForwardDist (finRotate m u) (finRotate m v) = cyclicForwardDist u v := by
  rw [cyclicForwardDist_eq_ite, cyclicForwardDist_eq_ite]
  have hu := u.isLt; have hv := v.isLt
  have hru := Fin.coe_finRotate_eq_ite u; have hrv := Fin.coe_finRotate_eq_ite v
  simp only [Fin.le_def, hru, hrv]; split_ifs <;> omega

/-- Cyclic forward distance is invariant under `(finRotate m).symm`. -/
theorem cyclicForwardDist_finRotate_symm {m : ℕ} (u v : Fin m) :
    cyclicForwardDist ((finRotate m).symm u) ((finRotate m).symm v) = cyclicForwardDist u v := by
  have h := cyclicForwardDist_finRotate ((finRotate m).symm u) ((finRotate m).symm v)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h.symm

/-- Modular forward-distance characterization of `openCyclicInterval u v` for `u ≠ v`. -/
theorem mem_openCyclicInterval_iff_cyclicForwardDist {m : ℕ} {u v x : Fin m}
    (huv : u ≠ v) : x ∈ openCyclicInterval u v ↔
      0 < cyclicForwardDist u x ∧ cyclicForwardDist u x < cyclicForwardDist u v := by
  rw [mem_openCyclicInterval_iff, cyclicForwardDist_eq_ite u x, cyclicForwardDist_eq_ite u v]
  have hu := u.isLt; have hv := v.isLt; have hx := x.isLt
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
    simp only [Fin.lt_def, Fin.le_def] at h1 h2 h3 <;> simp only [Fin.lt_def] <;> omega

/-- `finRotate m` preserves membership in `openCyclicInterval`. -/
theorem finRotate_mem_openCyclicInterval_finRotate_iff {m : ℕ} (u v x : Fin m) :
    finRotate m x ∈ openCyclicInterval (finRotate m u) (finRotate m v) ↔
      x ∈ openCyclicInterval u v := by
  by_cases huv : u = v
  · subst huv; simp only [openCyclicInterval_self, Finset.mem_erase, Finset.mem_univ, and_true,
      (finRotate m).injective.ne_iff]
  · rw [mem_openCyclicInterval_iff_cyclicForwardDist ((finRotate m).injective.ne huv),
      mem_openCyclicInterval_iff_cyclicForwardDist huv, cyclicForwardDist_finRotate,
      cyclicForwardDist_finRotate]

/-- Subinterval inclusion on the left: for `u ≠ v` and `x ∈ openCyclicInterval u v`,
`openCyclicInterval u x ⊆ openCyclicInterval u v`. -/
theorem openCyclicInterval_subset_left_of_mem {m : ℕ} {u v x : Fin m} (huv : u ≠ v)
    (hx : x ∈ openCyclicInterval u v) : openCyclicInterval u x ⊆ openCyclicInterval u v := by
  have hux : u ≠ x := fun h ↦ left_notMem_openCyclicInterval u v (h ▸ hx)
  obtain ⟨_, hlt⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist huv).mp hx
  intro y hy; obtain ⟨hy0, hyx⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist hux).mp hy
  exact (mem_openCyclicInterval_iff_cyclicForwardDist huv).mpr ⟨hy0, hyx.trans hlt⟩

/-- Subinterval inclusion on the right: for `u ≠ v` and `x ∈ openCyclicInterval u v`,
`openCyclicInterval x v ⊆ openCyclicInterval u v`. -/
theorem openCyclicInterval_subset_right_of_mem {m : ℕ} {u v x : Fin m} (huv : u ≠ v)
    (hx : x ∈ openCyclicInterval u v) : openCyclicInterval x v ⊆ openCyclicInterval u v :=
  fun y hy ↦ (rev_mem_openCyclicInterval_rev_iff v u y).mp
    (openCyclicInterval_subset_left_of_mem (Fin.rev_injective.ne huv.symm)
      ((rev_mem_openCyclicInterval_rev_iff v u x).mpr hx)
      ((rev_mem_openCyclicInterval_rev_iff v x y).mpr hy))

/-- Directed cyclic arc relation on `S ⊆ Fin m`: `u, v ∈ S` and `openCyclicInterval u v` is
disjoint from `S`. -/
@[expose] def IsCyclicArc {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Disjoint S (openCyclicInterval u v)
theorem isCyclicArc_def {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    IsCyclicArc S u v = (u ∈ S ∧ v ∈ S ∧ Disjoint S (openCyclicInterval u v)) := by rfl
instance instDecidableRelIsCyclicArc {m : ℕ} (S : Finset (Fin m)) : DecidableRel (IsCyclicArc S) :=
  fun u v ↦ inferInstanceAs (Decidable (u ∈ S ∧ v ∈ S ∧ Disjoint S (openCyclicInterval u v)))

theorem IsCyclicArc.left_mem {m : ℕ} {S : Finset (Fin m)} {u v : Fin m} (h : IsCyclicArc S u v) :
    u ∈ S := h.1
theorem IsCyclicArc.right_mem {m : ℕ} {S : Finset (Fin m)} {u v : Fin m} (h : IsCyclicArc S u v) :
    v ∈ S := h.2.1
theorem IsCyclicArc.disjoint {m : ℕ} {S : Finset (Fin m)} {u v : Fin m} (h : IsCyclicArc S u v) :
    Disjoint S (openCyclicInterval u v) := h.2.2

/-- When `2 ≤ S.card`, the endpoints of any cyclic arc of `S` are distinct. -/
theorem IsCyclicArc.ne_of_two_le_card {m : ℕ} {S : Finset (Fin m)} {u v : Fin m}
    (hS : 2 ≤ S.card) (h : IsCyclicArc S u v) : u ≠ v := by
  rintro rfl; have hpos : 0 < (S.erase u).card := by have hc := Finset.card_erase_add_one h.1; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos; obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
  exact Finset.disjoint_left.mp h.2.2 hwS (by simp [hwu])

/-- An immediate cyclic step `(u, finRotate m u)` is a cyclic arc of `S` iff both lie in `S`. -/
theorem isCyclicArc_finRotate_iff {m : ℕ} (S : Finset (Fin m)) (u : Fin m) :
    IsCyclicArc S u (finRotate m u) ↔ u ∈ S ∧ finRotate m u ∈ S := by
  rw [isCyclicArc_def, openCyclicInterval_finRotate]; simp

/-- `finRotate m` preserves cyclic arcs. -/
theorem isCyclicArc_map_finRotate_iff {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    IsCyclicArc (S.map (finRotate m).toEmbedding) (finRotate m u) (finRotate m v) ↔
      IsCyclicArc S u v := by
  have hmem (x : Fin m) : finRotate m x ∈ S.map (finRotate m).toEmbedding ↔ x ∈ S := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rw [isCyclicArc_def, isCyclicArc_def, hmem u, hmem v, Finset.disjoint_left, Finset.disjoint_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hxS hxI ↦
    h (Finset.mem_map_of_mem _ hxS)
      ((finRotate_mem_openCyclicInterval_finRotate_iff u v x).mpr hxI),
    fun h y hyS ↦ ?_⟩
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyS
  exact fun hxI ↦ h hxS ((finRotate_mem_openCyclicInterval_finRotate_iff u v x).mp hxI)

/-- `(finRotate m).symm` preserves cyclic arcs. -/
theorem isCyclicArc_map_finRotate_symm_iff {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    IsCyclicArc (S.map (finRotate m).symm.toEmbedding)
        ((finRotate m).symm u) ((finRotate m).symm v) ↔ IsCyclicArc S u v := by
  rw [← isCyclicArc_map_finRotate_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmap : (S.map (finRotate m).symm.toEmbedding).map (finRotate m).toEmbedding = S := by
    ext x; rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [hmap]

@[simp] theorem isCyclicArc_map_revPerm_iff {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    IsCyclicArc (S.map Fin.revPerm.toEmbedding) u.rev v.rev ↔ IsCyclicArc S v u := by
  have hmem (x : Fin m) : x.rev ∈ S.map Fin.revPerm.toEmbedding ↔ x ∈ S := by simp
  rw [isCyclicArc_def, isCyclicArc_def, hmem u, hmem v, Finset.disjoint_left, Finset.disjoint_left]
  refine ⟨fun ⟨hu, hv, hd⟩ ↦ ⟨hv, hu, fun x hxS hxI ↦
    hd (Finset.mem_map_of_mem _ hxS) ((rev_mem_openCyclicInterval_rev_iff u v x).mpr hxI)⟩,
    fun ⟨hv, hu, hd⟩ ↦ ⟨hu, hv, fun y hyS hyI ↦ ?_⟩⟩
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyS
  exact hd hxS ((rev_mem_openCyclicInterval_rev_iff u v x).mp hyI)

/-- Uniqueness of the cyclic successor of `u` in `S`. -/
theorem IsCyclicArc.eq_of_left {m : ℕ} {S : Finset (Fin m)} {u v₁ v₂ : Fin m}
    (h₁ : IsCyclicArc S u v₁) (h₂ : IsCyclicArc S u v₂) : v₁ = v₂ := by
  by_cases hv₁ : v₁ = u
  · subst hv₁; by_contra hne
    exact Finset.disjoint_left.mp h₁.disjoint h₂.right_mem (by simp [Ne.symm hne])
  · by_cases hv₂ : v₂ = u
    · subst hv₂; exact (Finset.disjoint_left.mp h₂.disjoint h₁.right_mem (by simp [hv₁])).elim
    · rcases lt_trichotomy (cyclicForwardDist u v₁) (cyclicForwardDist u v₂) with hlt | heq | hgt
      · exact (Finset.disjoint_left.mp h₂.disjoint h₁.right_mem
          ((mem_openCyclicInterval_iff_cyclicForwardDist (Ne.symm hv₂)).mpr
            ⟨cyclicForwardDist_pos_iff.mpr hv₁, hlt⟩)).elim
      · exact cyclicForwardDist_injective u heq
      · exact (Finset.disjoint_left.mp h₁.disjoint h₂.right_mem
          ((mem_openCyclicInterval_iff_cyclicForwardDist (Ne.symm hv₁)).mpr
            ⟨cyclicForwardDist_pos_iff.mpr hv₂, hgt⟩)).elim

/-- Uniqueness of the cyclic predecessor of `v` in `S`. -/
theorem IsCyclicArc.eq_of_right {m : ℕ} {S : Finset (Fin m)} {u₁ u₂ v : Fin m}
    (h₁ : IsCyclicArc S u₁ v) (h₂ : IsCyclicArc S u₂ v) : u₁ = u₂ :=
  Fin.rev_injective <| ((isCyclicArc_map_revPerm_iff S v u₁).mpr h₁).eq_of_left
    ((isCyclicArc_map_revPerm_iff S v u₂).mpr h₂)

/-- Every element `u ∈ S` has a unique cyclic successor `v` in `S`. -/
theorem existsUnique_isCyclicArc_right {m : ℕ} {S : Finset (Fin m)} {u : Fin m} (hu : u ∈ S) :
    ∃! v : Fin m, IsCyclicArc S u v := by
  by_cases hne : (S.erase u).Nonempty
  · obtain ⟨v, hv_er, hv_min⟩ := Finset.exists_min_image (S.erase u) (cyclicForwardDist u) hne
    obtain ⟨hvu, hvS⟩ := Finset.mem_erase.mp hv_er
    have harc : IsCyclicArc S u v := ⟨hu, hvS, Finset.disjoint_left.mpr fun x hxS hxI ↦ by
      obtain ⟨hx0, hxv⟩ := (mem_openCyclicInterval_iff_cyclicForwardDist hvu.symm).mp hxI
      exact not_lt_of_ge
        (hv_min x (Finset.mem_erase.mpr ⟨cyclicForwardDist_pos_iff.mp hx0, hxS⟩)) hxv⟩
    exact ⟨v, harc, fun _ hw ↦ hw.eq_of_left harc⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have harc : IsCyclicArc S u u := ⟨hu, hu, Finset.disjoint_left.mpr fun x hxS hxI ↦ by
      rw [openCyclicInterval_self, Finset.mem_erase] at hxI
      have hx_er : x ∈ S.erase u := Finset.mem_erase.mpr ⟨hxI.1, hxS⟩
      rw [hne] at hx_er; exact Finset.notMem_empty x hx_er⟩
    exact ⟨u, harc, fun _ hw ↦ hw.eq_of_left harc⟩

/-- Every element `v ∈ S` has a unique cyclic predecessor `u` in `S`. -/
theorem existsUnique_isCyclicArc_left {m : ℕ} {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S) :
    ∃! u : Fin m, IsCyclicArc S u v := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_isCyclicArc_right
    (show v.rev ∈ S.map Fin.revPerm.toEmbedding from Finset.mem_map_of_mem _ hv)
  refine ⟨w.rev, (isCyclicArc_map_revPerm_iff S v w.rev).mp (by simpa using hw),
    fun u hu ↦ Fin.rev_injective ?_⟩
  simpa using huniq u.rev ((isCyclicArc_map_revPerm_iff S v u).mpr hu)

/-- A finite subset `S ⊆ Fin m` cuts the oriented circle into exactly `S.card` cyclic arcs. -/
theorem card_cyclicArcs_eq_card {m : ℕ} (S : Finset (Fin m)) :
    ((S ×ˢ S).filter fun p ↦ IsCyclicArc S p.1 p.2).card = S.card :=
  Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp₁ _ hp₂ h1 ↦ Prod.ext h1 <| by
      have ha₁ := (Finset.mem_filter.mp hp₁).2
      rw [h1] at ha₁; exact ha₁.eq_of_left (Finset.mem_filter.mp hp₂).2)
    (fun u hu ↦ let ⟨v, harc, _⟩ := existsUnique_isCyclicArc_right hu
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, harc.right_mem⟩, harc⟩, rfl⟩)

/-- Symmetric relation asserting that `u` and `v` are cyclically consecutive in `S ⊆ Fin m`. -/
@[expose] def AreCyclicallyConsecutive {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) : Prop :=
  IsCyclicArc S u v ∨ IsCyclicArc S v u
theorem areCyclicallyConsecutive_def {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    AreCyclicallyConsecutive S u v = (IsCyclicArc S u v ∨ IsCyclicArc S v u) := by rfl
instance instDecidableRelAreCyclicallyConsecutive {m : ℕ} (S : Finset (Fin m)) :
    DecidableRel (AreCyclicallyConsecutive S) :=
  fun u v ↦ inferInstanceAs (Decidable (IsCyclicArc S u v ∨ IsCyclicArc S v u))

theorem areCyclicallyConsecutive_comm {m : ℕ} {S : Finset (Fin m)} {u v : Fin m} :
    AreCyclicallyConsecutive S u v ↔ AreCyclicallyConsecutive S v u := Or.comm
theorem AreCyclicallyConsecutive.symm {m : ℕ} {S : Finset (Fin m)} {u v : Fin m}
    (h : AreCyclicallyConsecutive S u v) : AreCyclicallyConsecutive S v u := Or.symm h

/-- `finRotate m` preserves cyclic consecutiveness. -/
theorem areCyclicallyConsecutive_map_finRotate_iff {m : ℕ} (S : Finset (Fin m)) (u v : Fin m) :
    AreCyclicallyConsecutive (S.map (finRotate m).toEmbedding) (finRotate m u) (finRotate m v) ↔
      AreCyclicallyConsecutive S u v := by
  rw [areCyclicallyConsecutive_def, areCyclicallyConsecutive_def, isCyclicArc_map_finRotate_iff,
    isCyclicArc_map_finRotate_iff]

/-- `(finRotate m).symm` preserves cyclic consecutiveness. -/
theorem areCyclicallyConsecutive_map_finRotate_symm_iff {m : ℕ} (S : Finset (Fin m))
    (u v : Fin m) : AreCyclicallyConsecutive (S.map (finRotate m).symm.toEmbedding)
      ((finRotate m).symm u) ((finRotate m).symm v) ↔ AreCyclicallyConsecutive S u v := by
  rw [areCyclicallyConsecutive_def, areCyclicallyConsecutive_def,
    isCyclicArc_map_finRotate_symm_iff, isCyclicArc_map_finRotate_symm_iff]

@[simp] theorem areCyclicallyConsecutive_map_revPerm_iff {m : ℕ} (S : Finset (Fin m))
    (u v : Fin m) : AreCyclicallyConsecutive (S.map Fin.revPerm.toEmbedding) u.rev v.rev ↔
      AreCyclicallyConsecutive S u v := by
  rw [areCyclicallyConsecutive_def, areCyclicallyConsecutive_def, isCyclicArc_map_revPerm_iff,
    isCyclicArc_map_revPerm_iff, or_comm]

end CyclicOrder
end Papers.arxiv_2608_07319
