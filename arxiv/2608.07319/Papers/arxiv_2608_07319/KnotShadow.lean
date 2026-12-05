module

public import PaperLib.KnotTheory.GaussCode.Planar
public import Mathlib.Data.ZMod.Basic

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
# Classical Knot Shadows, Semi-Arcs, R1-Reducedness, and State Diagrams

This module formalizes Subsection 2.1 and the state-to-diagram encoding of Subsection 2.2 from Bo
Chen, Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`): classical unicursal
knot shadows $G$ on $S^2$ represented by planar occurrence words $W = w_0 \dots w_{2s-1}$, first
and second occurrence positions $p_i^0 < p_i^1$, semi-arcs $h_r = (w_r, w_{r+1})$, R1-reducedness,
and the bijection between binary state vectors $\alpha \in (\mathbb{Z}/2\mathbb{Z})^s$ and knot
diagrams supported on $G$.

## Main declarations

* `Papers.arxiv_2608_07319.allOnesState`: the all-ones state vector $\mathbf{1} = (1, \dots, 1)$.
* `Papers.arxiv_2608_07319.KnotShadow`: classical unicursal $s$-crossing knot shadow on $S^2$.
* `Papers.arxiv_2608_07319.KnotShadow.baseDiagram`, `KnotShadow.firstOcc`,
  `KnotShadow.secondOcc`, `KnotShadow.isEven`: reference state-zero diagram, ordered occurrences,
  and Gauss parity on `KnotShadow`.
* `Papers.arxiv_2608_07319.KnotShadow.semiArcEndpoints`,
  `Papers.arxiv_2608_07319.KnotShadow.IsR1Reduced`: semi-arcs $h_r$ and R1-reducedness.
* `Papers.arxiv_2608_07319.KnotShadow.diagram`, `Papers.arxiv_2608_07319.toKnotShadow`,
  `Papers.arxiv_2608_07319.HasShadow`, `Papers.arxiv_2608_07319.KnotShadow.Diagram`,
  `Papers.arxiv_2608_07319.KnotShadow.stateEquivDiagram`: state-to-diagram map and bijection
  $(\mathbb{Z}/2\mathbb{Z})^s \simeq G.\mathrm{Diagram}$.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 196–259):
  * `\label{def:shadow}`, `\label{eq:word}` (lines 198–220): `KnotShadow`,
    `KnotShadow.baseDiagram`, `KnotShadow.isEven`, `KnotShadow.firstOcc`, `KnotShadow.secondOcc`.
  * `\label{def:semiarc}` (lines 226–234): `KnotShadow.semiArcEndpoints`, `KnotShadow.IsR1Reduced`.
  * State-to-diagram encoding (lines 238–259): `allOnesState`, `KnotShadow.diagram`,
    `toKnotShadow`, `HasShadow`, `KnotShadow.Diagram`, `KnotShadow.stateEquivDiagram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_add_eq_one_iff (x y : ZMod 2) : x + y = 1 ↔ (x = 1 ↔ ¬ y = 1) := by
  revert x y; decide

/-- The all-ones binary state vector $\mathbf{1} = (1, \dots, 1) \in (\mathbb{Z}/2\mathbb{Z})^s$. -/
@[expose] def allOnesState (s : ℕ) : Fin s → ZMod 2 := fun _ ↦ 1
theorem allOnesState_def (s : ℕ) : allOnesState s = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem allOnesState_apply (s : ℕ) (i : Fin s) : allOnesState s i = 1 := by rfl

/-- A classical unicursal knot shadow $G$ on $S^2$ with $s$ transverse crossings, presented by its
occurrence word $W = w_0 \dots w_{2s-1}$, preimage matching `partner`, reference crossing signs
`baseSign` in the state-zero diagram, and planar cellular embeddability on $S^2$. -/
structure KnotShadow (s : ℕ) where
  /-- Occurrence word `W = w_0 ... w_{2s-1}` recording the crossing label at each position. -/
  word : Fin (2 * s) → Fin s
  /-- Perfect matching pairing the two preimage occurrences `{p_i^0, p_i^1}` of each crossing. -/
  partner : PerfectMatching (Fin (2 * s))
  /-- Local planar crossing sign when the first occurrence is selected as undercrossing. -/
  baseSign : Fin s → ℤˣ
  /-- Two positions carry the same crossing label iff they are equal or partnered. -/
  word_eq_iff : ∀ r r', word r = word r' ↔ r' = r ∨ r' = partner.val r
  /-- Planar cellular embeddability of the underlying `4`-valent shadow on `S²`. -/
  isPlanar_base :
    (BasedOrientedGaussCode.mk word (fun r ↦ decide (partner.val r < r)) baseSign partner
      word_eq_iff (fun r ↦ by
        simp only [PerfectMatching.apply_apply]
        rcases lt_or_gt_of_ne (partner.apply_ne r) with h | h <;>
          simp [h, not_lt_of_gt h])).IsPlanar

namespace KnotShadow
scoped[Papers.arxiv_2608_07319] attribute [simp] KnotShadow.word_eq_iff

/-- Two knot shadows are equal when their occurrence words and base crossing signs agree; the
partner matching is uniquely forced by `word_eq_iff`. -/
@[ext]
theorem ext {s : ℕ} {G₁ G₂ : KnotShadow s} (hword : G₁.word = G₂.word)
    (hsign : G₁.baseSign = G₂.baseSign) : G₁ = G₂ := by
  have hpartner : G₁.partner = G₂.partner := by
    apply Subtype.ext (Equiv.ext fun r ↦ ?_)
    have hsame : G₁.word r = G₁.word (G₂.partner.val r) := by
      rw [hword]; exact (G₂.word_eq_iff r (G₂.partner.val r)).mpr (Or.inr rfl)
    rcases (G₁.word_eq_iff r (G₂.partner.val r)).mp hsame with h | h
    exacts [(G₂.partner.apply_ne r h).elim, h.symm]
  cases G₁; cases G₂; cases hword; cases hsign; cases hpartner; rfl

section ShadowBasics
variable {s : ℕ} (G : KnotShadow s)

@[simp, grind =] theorem word_partner (r : Fin (2 * s)) : G.word (G.partner.val r) = G.word r :=
  ((G.word_eq_iff r (G.partner.val r)).mpr (Or.inr rfl)).symm

/-- The reference state-zero diagram on `G`, where every first occurrence is undercrossing. -/
def baseDiagram : BasedOrientedGaussCode s where
  visit := G.word
  over r := decide (G.partner.val r < r)
  sign := G.baseSign
  partner := G.partner
  visit_eq_iff := G.word_eq_iff
  over_partner r := by
    simp only [PerfectMatching.apply_apply]
    rcases lt_or_gt_of_ne (G.partner.apply_ne r) with h | h <;> simp [h, not_lt_of_gt h]

theorem baseDiagram_def : G.baseDiagram =
      ⟨G.word, fun r ↦ decide (G.partner.val r < r), G.baseSign, G.partner, G.word_eq_iff,
        fun r ↦ by
          simp only [PerfectMatching.apply_apply]
          rcases lt_or_gt_of_ne (G.partner.apply_ne r) with h | h <;>
            simp [h, not_lt_of_gt h]⟩ := by rfl

@[simp, grind =] theorem baseDiagram_visit : G.baseDiagram.visit = G.word := by rfl
@[simp, grind =] theorem baseDiagram_over (r : Fin (2 * s)) :
    G.baseDiagram.over r = decide (G.partner.val r < r) := by rfl
@[simp, grind =] theorem baseDiagram_sign : G.baseDiagram.sign = G.baseSign := by rfl
@[simp, grind =] theorem baseDiagram_partner : G.baseDiagram.partner = G.partner := by rfl

/-- Every crossing label in `Fin s` occurs in `G.word`. -/
theorem word_surjective : Function.Surjective G.word := G.baseDiagram.visit_surjective

@[simp] theorem isPlanar_baseDiagram : G.baseDiagram.IsPlanar := G.isPlanar_base
@[simp] theorem isEven_baseDiagram : G.baseDiagram.IsEven := G.isPlanar_baseDiagram.isEven

/-- Every partnered pair of occurrences in a classical knot shadow has odd position sum. -/
theorem isEven (r : Fin (2 * s)) : Odd (r.val + (G.partner.val r).val) :=
  (G.baseDiagram.isEven_def).mp G.isEven_baseDiagram r

/-- Partnered occurrence positions in a classical knot shadow have opposite parities modulo `2`. -/
theorem val_mod_two_partner_ne (r : Fin (2 * s)) : (G.partner.val r).val % 2 ≠ r.val % 2 :=
  ((G.baseDiagram.isEven_iff_mod_two_ne).mp G.isEven_baseDiagram r).symm

/-- The first occurrence position $p_i^0 \in \mathrm{Fin}(2s)$ of crossing $i$ along $G$. -/
noncomputable def firstOcc (i : Fin s) : Fin (2 * s) := G.baseDiagram.firstVisit i
theorem firstOcc_def (i : Fin s) : G.firstOcc i = G.baseDiagram.firstVisit i := by rfl

/-- The second occurrence position $p_i^1 \in \mathrm{Fin}(2s)$ of crossing $i$ along $G$. -/
noncomputable def secondOcc (i : Fin s) : Fin (2 * s) := G.baseDiagram.secondVisit i
theorem secondOcc_def (i : Fin s) : G.secondOcc i = G.baseDiagram.secondVisit i := by rfl

@[simp, grind =] theorem baseDiagram_firstVisit (i : Fin s) :
    G.baseDiagram.firstVisit i = G.firstOcc i := by rfl
@[simp, grind =] theorem baseDiagram_secondVisit (i : Fin s) :
    G.baseDiagram.secondVisit i = G.secondOcc i := by rfl
@[simp] theorem firstOcc_lt_secondOcc (i : Fin s) : G.firstOcc i < G.secondOcc i :=
  G.baseDiagram.firstVisit_lt_secondVisit i
@[simp, grind =] theorem word_firstOcc (i : Fin s) : G.word (G.firstOcc i) = i :=
  G.baseDiagram.visit_firstVisit i
@[simp, grind =] theorem word_secondOcc (i : Fin s) : G.word (G.secondOcc i) = i :=
  G.baseDiagram.visit_secondVisit i
@[simp, grind =] theorem partner_firstOcc (i : Fin s) :
    G.partner.val (G.firstOcc i) = G.secondOcc i := G.baseDiagram.partner_firstVisit i
@[simp, grind =] theorem partner_secondOcc (i : Fin s) :
    G.partner.val (G.secondOcc i) = G.firstOcc i := G.baseDiagram.partner_secondVisit i

/-- Position `r` carries crossing label `i` iff `r = G.firstOcc i` or `r = G.secondOcc i`. -/
theorem word_eq_iff_eq_firstOcc_or_secondOcc (r : Fin (2 * s)) (i : Fin s) :
    G.word r = i ↔ r = G.firstOcc i ∨ r = G.secondOcc i :=
  G.baseDiagram.visit_eq_iff_eq_firstVisit_or_secondVisit r i

/-- `KnotShadow.firstOcc` is injective. -/
theorem firstOcc_injective : Function.Injective G.firstOcc := G.baseDiagram.firstVisit_injective
@[simp] theorem firstOcc_inj {i j : Fin s} : G.firstOcc i = G.firstOcc j ↔ i = j :=
  G.firstOcc_injective.eq_iff

/-- `KnotShadow.secondOcc` is injective. -/
theorem secondOcc_injective : Function.Injective G.secondOcc := G.baseDiagram.secondVisit_injective
@[simp] theorem secondOcc_inj {i j : Fin s} : G.secondOcc i = G.secondOcc j ↔ i = j :=
  G.secondOcc_injective.eq_iff

@[simp] theorem firstOcc_ne_secondOcc (i : Fin s) : G.firstOcc i ≠ G.secondOcc i :=
  (G.firstOcc_lt_secondOcc i).ne

/-- For every crossing `i`, `(G.firstOcc i).val + (G.secondOcc i).val` is odd. -/
theorem odd_firstOcc_add_secondOcc (i : Fin s) : Odd ((G.firstOcc i).val + (G.secondOcc i).val) :=
  by simpa using G.isEven (G.firstOcc i)

/-- For every crossing `i`, `G.firstOcc i` and `G.secondOcc i` have opposite parities modulo `2`. -/
theorem val_firstOcc_mod_two_ne_secondOcc (i : Fin s) :
    (G.firstOcc i).val % 2 ≠ (G.secondOcc i).val % 2 := by
  have h := (G.val_mod_two_partner_ne (G.firstOcc i)).symm; rwa [partner_firstOcc] at h

@[grind =] theorem baseDiagram_over_firstOcc (i : Fin s) :
    G.baseDiagram.over (G.firstOcc i) = false := by
  rw [baseDiagram_over, partner_firstOcc, decide_eq_false_iff_not]
  exact not_lt_of_gt (G.firstOcc_lt_secondOcc i)

@[grind =] theorem baseDiagram_over_secondOcc (i : Fin s) :
    G.baseDiagram.over (G.secondOcc i) = true := by
  rw [baseDiagram_over, partner_secondOcc, decide_eq_true_eq]; exact G.firstOcc_lt_secondOcc i

/-- Ordered pair of crossing endpoints `(w_r, w_{r+1})` of the `r`-th semi-arc $h_r$ of `G`. -/
def semiArcEndpoints (r : Fin (2 * s)) : Fin s × Fin s := (G.word r, G.word (finRotate (2 * s) r))
theorem semiArcEndpoints_def (r : Fin (2 * s)) :
    G.semiArcEndpoints r = (G.word r, G.word (finRotate (2 * s) r)) := by rfl
@[simp, grind =] theorem semiArcEndpoints_fst (r : Fin (2 * s)) :
    (G.semiArcEndpoints r).1 = G.word r := by rfl
@[simp, grind =] theorem semiArcEndpoints_snd (r : Fin (2 * s)) :
    (G.semiArcEndpoints r).2 = G.word (finRotate (2 * s) r) := by rfl

/-- A knot shadow `G` is **R1-reduced** when no two cyclically adjacent positions in `G.word` agree.
-/
@[expose] def IsR1Reduced : Prop := ∀ r : Fin (2 * s), G.word r ≠ G.word (finRotate (2 * s) r)
theorem isR1Reduced_def :
    G.IsR1Reduced = ∀ r : Fin (2 * s), G.word r ≠ G.word (finRotate (2 * s) r) := by rfl
@[simp, grind =] theorem isR1Reduced_iff :
    G.IsR1Reduced ↔ ∀ r : Fin (2 * s), G.word r ≠ G.word (finRotate (2 * s) r) := by rfl

end ShadowBasics

section R1ReducedAPI
variable {s : ℕ}

/-- Decidability of `KnotShadow.IsR1Reduced`. -/
instance instDecidablePredIsR1Reduced : DecidablePred (@IsR1Reduced s) := fun G ↦
  inferInstanceAs (Decidable (∀ r : Fin (2 * s), G.word r ≠ G.word (finRotate (2 * s) r)))

/-- In an R1-reduced shadow, `G.word r` differs from `G.word (finRotate (2 * s) r)`. -/
theorem IsR1Reduced.word_ne_finRotate {G : KnotShadow s} (hG : G.IsR1Reduced) (r : Fin (2 * s)) :
    G.word r ≠ G.word (finRotate (2 * s) r) := hG r

/-- In an R1-reduced shadow, `G.word ((finRotate (2 * s)).symm r)` differs from `G.word r`. -/
theorem IsR1Reduced.word_finRotate_symm_ne {G : KnotShadow s} (hG : G.IsR1Reduced)
    (r : Fin (2 * s)) : G.word ((finRotate (2 * s)).symm r) ≠ G.word r := by
  have h := hG ((finRotate (2 * s)).symm r); rwa [Equiv.apply_symm_apply] at h

end R1ReducedAPI

section DiagramsOnShadow
variable {s : ℕ} (G : KnotShadow s)

/-- The knot diagram on `G` associated to binary state `α : Fin s → ZMod 2`, obtained by switching
the crossings `i` with `α i = 1` in `G.baseDiagram`. -/
def diagram (α : Fin s → ZMod 2) : BasedOrientedGaussCode s :=
  G.baseDiagram.switchCrossings (Finset.univ.filter fun i ↦ α i = 1)
theorem diagram_def (α : Fin s → ZMod 2) :
    G.diagram α = G.baseDiagram.switchCrossings (Finset.univ.filter fun i ↦ α i = 1) := by rfl

@[simp, grind =] theorem diagram_zero : G.diagram 0 = G.baseDiagram := by
  rw [diagram_def]
  have hempty : (Finset.univ.filter fun i : Fin s ↦ (0 : Fin s → ZMod 2) i = 1) = ∅ := by
    ext i; simp
  rw [hempty, BasedOrientedGaussCode.switchCrossings_empty]

@[simp, grind =] theorem diagram_visit (α : Fin s → ZMod 2) : (G.diagram α).visit = G.word := by
  rw [diagram_def, BasedOrientedGaussCode.visit_switchCrossings, baseDiagram_visit]
@[simp, grind =] theorem diagram_partner (α : Fin s → ZMod 2) :
    (G.diagram α).partner = G.partner := by
  rw [diagram_def, BasedOrientedGaussCode.partner_switchCrossings, baseDiagram_partner]
@[simp, grind =] theorem diagram_firstVisit (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).firstVisit i = G.firstOcc i := by
  rw [diagram_def, BasedOrientedGaussCode.firstVisit_switchCrossings, baseDiagram_firstVisit]
@[simp, grind =] theorem diagram_secondVisit (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).secondVisit i = G.secondOcc i := by
  rw [diagram_def, BasedOrientedGaussCode.secondVisit_switchCrossings, baseDiagram_secondVisit]

@[simp, grind =] theorem diagram_over_firstOcc (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).over (G.firstOcc i) = decide (α i = 1) := by
  rw [diagram_def, BasedOrientedGaussCode.over_switchCrossings, baseDiagram_visit, word_firstOcc,
    baseDiagram_over_firstOcc]
  by_cases h : α i = 1 <;> simp [h]

@[simp, grind =] theorem diagram_over_secondOcc (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).over (G.secondOcc i) = decide (α i = 0) := by
  rw [diagram_def, BasedOrientedGaussCode.over_switchCrossings, baseDiagram_visit, word_secondOcc,
    baseDiagram_over_secondOcc]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

@[simp, grind =] theorem diagram_sign (α : Fin s → ZMod 2) (i : Fin s) :
    (G.diagram α).sign i = if α i = 0 then G.baseSign i else -G.baseSign i := by
  rw [diagram_def, BasedOrientedGaussCode.sign_switchCrossings, baseDiagram_sign]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

@[simp] theorem isPlanar_diagram (α : Fin s → ZMod 2) : (G.diagram α).IsPlanar := by
  rw [diagram_def, BasedOrientedGaussCode.isPlanar_switchCrossings_iff]
  exact G.isPlanar_baseDiagram

@[simp] theorem isPlanarKnot_toOrientedPDCode_diagram (α : Fin s → ZMod 2) :
    (G.diagram α).toOrientedPDCode.IsPlanarKnot :=
  ((G.diagram α).isPlanar_iff_isPlanarKnot).mp (G.isPlanar_diagram α)

/-- Adding binary state `β` switches strands at the crossings where `β i = 1`. -/
theorem diagram_add (α β : Fin s → ZMod 2) :
    G.diagram (α + β) = (G.diagram α).switchCrossings (Finset.univ.filter fun i ↦ β i = 1) := by
  rw [diagram_def, diagram_def, BasedOrientedGaussCode.switchCrossings_symmDiff]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, Pi.add_apply,
    zmod2_add_eq_one_iff]; tauto

@[simp, grind =] theorem diagram_add_single (α : Fin s → ZMod 2) (c : Fin s) :
    G.diagram (α + Pi.single c 1) = (G.diagram α).switchCrossing c := by
  rw [diagram_add]
  have hsing :
      (Finset.univ.filter fun i : Fin s ↦ (Pi.single c 1 : Fin s → ZMod 2) i = 1) = {c} := by
    ext i; by_cases h : i = c <;> simp [h]
  rw [hsing, BasedOrientedGaussCode.switchCrossings_singleton]

@[simp, grind =] theorem diagram_add_allOnesState (α : Fin s → ZMod 2) :
    G.diagram (α + allOnesState s) = (G.diagram α).switchAll := by
  rw [diagram_add]
  have huniv : (Finset.univ.filter fun i : Fin s ↦ allOnesState s i = 1) = Finset.univ := by
    ext i; simp
  rw [huniv, BasedOrientedGaussCode.switchCrossings_univ]

/-- The state-to-diagram map `G.diagram` is injective. -/
theorem diagram_injective : Function.Injective G.diagram := by
  intro α β h; funext i
  have ho := congrArg (fun D ↦ D.over (G.firstOcc i)) h
  simp only [diagram_over_firstOcc, decide_eq_decide] at ho
  rcases zmod2_eq_zero_or_one (α i) with hα | hα <;>
    rcases zmod2_eq_zero_or_one (β i) with hβ | hβ <;> simp_all

@[simp] theorem diagram_inj {α β : Fin s → ZMod 2} : G.diagram α = G.diagram β ↔ α = β :=
  G.diagram_injective.eq_iff

end DiagramsOnShadow
end KnotShadow

section ToKnotShadow
variable {s : ℕ}

private lemma switchCrossings_firstVisit_over_eq_base (D : BasedOrientedGaussCode s) :
    D.switchCrossings (Finset.univ.filter fun i ↦ D.over (D.firstVisit i) = true) =
      BasedOrientedGaussCode.mk D.visit (fun r ↦ decide (D.partner.val r < r))
        (fun i ↦ if D.over (D.firstVisit i) = false then D.sign i else -D.sign i)
        D.partner D.visit_eq_iff (fun r ↦ by
          simp only [PerfectMatching.apply_apply]
          rcases lt_or_gt_of_ne (D.partner.apply_ne r) with h | h <;>
            simp [h, not_lt_of_gt h]) := by
  refine BasedOrientedGaussCode.ext (D.visit_switchCrossings _) (funext fun r ↦ ?_)
    (funext fun i ↦ ?_)
  · rw [BasedOrientedGaussCode.over_switchCrossings]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set i := D.visit r
    rcases (D.visit_eq_iff_eq_firstVisit_or_secondVisit r i).mp rfl with hr | hr
    · rw [hr, D.partner_firstVisit, decide_eq_false (not_lt_of_gt (D.firstVisit_lt_secondVisit i))]
      cases D.over (D.firstVisit i) <;> simp
    · rw [hr, D.partner_secondVisit, decide_eq_true (D.firstVisit_lt_secondVisit i)]
      have ho2 : D.over (D.secondVisit i) = !D.over (D.firstVisit i) := by
        rw [← D.partner_firstVisit, D.over_partner]
      rw [ho2]; cases D.over (D.firstVisit i) <;> simp
  · rw [BasedOrientedGaussCode.sign_switchCrossings]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases D.over (D.firstVisit i) <;> simp

/-- Underlying classical knot shadow of a planar based oriented Gauss code `D`. -/
noncomputable def toKnotShadow (D : BasedOrientedGaussCode s) (hD : D.IsPlanar) : KnotShadow s where
  word := D.visit
  partner := D.partner
  baseSign i := if D.over (D.firstVisit i) = false then D.sign i else -D.sign i
  word_eq_iff := D.visit_eq_iff
  isPlanar_base := by
    rw [← switchCrossings_firstVisit_over_eq_base D, D.isPlanar_switchCrossings_iff]; exact hD

@[simp, grind =] theorem toKnotShadow_word (D : BasedOrientedGaussCode s) (hD : D.IsPlanar) :
    (toKnotShadow D hD).word = D.visit := by rfl
@[simp, grind =] theorem toKnotShadow_partner (D : BasedOrientedGaussCode s) (hD : D.IsPlanar) :
    (toKnotShadow D hD).partner = D.partner := by rfl
@[simp, grind =] theorem toKnotShadow_baseSign (D : BasedOrientedGaussCode s) (hD : D.IsPlanar)
    (i : Fin s) : (toKnotShadow D hD).baseSign i =
      if D.over (D.firstVisit i) = false then D.sign i else -D.sign i := by rfl

@[simp, grind =] theorem toKnotShadow_baseDiagram (D : BasedOrientedGaussCode s)
    (hD : D.IsPlanar) : (toKnotShadow D hD).baseDiagram =
      D.switchCrossings (Finset.univ.filter fun i ↦ D.over (D.firstVisit i) = true) :=
  (switchCrossings_firstVisit_over_eq_base D).symm

@[simp, grind =] theorem toKnotShadow_firstOcc (D : BasedOrientedGaussCode s) (hD : D.IsPlanar)
    (i : Fin s) : (toKnotShadow D hD).firstOcc i = D.firstVisit i := by
  rw [KnotShadow.firstOcc_def, toKnotShadow_baseDiagram,
    BasedOrientedGaussCode.firstVisit_switchCrossings]

@[simp, grind =] theorem toKnotShadow_secondOcc (D : BasedOrientedGaussCode s) (hD : D.IsPlanar)
    (i : Fin s) : (toKnotShadow D hD).secondOcc i = D.secondVisit i := by
  rw [KnotShadow.secondOcc_def, toKnotShadow_baseDiagram,
    BasedOrientedGaussCode.secondVisit_switchCrossings]

/-- Every planar Gauss code `D` is recovered from `toKnotShadow D hD` at its first-visit state. -/
@[simp] theorem diagram_toKnotShadow_eq_self (D : BasedOrientedGaussCode s) (hD : D.IsPlanar) :
    (toKnotShadow D hD).diagram (fun i ↦ if D.over (D.firstVisit i) then 1 else 0) = D := by
  rw [KnotShadow.diagram_def, toKnotShadow_baseDiagram]
  have hfilt : (Finset.univ.filter fun i : Fin s ↦
      (if D.over (D.firstVisit i) = true then (1 : ZMod 2) else 0) = 1) =
      (Finset.univ.filter fun i : Fin s ↦ D.over (D.firstVisit i) = true) := by
    ext i; cases D.over (D.firstVisit i) <;> simp
  rw [hfilt, D.switchCrossings_switchCrossings_self]

/-- Predicate asserting that `D` is a knot diagram supported on the classical shadow `G`. -/
def HasShadow (D : BasedOrientedGaussCode s) (G : KnotShadow s) : Prop :=
  ∃ α : Fin s → ZMod 2, D = G.diagram α
theorem hasShadow_def (D : BasedOrientedGaussCode s) (G : KnotShadow s) :
    HasShadow D G = ∃ α : Fin s → ZMod 2, D = G.diagram α := by rfl
@[grind =] theorem hasShadow_iff {D : BasedOrientedGaussCode s} {G : KnotShadow s} :
    HasShadow D G ↔ ∃ α : Fin s → ZMod 2, D = G.diagram α := by rfl

end ToKnotShadow

namespace KnotShadow
section DiagramType
variable {s : ℕ} (G : KnotShadow s)

@[simp] theorem diagram_hasShadow (α : Fin s → ZMod 2) : HasShadow (G.diagram α) G := ⟨α, rfl⟩

/-- The type of based oriented knot diagrams supported on the classical shadow `G`. -/
abbrev Diagram : Type := {D : BasedOrientedGaussCode s // HasShadow D G}

private lemma exists_word_over_ne_iff (α : Fin s → ZMod 2) (i : Fin s) :
    (∃ r : Fin (2 * s), G.word r = i ∧ (G.diagram α).over r ≠ G.baseDiagram.over r) ↔ α i = 1 := by
  refine ⟨fun ⟨r, hr, hover⟩ ↦ ?_, fun hα ↦ ⟨G.firstOcc i, G.word_firstOcc i, ?_⟩⟩
  · rw [diagram_def, BasedOrientedGaussCode.over_switchCrossings, baseDiagram_visit, hr] at hover
    by_cases hα : α i = 1; exacts [hα, by simp [hα] at hover]
  · rw [diagram_over_firstOcc, baseDiagram_over_firstOcc, decide_eq_true hα]; decide

/-- Computable bijection $\alpha \mapsto D_\alpha$ between $(\mathbb{Z}/2\mathbb{Z})^s$ and
`G.Diagram`. -/
def stateEquivDiagram : (Fin s → ZMod 2) ≃ G.Diagram where
  toFun α := ⟨G.diagram α, G.diagram_hasShadow α⟩
  invFun D := fun i ↦
    if ∃ r : Fin (2 * s), G.word r = i ∧ D.val.over r ≠ G.baseDiagram.over r then 1 else 0
  left_inv α := funext fun i ↦ by
    dsimp only; rw [if_congr (G.exists_word_over_ne_iff α i) rfl rfl]
    rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]
  right_inv := by
    rintro ⟨D, α, rfl⟩; apply Subtype.ext; dsimp only
    refine congrArg G.diagram (funext fun i ↦ ?_)
    rw [if_congr (G.exists_word_over_ne_iff α i) rfl rfl]
    rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

/-- Finite-type instance on `G.Diagram` transported computably along `G.stateEquivDiagram`. -/
instance instFintypeDiagram : Fintype G.Diagram := Fintype.ofEquiv _ G.stateEquivDiagram

@[simp, grind =] theorem coe_stateEquivDiagram (α : Fin s → ZMod 2) :
    (G.stateEquivDiagram α).val = G.diagram α := by rfl
@[simp, grind =] theorem stateEquivDiagram_symm_diagram (α : Fin s → ZMod 2)
    (h : HasShadow (G.diagram α) G) : G.stateEquivDiagram.symm ⟨G.diagram α, h⟩ = α :=
  G.stateEquivDiagram.symm_apply_apply α
@[simp] theorem diagram_stateEquivDiagram_symm (D : G.Diagram) :
    G.diagram (G.stateEquivDiagram.symm D) = D.val :=
  congrArg Subtype.val (G.stateEquivDiagram.apply_symm_apply D)
@[simp] theorem stateEquivDiagram_symm_apply (D : G.Diagram) (i : Fin s) :
    G.stateEquivDiagram.symm D i = if D.val.over (G.firstOcc i) then 1 else 0 := by
  obtain ⟨α, hα⟩ := D.prop; have hD : D = G.stateEquivDiagram α := Subtype.ext hα
  rw [hD, Equiv.symm_apply_apply, coe_stateEquivDiagram, diagram_over_firstOcc]
  rcases zmod2_eq_zero_or_one (α i) with h | h <;> simp [h]

end DiagramType
end KnotShadow
end Papers.arxiv_2608_07319
