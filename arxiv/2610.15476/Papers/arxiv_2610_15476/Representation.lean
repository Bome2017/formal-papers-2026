module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Chen, Fengkui Ju, Thomas Ågotnes,
   "Representation Theorems for Actual Powers over Two-Agent General Concurrent Game Frames",
   arXiv:2610.15476, https://arxiv.org/abs/2610.15476, DOI: https://doi.org/10.4204/EPTCS.454.6.
   Original paper copyright (c) 2026 Z. Chen, F. Ju & T. Ågotnes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2610_15476.Defs

/-!
# Representation Theorems for Actual Powers over General Concurrent Game Frames

This module formalizes under standard Lean axioms the main representation results of
`arXiv:2610.15476` across all eight general concurrent game frame classes in `FrameClass`:

1. **Actual Havingness Theorem** (`actual_havingness`, `actual_havingness_of_exists`): proved at
   full universe polymorphism for arbitrary agent, state, and action types without any cardinality
   restriction on `AG`. Every actual neighborhood frame that $\mathrm{AC}$-represents a general
   concurrent game `X`-frame is an $\mathrm{AC}$-representative actual neighborhood `X`-frame.
2. **Actual Enoughness Theorem** (`actual_enoughness_two_agents`, `actual_enoughness`,
   `actual_enoughness_fintype`): over any two-agent set `AG`, every $\mathrm{AC}$-representative
   actual neighborhood `X`-frame $\mathrm{AC}$-represents a general concurrent game `X`-frame
   constructed via a three-level cyclic local game (`Fin 3`) glued across states via state-tagged
   actions in `Type v`.
3. **Class-Level Representation Theorems** (`gcgf_isACRepresentedByClass`,
   `gcgf_isACRepresentedByClass_two_agents`, `gcgf_isACRepresentedByClass_fintype`): combining
   actual havingness and actual enoughness yields `IsACRepresentedByClass` between each of the
   eight classes of two-agent general concurrent game frames and the corresponding class of
   $\mathrm{AC}$-representative actual neighborhood frames.

## Main declarations

* `Papers.arxiv_2610_15476.actual_havingness_isACRepresentative`,
  `actual_havingness_isACSerial`, `actual_havingness_isACIndependent`,
  `actual_havingness_isACDeterministic`, `actual_havingness`, `actual_havingness_of_exists`.
* `Papers.arxiv_2610_15476.actual_enoughness_two_agents`, `actual_enoughness`,
  `actual_enoughness_fintype`.
* `Papers.arxiv_2610_15476.gcgf_isACRepresentedByClass_two_agents`,
  `gcgf_isACRepresentedByClass`, `gcgf_isACRepresentedByClass_fintype`.

## Source correspondence

Formalizes Subsection 4.2 and the headline
class-representation result (Abstract, Section 1, Subsection 2.4, Section 4, and Section 5
`\label{section: Concluding remarks}`) of `arXiv:2610.15476`:
* Theorem 4.7 (Actual havingness theorem): `actual_havingness_isACRepresentative`,
  `actual_havingness_isACSerial`, `actual_havingness_isACIndependent`,
  `actual_havingness_isACDeterministic`, `actual_havingness`, `actual_havingness_of_exists`.
* Theorem 4.8 (`\label{thm:actual-enoughness}`, Actual enoughness theorem):
  `actual_enoughness_two_agents`, `actual_enoughness`, `actual_enoughness_fintype`.
* Class-level representation theorem across all `X ∈ ES` (Abstract, Section 1, Subsection 2.4,
  Section 5): `gcgf_isACRepresentedByClass_two_agents`, `gcgf_isACRepresentedByClass`,
  `gcgf_isACRepresentedByClass_fintype`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15476

universe u v w

/-! ### Actual havingness theorem -/

section ActualHavingness

private lemma actual_havingness_hasEmptyCoalitionTriviality
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hRep : G.IsACRepresentedBy NF) :
    NF.HasEmptyCoalitionTriviality := by
  rw [ActualNeighborhoodFrame.hasEmptyCoalitionTriviality_iff]
  rintro s ⟨X₀, hX₀⟩
  rcases hRep.mem_nbhd_iff.mp hX₀ with ⟨σ₀, hσ₀, _⟩
  have hAvEmpty : emptyJointAction AC ∈ G.av ∅ s := by
    rwa [eq_emptyJointAction σ₀] at hσ₀
  refine ⟨G.out ∅ s (emptyJointAction AC), Set.ext fun Y ↦ ?_⟩
  rw [hRep.mem_nbhd_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hY ↦ ⟨emptyJointAction AC, hAvEmpty, hY.symm⟩⟩
  rintro ⟨σ, _, rfl⟩
  rw [eq_emptyJointAction σ]

private lemma actual_havingness_isLive
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsGCGF) (hRep : G.IsACRepresentedBy NF) :
    NF.IsLive := by
  rw [ActualNeighborhoodFrame.isLive_iff]
  intro s C hEmpty
  rcases hRep.mem_nbhd_iff.mp hEmpty with ⟨σ, hσ, hout⟩
  obtain ⟨t, ht⟩ := hG.satisfiesODA.out_nonempty_of_mem_av hσ
  rw [hout] at ht
  exact Set.notMem_empty t ht

private lemma actual_havingness_hasPowerInclusion
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsGCGF) (hRep : G.IsACRepresentedBy NF) :
    NF.HasPowerInclusion := by
  rw [ActualNeighborhoodFrame.hasPowerInclusion_iff]
  intro s C D hCD X hX
  rcases hRep.mem_nbhd_iff.mp hX with ⟨σD, hσD, rfl⟩
  refine ⟨G.out C s (restrictJointAction hCD σD), ?_, hG.out_mono hCD rfl⟩
  exact hRep.mem_nbhd_iff.mpr
    ⟨restrictJointAction hCD σD, hG.restrictJointAction_mem_av hCD hσD, rfl⟩

private lemma actual_havingness_hasPowerDecomposition
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsGCGF) (hRep : G.IsACRepresentedBy NF) :
    NF.HasPowerDecomposition := by
  rw [ActualNeighborhoodFrame.hasPowerDecomposition_iff]
  intro s C D hCD X hX
  rcases hRep.mem_nbhd_iff.mp hX with ⟨σC, _, rfl⟩
  let Θ : Set (JointAction (Set.univ : Set AG) AC) :=
    {σ ∈ G.av Set.univ s | restrictJointAction (Set.subset_univ C) σ = σC}
  let Δ : Set (Set ST) :=
    {Y | ∃ σ ∈ Θ, G.out D s (restrictJointAction (Set.subset_univ D) σ) = Y}
  refine ⟨Δ, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro Y ⟨σ, ⟨hσav, _⟩, rfl⟩
    exact hRep.mem_nbhd_iff.mpr
      ⟨restrictJointAction (Set.subset_univ D) σ,
        hG.restrictJointAction_mem_av (Set.subset_univ D) hσav, rfl⟩
  · intro u hu
    rcases hG.mem_out_iff_av_univ.mp hu with ⟨σ, hσav, hresC, huσ⟩
    exact Set.mem_sUnion_of_mem (hG.out_mono (Set.subset_univ D) rfl huσ)
      ⟨σ, ⟨hσav, hresC⟩, rfl⟩
  · refine Set.sUnion_subset ?_
    rintro Y ⟨σ, ⟨_, hresC⟩, rfl⟩ u hu
    rcases hG.satisfiesGCI.mem_out_iff.mp hu with ⟨τ, hresD, huτ⟩
    refine hG.satisfiesGCI.mem_out_iff.mpr ⟨τ, ?_, huτ⟩
    calc
      restrictJointAction (Set.subset_univ C) τ
        = restrictJointAction hCD (restrictJointAction (Set.subset_univ D) τ) :=
          (restrictJointAction_restrictJointAction hCD (Set.subset_univ D) τ).symm
      _ = restrictJointAction hCD (restrictJointAction (Set.subset_univ D) σ) := by rw [hresD]
      _ = restrictJointAction (Set.subset_univ C) σ :=
          restrictJointAction_restrictJointAction hCD (Set.subset_univ D) σ
      _ = σC := hresC

/-- Every actual neighborhood frame that $\mathrm{AC}$-represents a general concurrent game frame
satisfies the four $\mathrm{AC}$-representativeness conditions (empty-coalition triviality,
liveness, actual power inclusion, and actual power decomposition). -/
theorem actual_havingness_isACRepresentative
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsGCGF) (hRep : G.IsACRepresentedBy NF) :
    NF.IsACRepresentative :=
  (ActualNeighborhoodFrame.isACRepresentative_iff NF).mpr
    ⟨actual_havingness_hasEmptyCoalitionTriviality hRep,
      actual_havingness_isLive hG hRep,
      actual_havingness_hasPowerInclusion hG hRep,
      actual_havingness_hasPowerDecomposition hG hRep⟩

/-- Every actual neighborhood frame that $\mathrm{AC}$-represents a serial action frame is
$\mathrm{AC}$-serial. -/
theorem actual_havingness_isACSerial
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hSer : G.IsSerial) (hRep : G.IsACRepresentedBy NF) :
    NF.IsACSerial := by
  rw [ActualNeighborhoodFrame.isACSerial_iff]
  intro s C
  obtain ⟨σ, hσ⟩ := (ActionFrame.isSerial_iff G).mp hSer C s
  exact ⟨G.out C s σ, hRep.mem_nbhd_iff.mpr ⟨σ, hσ, rfl⟩⟩

/-- Every actual neighborhood frame that $\mathrm{AC}$-represents an independent general concurrent
game frame is $\mathrm{AC}$-independent. -/
theorem actual_havingness_isACIndependent
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsGCGF) (hInd : G.IsIndependent) (hRep : G.IsACRepresentedBy NF) :
    NF.IsACIndependent := by
  rw [ActualNeighborhoodFrame.isACIndependent_iff]
  intro s C D hCD X hX Y hY
  rcases hRep.mem_nbhd_iff.mp hX with ⟨σC, hσC, rfl⟩
  rcases hRep.mem_nbhd_iff.mp hY with ⟨σD, hσD, rfl⟩
  have hσCD : unionJointAction σC σD ∈ G.av (C ∪ D) s :=
    (ActionFrame.isIndependent_iff G).mp hInd s hCD hσC hσD
  refine ⟨G.out (C ∪ D) s (unionJointAction σC σD),
    hRep.mem_nbhd_iff.mpr ⟨unionJointAction σC σD, hσCD, rfl⟩,
    Set.subset_inter ?_ ?_⟩
  · exact hG.out_mono Set.subset_union_left (restrictJointAction_unionJointAction_left σC σD)
  · exact hG.out_mono Set.subset_union_right (restrictJointAction_unionJointAction_right hCD σC σD)

/-- Every actual neighborhood frame that $\mathrm{AC}$-represents a deterministic action frame is
$\mathrm{AC}$-deterministic. -/
theorem actual_havingness_isACDeterministic
    {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hDet : G.IsDeterministic) (hRep : G.IsACRepresentedBy NF) :
    NF.IsACDeterministic := by
  rw [ActualNeighborhoodFrame.isACDeterministic_iff]
  intro s X hX
  rcases hRep.mem_nbhd_iff.mp hX with ⟨σ, hσ, rfl⟩
  exact (ActionFrame.isDeterministic_iff G).mp hDet s hσ

/-- Actual havingness theorem: for any frame-class label `X : FrameClass` and arbitrary agent,
state, and action types, if an actual neighborhood frame `NF` $\mathrm{AC}$-represents a general
concurrent game `X`-frame `G`, then `NF` is an $\mathrm{AC}$-representative actual neighborhood
`X`-frame. -/
theorem actual_havingness {AG : Type u} {ST : Type v} {AC : Type w}
    (X : FrameClass) {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hG : G.IsXFrame X) (hRep : G.IsACRepresentedBy NF) :
    NF.IsACXFrame X := by
  rcases (ActionFrame.isXFrame_iff G X).mp hG with ⟨hGCGF, hS, hI, hD⟩
  exact (ActualNeighborhoodFrame.isACXFrame_iff NF X).mpr
    ⟨actual_havingness_isACRepresentative hGCGF hRep,
      fun hxS ↦ actual_havingness_isACSerial (hS hxS) hRep,
      fun hxI ↦ actual_havingness_isACIndependent hGCGF (hI hxI) hRep,
      fun hxD ↦ actual_havingness_isACDeterministic (hD hxD) hRep⟩

/-- Existential form of the actual havingness theorem: an actual neighborhood frame that
$\mathrm{AC}$-represents some general concurrent game `X`-frame is an $\mathrm{AC}$-representative
actual neighborhood `X`-frame. -/
theorem actual_havingness_of_exists {AG : Type u} {ST : Type v}
    (X : FrameClass) {NF : ActualNeighborhoodFrame AG ST}
    (h : ∃ (AC : Type w) (G : ActionFrame AG ST AC), G.IsXFrame X ∧ G.IsACRepresentedBy NF) :
    NF.IsACXFrame X := by
  rcases h with ⟨_, G, hG, hRep⟩
  exact actual_havingness X hG hRep

end ActualHavingness

/-! ### Actual enoughness theorem over two agents -/

section ActualEnoughness

/-! #### Two-agent coalition exhaustion and cyclic `Fin 3` levels -/

private lemma mem_or_mem_of_pair_eq_univ {AG : Type u} {a b : AG}
    (hAG : ({a, b} : Set AG) = Set.univ) (x : AG) :
    x = a ∨ x = b := by
  have hx : x ∈ ({a, b} : Set AG) := by
    rw [hAG]
    exact Set.mem_univ x
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

private lemma eq_of_subset_pair {AG : Type u} {a b : AG}
    (hAG : ({a, b} : Set AG) = Set.univ) (C : Set AG) :
    C = ∅ ∨ C = {a} ∨ C = {b} ∨ C = Set.univ := by
  classical
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · right; right; right
    ext x
    simp only [Set.mem_univ, iff_true]
    rcases mem_or_mem_of_pair_eq_univ hAG x with rfl | rfl <;> assumption
  · right; left
    ext x
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases mem_or_mem_of_pair_eq_univ hAG x with rfl | rfl
      · rfl
      · exact False.elim (hb hx)
    · rintro rfl
      exact ha
  · right; right; left
    ext x
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases mem_or_mem_of_pair_eq_univ hAG x with rfl | rfl
      · exact False.elim (ha hx)
      · rfl
    · rintro rfl
      exact hb
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases mem_or_mem_of_pair_eq_univ hAG x with rfl | rfl <;> contradiction

private lemma disjoint_cases_of_pair {AG : Type u} {a b : AG}
    (hAG : ({a, b} : Set AG) = Set.univ) {C D : Set AG} (hCD : Disjoint C D) :
    C = ∅ ∨ D = ∅ ∨ (C = {a} ∧ D = {b}) ∨ (C = {b} ∧ D = {a}) := by
  rcases eq_of_subset_pair hAG C with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases eq_of_subset_pair hAG D with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (Set.disjoint_singleton.mp hCD rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact False.elim (Set.disjoint_left.mp hCD (Set.mem_singleton a) (Set.mem_univ a))
  · rcases eq_of_subset_pair hAG D with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact False.elim (Set.disjoint_singleton.mp hCD rfl)
    · exact False.elim (Set.disjoint_left.mp hCD (Set.mem_singleton b) (Set.mem_univ b))
  · exact Or.inr (Or.inl (Set.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ Set.disjoint_left.mp hCD (Set.mem_univ x) hx))

private lemma fin3_succ_ne_pred {n m : Fin 3} (h1 : m = n + 1) (h2 : n = m + 1) : False := by
  have h : n = n + 1 + 1 := by rw [← h1, ← h2]
  match n, h with
  | ⟨0, _⟩, h | ⟨1, _⟩, h | ⟨2, _⟩, h => nomatch h

/-! #### Three-level local actions and state-tagged global game construction -/

private inductive RawLocalAction (ST : Type v) : Type v
  | alpha : Fin 3 → Set ST → Set ST → RawLocalAction ST
  | beta : Fin 3 → Set ST → Set ST → RawLocalAction ST

private abbrev GlobalAction (ST : Type v) : Type v :=
  Option (ST × RawLocalAction ST)

private def IsValidAlpha {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a : AG) (s : ST) (X Z : Set ST) : Prop :=
  X ∈ NF.nbhd {a} s ∧ Z ∈ NF.nbhd Set.univ s ∧ Z ⊆ X

private def IsValidBeta {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (b : AG) (s : ST) (Y Z' : Set ST) : Prop :=
  Y ∈ NF.nbhd {b} s ∧ Z' ∈ NF.nbhd Set.univ s ∧ Z' ⊆ Y

private noncomputable def pairOutcome {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a b : AG) (s : ST) :
    RawLocalAction ST → RawLocalAction ST → Set ST
  | .alpha n X Z, .beta m Y Z' => by
      classical
      exact if IsValidAlpha NF a s X Z ∧ IsValidBeta NF b s Y Z' then
        if m = n + 1 ∧ Z' ⊆ X then Z'
        else if n = m + 1 ∧ Z ⊆ Y then Z
        else if h : ∃ W ∈ NF.nbhd Set.univ s, W ⊆ X ∩ Y then Classical.choose h
        else ∅
      else ∅
  | _, _ => ∅

private noncomputable def globalOutUniv {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a b : AG) (s : ST)
    (σ : JointAction (Set.univ : Set AG) (GlobalAction ST)) : Set ST := by
  classical
  exact if (NF.nbhd ∅ s).Nonempty then
    match σ ⟨a, Set.mem_univ a⟩, σ ⟨b, Set.mem_univ b⟩ with
    | some (sA, actA), some (sB, actB) =>
        if sA = s ∧ sB = s then pairOutcome NF a b s actA actB else ∅
    | _, _ => ∅
  else ∅

private noncomputable def constructedFrame {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a b : AG) :
    ActionFrame AG ST (GlobalAction ST) :=
  ActionFrame.ofGrandOutcome (globalOutUniv NF a b)

private lemma constructedFrame_isGCGF {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a b : AG) :
    (constructedFrame NF a b).IsGCGF :=
  ActionFrame.isGCGF_ofGrandOutcome (globalOutUniv NF a b)

@[simp]
private lemma constructedFrame_out_univ {AG : Type u} {ST : Type v}
    (NF : ActualNeighborhoodFrame AG ST) (a b : AG) (s : ST)
    (σ : JointAction (Set.univ : Set AG) (GlobalAction ST)) :
    (constructedFrame NF a b).out Set.univ s σ = globalOutUniv NF a b s σ :=
  ActionFrame.ofGrandOutcome_out_univ (globalOutUniv NF a b) s σ

/-! #### Joint-action builders and restrictions -/

private def singletonJointAction {AG : Type u} {AC : Type w} (c : AG) (gc : AC) :
    JointAction ({c} : Set AG) AC :=
  fun _ ↦ gc

private noncomputable def mkUnivAction {AG : Type u} {AC : Type w} (a : AG) (ga gb : AC) :
    JointAction (Set.univ : Set AG) AC :=
  fun x ↦ by
    classical
    exact if x.1 = a then ga else gb

@[simp]
private lemma mkUnivAction_apply_left {AG : Type u} {AC : Type w} (a : AG) (ga gb : AC)
    (ha : a ∈ (Set.univ : Set AG)) :
    mkUnivAction a ga gb ⟨a, ha⟩ = ga := by
  simp [mkUnivAction]

private lemma mkUnivAction_apply_right {AG : Type u} {AC : Type w} {a b : AG} (hab : a ≠ b)
    (ga gb : AC) (hb : b ∈ (Set.univ : Set AG)) :
    mkUnivAction a ga gb ⟨b, hb⟩ = gb := by
  simp [mkUnivAction, hab.symm]

private lemma restrictJointAction_mkUnivAction_eq_left {AG : Type u} {AC : Type w} (a : AG)
    (σa : JointAction ({a} : Set AG) AC) (gb : AC) :
    restrictJointAction (Set.subset_univ {a})
        (mkUnivAction a (σa ⟨a, Set.mem_singleton a⟩) gb) = σa := by
  ext ⟨x, hx⟩
  rcases (Set.mem_singleton_iff.mp hx).symm with rfl
  simp

private lemma restrictJointAction_mkUnivAction_eq_right {AG : Type u} {AC : Type w} {a b : AG}
    (hab : a ≠ b) (ga : AC) (σb : JointAction ({b} : Set AG) AC) :
    restrictJointAction (Set.subset_univ {b})
        (mkUnivAction a ga (σb ⟨b, Set.mem_singleton b⟩)) = σb := by
  ext ⟨x, hx⟩
  rcases (Set.mem_singleton_iff.mp hx).symm with rfl
  simp [mkUnivAction_apply_right hab]

private lemma restrictJointAction_mkUnivAction_union_ab {AG : Type u} {AC : Type w} {a b : AG}
    (hab : a ≠ b) (σa : JointAction ({a} : Set AG) AC) (σb : JointAction ({b} : Set AG) AC) :
    restrictJointAction (Set.subset_univ ({a} ∪ {b}))
        (mkUnivAction a (σa ⟨a, Set.mem_singleton a⟩) (σb ⟨b, Set.mem_singleton b⟩)) =
      unionJointAction σa σb := by
  have hDisj : Disjoint ({a} : Set AG) {b} := Set.disjoint_singleton.mpr hab
  ext ⟨x, hx⟩
  simp only [restrictJointAction_apply]
  have hx' : x ∈ ({a} : Set AG) ∨ x ∈ ({b} : Set AG) := hx
  rcases hx' with hxa | hxb
  · rcases (Set.mem_singleton_iff.mp hxa).symm with rfl
    rw [mkUnivAction_apply_left, unionJointAction_apply_left σa σb (Set.mem_singleton a)]
  · rcases (Set.mem_singleton_iff.mp hxb).symm with rfl
    rw [mkUnivAction_apply_right hab, unionJointAction_apply_right hDisj (Set.mem_singleton b)]

private lemma restrictJointAction_mkUnivAction_union_ba {AG : Type u} {AC : Type w} {a b : AG}
    (hab : a ≠ b) (σb : JointAction ({b} : Set AG) AC) (σa : JointAction ({a} : Set AG) AC) :
    restrictJointAction (Set.subset_univ ({b} ∪ {a}))
        (mkUnivAction a (σa ⟨a, Set.mem_singleton a⟩) (σb ⟨b, Set.mem_singleton b⟩)) =
      unionJointAction σb σa := by
  have hDisj : Disjoint ({b} : Set AG) {a} := Set.disjoint_singleton.mpr hab.symm
  ext ⟨x, hx⟩
  simp only [restrictJointAction_apply]
  have hx' : x ∈ ({b} : Set AG) ∨ x ∈ ({a} : Set AG) := hx
  rcases hx' with hxb | hxa
  · rcases (Set.mem_singleton_iff.mp hxb).symm with rfl
    rw [mkUnivAction_apply_right hab, unionJointAction_apply_left σb σa (Set.mem_singleton b)]
  · rcases (Set.mem_singleton_iff.mp hxa).symm with rfl
    rw [mkUnivAction_apply_left, unionJointAction_apply_right hDisj (Set.mem_singleton a)]

/-! #### Safety and evaluation of `pairOutcome` and `globalOutUniv` -/

private lemma pairOutcome_alpha_beta_of_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {n m : Fin 3} {X Z Y Z' : Set ST}
    (hne : (pairOutcome NF a b s (.alpha n X Z) (.beta m Y Z')).Nonempty) :
    IsValidAlpha NF a s X Z ∧ IsValidBeta NF b s Y Z' ∧
      pairOutcome NF a b s (.alpha n X Z) (.beta m Y Z') ∈ NF.nbhd Set.univ s ∧
      pairOutcome NF a b s (.alpha n X Z) (.beta m Y Z') ⊆ X ∩ Y := by
  dsimp only [pairOutcome] at hne ⊢
  split_ifs at hne ⊢ with hValid h1 h2 h3
  · exact ⟨hValid.1, hValid.2, hValid.2.2.1, Set.subset_inter h1.2 hValid.2.2.2⟩
  · exact ⟨hValid.1, hValid.2, hValid.1.2.1, Set.subset_inter hValid.1.2.2 h2.2⟩
  · exact ⟨hValid.1, hValid.2, (Classical.choose_spec h3).1, (Classical.choose_spec h3).2⟩
  · exact False.elim (Set.not_nonempty_empty hne)
  · exact False.elim (Set.not_nonempty_empty hne)

private lemma pairOutcome_of_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {actA actB : RawLocalAction ST}
    (hne : (pairOutcome NF a b s actA actB).Nonempty) :
    ∃ (n m : Fin 3) (X Z Y Z' : Set ST),
      actA = .alpha n X Z ∧ actB = .beta m Y Z' ∧
        IsValidAlpha NF a s X Z ∧ IsValidBeta NF b s Y Z' ∧
        pairOutcome NF a b s actA actB ∈ NF.nbhd Set.univ s ∧
        pairOutcome NF a b s actA actB ⊆ X ∩ Y := by
  cases actA with
  | alpha n X Z =>
    cases actB with
    | alpha _ _ _ =>
      simp only [pairOutcome] at hne
      exact False.elim (Set.not_nonempty_empty hne)
    | beta m Y Z' =>
      obtain ⟨hA, hB, hMem, hSub⟩ := pairOutcome_alpha_beta_of_nonempty hne
      exact ⟨n, m, X, Z, Y, Z', rfl, rfl, hA, hB, hMem, hSub⟩
  | beta _ _ _ =>
    cases actB <;> {
      simp only [pairOutcome] at hne
      exact False.elim (Set.not_nonempty_empty hne)
    }

private lemma pairOutcome_step2_alpha {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {n : Fin 3} {X Z Y Z' : Set ST}
    (hA : IsValidAlpha NF a s X Z) (hB : IsValidBeta NF b s Y Z') (hZ'X : Z' ⊆ X) :
    pairOutcome NF a b s (.alpha n X Z) (.beta (n + 1) Y Z') = Z' := by
  simp [pairOutcome, hA, hB, hZ'X]

private lemma pairOutcome_step2_beta {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {m : Fin 3} {X Z Y Z' : Set ST}
    (hA : IsValidAlpha NF a s X Z) (hB : IsValidBeta NF b s Y Z') (hZY : Z ⊆ Y) :
    pairOutcome NF a b s (.alpha (m + 1) X Z) (.beta m Y Z') = Z := by
  dsimp only [pairOutcome]
  split_ifs with hValid h1 h2
  · exact False.elim (fin3_succ_ne_pred rfl h1.1)
  · rfl
  · exact False.elim (h2 ⟨rfl, hZY⟩)
  · exact False.elim (h2 ⟨rfl, hZY⟩)
  · exact False.elim (hValid ⟨hA, hB⟩)

private lemma pairOutcome_nonempty_of_exists_subset_inter {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hLive : NF.IsLive) {a b : AG} {s : ST}
    {n m : Fin 3} {X Z Y Z' : Set ST}
    (hA : IsValidAlpha NF a s X Z) (hB : IsValidBeta NF b s Y Z')
    (hW : ∃ W ∈ NF.nbhd Set.univ s, W ⊆ X ∩ Y) :
    (pairOutcome NF a b s (.alpha n X Z) (.beta m Y Z')).Nonempty := by
  dsimp only [pairOutcome]
  split_ifs with hValid
  · exact hLive.nonempty_of_mem hB.2.1
  · exact hLive.nonempty_of_mem hA.2.1
  · exact hLive.nonempty_of_mem (Classical.choose_spec hW).1
  · exact False.elim (hValid ⟨hA, hB⟩)

private lemma globalOutUniv_mkUnivAction {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} (hab : a ≠ b) {s : ST}
    (hs : (NF.nbhd ∅ s).Nonempty) (actA actB : RawLocalAction ST) :
    globalOutUniv NF a b s (mkUnivAction a (some (s, actA)) (some (s, actB))) =
      pairOutcome NF a b s actA actB := by
  simp [globalOutUniv, hs, mkUnivAction_apply_left, mkUnivAction_apply_right hab]

private lemma globalOutUniv_of_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {σ : JointAction (Set.univ : Set AG) (GlobalAction ST)}
    (hne : (globalOutUniv NF a b s σ).Nonempty) :
    (NF.nbhd ∅ s).Nonempty ∧
      ∃ (n m : Fin 3) (X Z Y Z' : Set ST),
        σ ⟨a, Set.mem_univ a⟩ = some (s, .alpha n X Z) ∧
        σ ⟨b, Set.mem_univ b⟩ = some (s, .beta m Y Z') ∧
        IsValidAlpha NF a s X Z ∧ IsValidBeta NF b s Y Z' ∧
        globalOutUniv NF a b s σ ∈ NF.nbhd Set.univ s ∧
        globalOutUniv NF a b s σ ⊆ X ∩ Y := by
  unfold globalOutUniv at hne ⊢
  split_ifs at hne ⊢ with hs
  · generalize hσa : σ ⟨a, Set.mem_univ a⟩ = ga at hne ⊢
    generalize hσb : σ ⟨b, Set.mem_univ b⟩ = gb at hne ⊢
    cases ga with
    | none =>
      exact False.elim (Set.not_nonempty_empty hne)
    | some pa =>
      rcases pa with ⟨sA, actA⟩
      cases gb with
      | none =>
        exact False.elim (Set.not_nonempty_empty hne)
      | some pb =>
        rcases pb with ⟨sB, actB⟩
        simp only at hne ⊢
        split_ifs at hne ⊢ with hsAB
        · rcases hsAB with ⟨rfl, rfl⟩
          obtain ⟨n, m, X, Z, Y, Z', rfl, rfl, hA, hB, hMem, hSub⟩ :=
            pairOutcome_of_nonempty hne
          exact ⟨hs, n, m, X, Z, Y, Z', rfl, rfl, hA, hB, hMem, hSub⟩
        · exact False.elim (Set.not_nonempty_empty hne)
  · exact False.elim (Set.not_nonempty_empty hne)

/-! #### Coalition outcome and $\mathrm{AC}$-representation lemmas for `constructedFrame` -/

private lemma constructedFrame_actualEff_of_not_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative) (a b : AG)
    {s : ST} (hs : ¬ (NF.nbhd ∅ s).Nonempty) (C : Set AG) :
    (constructedFrame NF a b).actualEff C s = NF.nbhd C s := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  have hNbhdEmpty : NF.nbhd C s = ∅ :=
    (hRep.nbhd_eq_empty_iff s C).mpr (Set.not_nonempty_iff_eq_empty.mp hs)
  rw [hNbhdEmpty]
  ext W
  simp only [ActionFrame.mem_actualEff_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨σC, hσC, _⟩
  obtain ⟨t, ht⟩ := hG.satisfiesODA.out_nonempty_of_mem_av hσC
  rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, _, htUniv⟩
  rw [constructedFrame_out_univ] at htUniv
  exact hs (globalOutUniv_of_nonempty ⟨t, htUniv⟩).1

private lemma exists_univ_out_eq_of_mem_nbhd_univ {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty)
    {Z : Set ST} (hZ : Z ∈ NF.nbhd Set.univ s) :
    ∃ σ ∈ (constructedFrame NF a b).av Set.univ s,
      (constructedFrame NF a b).out Set.univ s σ = Z := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  obtain ⟨X, hX, hZX⟩ := hRep.hasPowerInclusion s (Set.subset_univ {a}) Z hZ
  obtain ⟨Y, hY, hZY⟩ := hRep.hasPowerInclusion s (Set.subset_univ {b}) Z hZ
  have hA : IsValidAlpha NF a s X Z := ⟨hX, hZ, hZX⟩
  have hB : IsValidBeta NF b s Y Z := ⟨hY, hZ, hZY⟩
  let σ := mkUnivAction a
    (some (s, RawLocalAction.alpha 0 X Z))
    (some (s, RawLocalAction.beta ((0 : Fin 3) + 1) Y Z))
  have hout : (constructedFrame NF a b).out Set.univ s σ = Z := by
    rw [constructedFrame_out_univ, globalOutUniv_mkUnivAction hab hs,
      pairOutcome_step2_alpha hA hB hZX]
  refine ⟨σ, hG.satisfiesODA.mem_av_iff.mpr ?_, hout⟩
  rw [hout]
  exact hRep.isLive.nonempty_of_mem hZ

private lemma constructedFrame_actualEff_univ {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty) :
    (constructedFrame NF a b).actualEff Set.univ s = NF.nbhd Set.univ s := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  ext W
  rw [ActionFrame.mem_actualEff_iff]
  refine ⟨?_, fun hW ↦ exists_univ_out_eq_of_mem_nbhd_univ hRep hab hs hW⟩
  rintro ⟨σ, hσ, rfl⟩
  have hne := hG.satisfiesODA.out_nonempty_of_mem_av hσ
  rw [constructedFrame_out_univ] at hne ⊢
  rcases globalOutUniv_of_nonempty hne with ⟨_, _, _, _, _, _, _, _, _, _, _, hMem, _⟩
  exact hMem

private lemma constructedFrame_actualEff_empty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty) :
    (constructedFrame NF a b).actualEff ∅ s = NF.nbhd ∅ s := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  rw [hRep.nbhd_empty_eq_singleton_sUnion_univ hs]
  have houtEmpty :
      (constructedFrame NF a b).out ∅ s (emptyJointAction (GlobalAction ST)) =
        ⋃₀ NF.nbhd Set.univ s := by
    ext t
    rw [hG.mem_out_iff_av_univ, Set.mem_sUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨σ, hσ, _, ht⟩
      refine ⟨(constructedFrame NF a b).out Set.univ s σ, ?_, ht⟩
      rw [← constructedFrame_actualEff_univ hRep hab hs]
      exact ActionFrame.out_mem_actualEff hσ
    · rintro ⟨Z, hZ, ht⟩
      obtain ⟨σ, hσ, hout⟩ := exists_univ_out_eq_of_mem_nbhd_univ hRep hab hs hZ
      exact ⟨σ, hσ, eq_emptyJointAction _, hout ▸ ht⟩
  have hAvEmpty : emptyJointAction (GlobalAction ST) ∈ (constructedFrame NF a b).av ∅ s := by
    rw [hG.satisfiesODA.mem_av_iff, houtEmpty]
    obtain ⟨Z₀, hZ₀⟩ := (hRep.nbhd_nonempty_iff s Set.univ).mpr hs
    obtain ⟨t₀, ht₀⟩ := hRep.isLive.nonempty_of_mem hZ₀
    exact ⟨t₀, Set.mem_sUnion_of_mem ht₀ hZ₀⟩
  ext W
  rw [ActionFrame.mem_actualEff_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hW ↦ ⟨emptyJointAction (GlobalAction ST), hAvEmpty, hW ▸ houtEmpty⟩⟩
  rintro ⟨σ₀, _, rfl⟩
  rw [eq_emptyJointAction σ₀, houtEmpty]

private lemma constructedFrame_out_singleton_left_valid {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty)
    {σa : JointAction ({a} : Set AG) (GlobalAction ST)}
    {n : Fin 3} {X Z : Set ST}
    (hσa : σa ⟨a, Set.mem_singleton a⟩ = some (s, .alpha n X Z))
    (hA : IsValidAlpha NF a s X Z) :
    (constructedFrame NF a b).out {a} s σa = X := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  apply Set.Subset.antisymm
  · intro t ht
    rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hres, htUniv⟩
    rw [constructedFrame_out_univ] at htUniv
    have hσAtA : σ ⟨a, Set.mem_univ a⟩ = some (s, .alpha n X Z) := by
      have h1 := congrFun hres ⟨a, Set.mem_singleton a⟩
      simpa only [restrictJointAction_apply, hσa] using h1
    rcases globalOutUniv_of_nonempty ⟨t, htUniv⟩ with
      ⟨_, n₁, _, X₁, Z₁, Y₁, _, hEqA, _, _, _, _, hSub⟩
    rw [hσAtA] at hEqA
    injection hEqA with hPairEq
    injection hPairEq with _ hActEq
    cases hActEq
    exact (hSub htUniv).1
  · rw [← hRep.sUnion_subsets_eq (Set.subset_univ {a}) hA.1]
    refine Set.sUnion_subset ?_
    rintro Z' ⟨hZ'Univ, hZ'X⟩ t ht
    obtain ⟨Y, hY, hZ'Y⟩ := hRep.hasPowerInclusion s (Set.subset_univ {b}) Z' hZ'Univ
    have hB : IsValidBeta NF b s Y Z' := ⟨hY, hZ'Univ, hZ'Y⟩
    let σ := mkUnivAction a (σa ⟨a, Set.mem_singleton a⟩) (some (s, .beta (n + 1) Y Z'))
    refine hG.satisfiesGCI.mem_out_iff.mpr ⟨σ,
      restrictJointAction_mkUnivAction_eq_left a σa _, ?_⟩
    rw [constructedFrame_out_univ]
    change t ∈ globalOutUniv NF a b s
      (mkUnivAction a (σa ⟨a, Set.mem_singleton a⟩) (some (s, .beta (n + 1) Y Z')))
    rw [hσa, globalOutUniv_mkUnivAction hab hs, pairOutcome_step2_alpha hA hB hZ'X]
    exact ht

private lemma constructedFrame_out_singleton_left_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {σa : JointAction ({a} : Set AG) (GlobalAction ST)}
    (hne : ((constructedFrame NF a b).out {a} s σa).Nonempty) :
    (NF.nbhd ∅ s).Nonempty ∧
      ∃ (n : Fin 3) (X Z : Set ST),
        σa ⟨a, Set.mem_singleton a⟩ = some (s, .alpha n X Z) ∧
        IsValidAlpha NF a s X Z := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  obtain ⟨t, ht⟩ := hne
  rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hres, htUniv⟩
  rw [constructedFrame_out_univ] at htUniv
  rcases globalOutUniv_of_nonempty ⟨t, htUniv⟩ with
    ⟨hs, n, _, X, Z, _, _, hEqA, _, hA, _, _, _⟩
  have hσaEq : σa ⟨a, Set.mem_singleton a⟩ = σ ⟨a, Set.mem_univ a⟩ := by
    have h1 := congrFun hres ⟨a, Set.mem_singleton a⟩
    exact h1.symm
  exact ⟨hs, n, X, Z, hσaEq.trans hEqA, hA⟩

private lemma constructedFrame_actualEff_singleton_left {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty) :
    (constructedFrame NF a b).actualEff {a} s = NF.nbhd {a} s := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  ext X
  rw [ActionFrame.mem_actualEff_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨σa, hσa, rfl⟩
    obtain ⟨_, n, X₁, Z₁, hEqA, hA⟩ :=
      constructedFrame_out_singleton_left_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσa)
    rw [constructedFrame_out_singleton_left_valid hRep hab hs hEqA hA]
    exact hA.1
  · intro hX
    obtain ⟨t, htX⟩ := hRep.isLive.nonempty_of_mem hX
    have htUnion : t ∈ ⋃₀ {Z ∈ NF.nbhd Set.univ s | Z ⊆ X} := by
      rwa [hRep.sUnion_subsets_eq (Set.subset_univ {a}) hX]
    rcases Set.mem_sUnion.mp htUnion with ⟨Z, ⟨hZUniv, hZX⟩, _⟩
    have hA : IsValidAlpha NF a s X Z := ⟨hX, hZUniv, hZX⟩
    let σa := singletonJointAction a (some (s, RawLocalAction.alpha 0 X Z))
    have hout : (constructedFrame NF a b).out {a} s σa = X :=
      constructedFrame_out_singleton_left_valid hRep hab hs rfl hA
    exact ⟨σa, hG.satisfiesODA.mem_av_iff.mpr (hout ▸ ⟨t, htX⟩), hout⟩

private lemma constructedFrame_out_singleton_right_valid {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty)
    {σb : JointAction ({b} : Set AG) (GlobalAction ST)}
    {m : Fin 3} {Y Z' : Set ST}
    (hσb : σb ⟨b, Set.mem_singleton b⟩ = some (s, .beta m Y Z'))
    (hB : IsValidBeta NF b s Y Z') :
    (constructedFrame NF a b).out {b} s σb = Y := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  apply Set.Subset.antisymm
  · intro t ht
    rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hres, htUniv⟩
    rw [constructedFrame_out_univ] at htUniv
    have hσAtB : σ ⟨b, Set.mem_univ b⟩ = some (s, .beta m Y Z') := by
      have h1 := congrFun hres ⟨b, Set.mem_singleton b⟩
      simpa only [restrictJointAction_apply, hσb] using h1
    rcases globalOutUniv_of_nonempty ⟨t, htUniv⟩ with
      ⟨_, _, m₁, X₁, _, Y₁, Z'₁, _, hEqB, _, _, _, hSub⟩
    rw [hσAtB] at hEqB
    injection hEqB with hPairEq
    injection hPairEq with _ hActEq
    cases hActEq
    exact (hSub htUniv).2
  · rw [← hRep.sUnion_subsets_eq (Set.subset_univ {b}) hB.1]
    refine Set.sUnion_subset ?_
    rintro Z ⟨hZUniv, hZY⟩ t ht
    obtain ⟨X, hX, hZX⟩ := hRep.hasPowerInclusion s (Set.subset_univ {a}) Z hZUniv
    have hA : IsValidAlpha NF a s X Z := ⟨hX, hZUniv, hZX⟩
    let σ := mkUnivAction a (some (s, .alpha (m + 1) X Z)) (σb ⟨b, Set.mem_singleton b⟩)
    refine hG.satisfiesGCI.mem_out_iff.mpr ⟨σ,
      restrictJointAction_mkUnivAction_eq_right hab _ σb, ?_⟩
    rw [constructedFrame_out_univ]
    change t ∈ globalOutUniv NF a b s
      (mkUnivAction a (some (s, .alpha (m + 1) X Z)) (σb ⟨b, Set.mem_singleton b⟩))
    rw [hσb, globalOutUniv_mkUnivAction hab hs, pairOutcome_step2_beta hA hB hZY]
    exact ht

private lemma constructedFrame_out_singleton_right_nonempty {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} {a b : AG} {s : ST}
    {σb : JointAction ({b} : Set AG) (GlobalAction ST)}
    (hne : ((constructedFrame NF a b).out {b} s σb).Nonempty) :
    (NF.nbhd ∅ s).Nonempty ∧
      ∃ (m : Fin 3) (Y Z' : Set ST),
        σb ⟨b, Set.mem_singleton b⟩ = some (s, .beta m Y Z') ∧
        IsValidBeta NF b s Y Z' := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  obtain ⟨t, ht⟩ := hne
  rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hres, htUniv⟩
  rw [constructedFrame_out_univ] at htUniv
  rcases globalOutUniv_of_nonempty ⟨t, htUniv⟩ with
    ⟨hs, _, m, _, _, Y, Z', _, hEqB, _, hB, _, _⟩
  have hσbEq : σb ⟨b, Set.mem_singleton b⟩ = σ ⟨b, Set.mem_univ b⟩ := by
    have h1 := congrFun hres ⟨b, Set.mem_singleton b⟩
    exact h1.symm
  exact ⟨hs, m, Y, Z', hσbEq.trans hEqB, hB⟩

private lemma constructedFrame_actualEff_singleton_right {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty) :
    (constructedFrame NF a b).actualEff {b} s = NF.nbhd {b} s := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  ext Y
  rw [ActionFrame.mem_actualEff_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨σb, hσb, rfl⟩
    obtain ⟨_, m, Y₁, Z'₁, hEqB, hB⟩ :=
      constructedFrame_out_singleton_right_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσb)
    rw [constructedFrame_out_singleton_right_valid hRep hab hs hEqB hB]
    exact hB.1
  · intro hY
    obtain ⟨t, htY⟩ := hRep.isLive.nonempty_of_mem hY
    have htUnion : t ∈ ⋃₀ {Z' ∈ NF.nbhd Set.univ s | Z' ⊆ Y} := by
      rwa [hRep.sUnion_subsets_eq (Set.subset_univ {b}) hY]
    rcases Set.mem_sUnion.mp htUnion with ⟨Z', ⟨hZ'Univ, hZ'Y⟩, _⟩
    have hB : IsValidBeta NF b s Y Z' := ⟨hY, hZ'Univ, hZ'Y⟩
    let σb := singletonJointAction b (some (s, RawLocalAction.beta 0 Y Z'))
    have hout : (constructedFrame NF a b).out {b} s σb = Y :=
      constructedFrame_out_singleton_right_valid hRep hab hs rfl hB
    exact ⟨σb, hG.satisfiesODA.mem_av_iff.mpr (hout ▸ ⟨t, htY⟩), hout⟩

private lemma constructedFrame_isACRepresentedBy {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    {a b : AG} (hab : a ≠ b) (hAG : ({a, b} : Set AG) = Set.univ) :
    (constructedFrame NF a b).IsACRepresentedBy NF := by
  rw [ActionFrame.isACRepresentedBy_iff_forall]
  intro C s
  by_cases hs : (NF.nbhd ∅ s).Nonempty
  · rcases eq_of_subset_pair hAG C with rfl | rfl | rfl | rfl
    · exact constructedFrame_actualEff_empty hRep hab hs
    · exact constructedFrame_actualEff_singleton_left hRep hab hs
    · exact constructedFrame_actualEff_singleton_right hRep hab hs
    · exact constructedFrame_actualEff_univ hRep hab hs
  · exact constructedFrame_actualEff_of_not_nonempty hRep a b hs C

/-! #### Preservation of seriality, determinism, and independence -/

private lemma isSerial_of_isACRepresentedBy {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hRep : G.IsACRepresentedBy NF) (hSer : NF.IsACSerial) :
    G.IsSerial := by
  rw [ActionFrame.isSerial_iff]
  intro C s
  obtain ⟨X, hX⟩ := (ActualNeighborhoodFrame.isACSerial_iff NF).mp hSer s C
  rcases hRep.mem_nbhd_iff.mp hX with ⟨σ, hσ, _⟩
  exact ⟨σ, hσ⟩

private lemma isDeterministic_of_isACRepresentedBy {AG : Type u} {ST : Type v} {AC : Type w}
    {NF : ActualNeighborhoodFrame AG ST} {G : ActionFrame AG ST AC}
    (hRep : G.IsACRepresentedBy NF) (hDet : NF.IsACDeterministic) :
    G.IsDeterministic := by
  rw [ActionFrame.isDeterministic_iff]
  intro s σ hσ
  exact (ActualNeighborhoodFrame.isACDeterministic_iff NF).mp hDet s
    (G.out Set.univ s σ) (hRep.mem_nbhd_iff.mpr ⟨σ, hσ, rfl⟩)

private lemma av_union_empty_left {AG : Type u} {ST : Type v} {AC : Type w}
    {G : ActionFrame AG ST AC} (hG : G.IsGCGF) {s : ST} {D : Set AG}
    (σE : JointAction (∅ : Set AG) AC) {σD : JointAction D AC} (hσD : σD ∈ G.av D s) :
    unionJointAction σE σD ∈ G.av (∅ ∪ D) s := by
  obtain ⟨t, ht⟩ := hG.satisfiesODA.out_nonempty_of_mem_av hσD
  rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hresD, htUniv⟩
  refine hG.satisfiesODA.mem_av_iff.mpr ⟨t, hG.satisfiesGCI.mem_out_iff.mpr ⟨σ, ?_, htUniv⟩⟩
  ext ⟨x, hx⟩
  have hxD : x ∈ D := hx.resolve_left (Set.notMem_empty x)
  rw [restrictJointAction_apply, unionJointAction_apply_right (Set.empty_disjoint D) hxD]
  have h1 := congrFun hresD ⟨x, hxD⟩
  simpa only [restrictJointAction_apply] using h1

private lemma av_union_empty_right {AG : Type u} {ST : Type v} {AC : Type w}
    {G : ActionFrame AG ST AC} (hG : G.IsGCGF) {s : ST} {C : Set AG}
    {σC : JointAction C AC} (hσC : σC ∈ G.av C s) (σE : JointAction (∅ : Set AG) AC) :
    unionJointAction σC σE ∈ G.av (C ∪ ∅) s := by
  obtain ⟨t, ht⟩ := hG.satisfiesODA.out_nonempty_of_mem_av hσC
  rcases hG.satisfiesGCI.mem_out_iff.mp ht with ⟨σ, hresC, htUniv⟩
  refine hG.satisfiesODA.mem_av_iff.mpr ⟨t, hG.satisfiesGCI.mem_out_iff.mpr ⟨σ, ?_, htUniv⟩⟩
  ext ⟨x, hx⟩
  have hxC : x ∈ C := hx.resolve_right (Set.notMem_empty x)
  rw [restrictJointAction_apply, unionJointAction_apply_left σC σE hxC]
  have h1 := congrFun hresC ⟨x, hxC⟩
  simpa only [restrictJointAction_apply] using h1

private lemma constructedFrame_isIndependent {AG : Type u} {ST : Type v}
    {NF : ActualNeighborhoodFrame AG ST} (hRep : NF.IsACRepresentative)
    (hInd : NF.IsACIndependent) {a b : AG} (hab : a ≠ b)
    (hAG : ({a, b} : Set AG) = Set.univ) :
    (constructedFrame NF a b).IsIndependent := by
  have hG : (constructedFrame NF a b).IsGCGF := constructedFrame_isGCGF NF a b
  rw [ActionFrame.isIndependent_iff]
  intro s C D hCD σC hσC σD hσD
  rcases disjoint_cases_of_pair hAG hCD with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact av_union_empty_left hG σC hσD
  · exact av_union_empty_right hG hσC σD
  · obtain ⟨hs, n, X, Z, hEqA, hA⟩ :=
      constructedFrame_out_singleton_left_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσC)
    obtain ⟨_, m, Y, Z', hEqB, hB⟩ :=
      constructedFrame_out_singleton_right_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσD)
    obtain ⟨W, hWUnion, hWSub⟩ :=
      (ActualNeighborhoodFrame.isACIndependent_iff NF).mp hInd s hCD X hA.1 Y hB.1
    rw [Set.singleton_union, hAG] at hWUnion
    obtain ⟨t, ht⟩ :=
      pairOutcome_nonempty_of_exists_subset_inter hRep.isLive hA hB ⟨W, hWUnion, hWSub⟩
    let σ := mkUnivAction a (σC ⟨a, Set.mem_singleton a⟩) (σD ⟨b, Set.mem_singleton b⟩)
    refine hG.satisfiesODA.mem_av_iff.mpr ⟨t, hG.satisfiesGCI.mem_out_iff.mpr
      ⟨σ, restrictJointAction_mkUnivAction_union_ab hab σC σD, ?_⟩⟩
    rw [constructedFrame_out_univ]
    change t ∈ globalOutUniv NF a b s
      (mkUnivAction a (σC ⟨a, Set.mem_singleton a⟩) (σD ⟨b, Set.mem_singleton b⟩))
    rwa [hEqA, hEqB, globalOutUniv_mkUnivAction hab hs]
  · obtain ⟨hs, m, Y, Z', hEqB, hB⟩ :=
      constructedFrame_out_singleton_right_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσC)
    obtain ⟨_, n, X, Z, hEqA, hA⟩ :=
      constructedFrame_out_singleton_left_nonempty (hG.satisfiesODA.out_nonempty_of_mem_av hσD)
    obtain ⟨W, hWUnion, hWSub⟩ :=
      (ActualNeighborhoodFrame.isACIndependent_iff NF).mp hInd s hCD Y hB.1 X hA.1
    rw [Set.union_comm, Set.singleton_union, hAG] at hWUnion
    rw [Set.inter_comm] at hWSub
    obtain ⟨t, ht⟩ :=
      pairOutcome_nonempty_of_exists_subset_inter hRep.isLive hA hB ⟨W, hWUnion, hWSub⟩
    let σ := mkUnivAction a (σD ⟨a, Set.mem_singleton a⟩) (σC ⟨b, Set.mem_singleton b⟩)
    refine hG.satisfiesODA.mem_av_iff.mpr ⟨t, hG.satisfiesGCI.mem_out_iff.mpr
      ⟨σ, restrictJointAction_mkUnivAction_union_ba hab σC σD, ?_⟩⟩
    rw [constructedFrame_out_univ]
    change t ∈ globalOutUniv NF a b s
      (mkUnivAction a (σD ⟨a, Set.mem_singleton a⟩) (σC ⟨b, Set.mem_singleton b⟩))
    rwa [hEqA, hEqB, globalOutUniv_mkUnivAction hab hs]

/-! #### Exported actual enoughness theorems -/

/-- Actual enoughness theorem over an explicit two-agent decomposition `AG = {a, b}` with `a ≠ b`:
for any frame-class label `X : FrameClass`, every $\mathrm{AC}$-representative actual neighborhood
`X`-frame `NF` $\mathrm{AC}$-represents some general concurrent game `X`-frame over a nonempty
action alphabet in the state universe `Type v`. -/
theorem actual_enoughness_two_agents {AG : Type u} {ST : Type v}
    {a b : AG} (hab : a ≠ b) (hAG : ({a, b} : Set AG) = Set.univ)
    (X : FrameClass) (NF : ActualNeighborhoodFrame AG ST) (hNF : NF.IsACXFrame X) :
    ∃ (AC : Type v) (_ : Nonempty AC),
      ∃ G : ActionFrame AG ST AC, G.IsXFrame X ∧ G.IsACRepresentedBy NF := by
  rcases (ActualNeighborhoodFrame.isACXFrame_iff NF X).mp hNF with ⟨hRepNF, hS, hI, hD⟩
  have hRepG : (constructedFrame NF a b).IsACRepresentedBy NF :=
    constructedFrame_isACRepresentedBy hRepNF hab hAG
  refine ⟨GlobalAction ST, ⟨none⟩, constructedFrame NF a b, ?_, hRepG⟩
  exact (ActionFrame.isXFrame_iff (constructedFrame NF a b) X).mpr
    ⟨constructedFrame_isGCGF NF a b,
      fun hxS ↦ isSerial_of_isACRepresentedBy hRepG (hS hxS),
      fun hxI ↦ constructedFrame_isIndependent hRepNF (hI hxI) hab hAG,
      fun hxD ↦ isDeterministic_of_isACRepresentedBy hRepG (hD hxD)⟩

/-- Actual enoughness theorem over any two-agent type (`Nat.card AG = 2`): for every frame-class
label `X : FrameClass`, every $\mathrm{AC}$-representative actual neighborhood `X`-frame
$\mathrm{AC}$-represents some general concurrent game `X`-frame. -/
theorem actual_enoughness {AG : Type u} {ST : Type v}
    (hAG : Nat.card AG = 2) (X : FrameClass)
    (NF : ActualNeighborhoodFrame AG ST) (hNF : NF.IsACXFrame X) :
    ∃ (AC : Type v) (_ : Nonempty AC),
      ∃ G : ActionFrame AG ST AC, G.IsXFrame X ∧ G.IsACRepresentedBy NF := by
  rcases Nat.card_eq_two_iff.mp hAG with ⟨a, b, hab, hUniv⟩
  exact actual_enoughness_two_agents hab hUniv X NF hNF

/-- `Fintype.card` form of the actual enoughness theorem over two agents. -/
theorem actual_enoughness_fintype {AG : Type u} {ST : Type v} [Fintype AG]
    (hAG : Fintype.card AG = 2) (X : FrameClass)
    (NF : ActualNeighborhoodFrame AG ST) (hNF : NF.IsACXFrame X) :
    ∃ (AC : Type v) (_ : Nonempty AC),
      ∃ G : ActionFrame AG ST AC, G.IsXFrame X ∧ G.IsACRepresentedBy NF :=
  actual_enoughness (by rwa [Nat.card_eq_fintype_card]) X NF hNF

end ActualEnoughness

/-! ### Combined class-level representation theorems -/

section ClassRepresentation

/-- Class-level representation theorem for actual powers over an explicit two-agent set
`AG = {a, b}` with `a ≠ b`: for every `X : FrameClass`, the class of general concurrent game
`X`-frames is $\mathrm{AC}$-represented by the class of $\mathrm{AC}$-representative actual
neighborhood `X`-frames. -/
theorem gcgf_isACRepresentedByClass_two_agents {AG : Type u} {a b : AG}
    (hab : a ≠ b) (hAG : ({a, b} : Set AG) = Set.univ) (X : FrameClass) :
    IsACRepresentedByClass.{u, v}
      (fun ST _ AC _ (G : ActionFrame AG ST AC) ↦ G.IsXFrame X)
      (fun ST _ (NF : ActualNeighborhoodFrame AG ST) ↦ NF.IsACXFrame X) :=
  isACRepresentedByClass_of_havingness_and_enoughness
    (fun _ _ _ _ _ _ hG hRep ↦ actual_havingness X hG hRep)
    (fun _ _ NF hNF ↦ actual_enoughness_two_agents hab hAG X NF hNF)

/-- Main class-level representation theorem for actual powers over two agents (`Nat.card AG = 2`):
for every `X : FrameClass`, the class of general concurrent game `X`-frames is
$\mathrm{AC}$-represented by the class of $\mathrm{AC}$-representative actual neighborhood
`X`-frames. -/
theorem gcgf_isACRepresentedByClass {AG : Type u} (hAG : Nat.card AG = 2)
    (X : FrameClass) :
    IsACRepresentedByClass.{u, v}
      (fun ST _ AC _ (G : ActionFrame AG ST AC) ↦ G.IsXFrame X)
      (fun ST _ (NF : ActualNeighborhoodFrame AG ST) ↦ NF.IsACXFrame X) :=
  isACRepresentedByClass_of_havingness_and_enoughness
    (fun _ _ _ _ _ _ hG hRep ↦ actual_havingness X hG hRep)
    (fun _ _ NF hNF ↦ actual_enoughness hAG X NF hNF)

/-- `Fintype.card` form of the class-level representation theorem for actual powers over two
agents. -/
theorem gcgf_isACRepresentedByClass_fintype {AG : Type u} [Fintype AG]
    (hAG : Fintype.card AG = 2) (X : FrameClass) :
    IsACRepresentedByClass.{u, v}
      (fun ST _ AC _ (G : ActionFrame AG ST AC) ↦ G.IsXFrame X)
      (fun ST _ (NF : ActualNeighborhoodFrame AG ST) ↦ NF.IsACXFrame X) :=
  gcgf_isACRepresentedByClass (by rwa [Nat.card_eq_fintype_card]) X

end ClassRepresentation

end Papers.arxiv_2610_15476
