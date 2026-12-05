module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Costa Martins, Tim Willemse,
   "Minimal and Canonical Quotients for Simulation Equivalences", arXiv:2606.21450,
   https://arxiv.org/abs/2606.21450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21450.Saturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-!
# Minimal Quotients (Algorithm 2), Theorem `thm:min`, and Corollary `minquotient`

This module formalizes Algorithm 2 (`MinQuotient`) and its correctness, minimality, and
canonical-ordering theorems from Section 5 of Eduardo Costa Martins and Tim A. C. Willemse,
*"Minimal and Canonical Quotients for Simulation Equivalences"* (`arXiv:2606.21450`):

- Algorithm 2 intermediate stages (`minQuotientL1`..`minQuotientL7`) and `minQuotient`;
- Corollary `cor:desaturate_new` (`cor_desaturate_new`), Lemma `lem:cover`
  (`union_cover_of_minQuotient`), Theorem `thm:min` (`minQuotient_sizeLe`), and Corollary
  `minquotient` (`minQuotient_isMinimal`);
- Deterministic canonical minimal quotients via lexicographically minimal covers
  (`coverLexRank`, `lexMinCover`, `canonicalMinQuotient_isIso`);
- Example `eg:cover1` (`coverExampleLTS`, `coverExample_strict_and_cover`) and non-degenerate
  joint-hypothesis witnesses for Algorithms 1 and 2 (`nonvacuity_algorithms_witness`).
-/

open Cslib Cslib.LTS

namespace Papers.arxiv_2606_21450

public section

universe u v

/-! ### Algorithm 2 (`MinQuotient`), Theorem `thm:min`, and Corollary `minquotient` -/

section MinQuotientAlg

variable {State : Type u} {State' : Type u} {Label : Type v} [HasTau Label]

/-- Step `L₁` of Algorithm 2 (`main.tex:969`): `∀`-quotient of `L`. -/
noncomputable def minQuotientL1 (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (Quotient (simEquivSetoid L.toLTS x)) Label :=
  forallQuotient L x

/-- Step `L₂` of Algorithm 2 (`main.tex:970`): remove covered transitions from `L₁`. -/
noncomputable def minQuotientL2 (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (Quotient (simEquivSetoid L.toLTS x)) Label :=
  removeAllCovered (minQuotientL1 L x) x

/-- Step `L₃` of Algorithm 2 (`main.tex:971`): `τ`-desaturate `L₂`. -/
noncomputable def minQuotientL3 [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (Quotient (simEquivSetoid L.toLTS x)) Label :=
  desaturate (minQuotientL2 L x) x

/-- Step `L₄` of Algorithm 2 (`main.tex:972`): remove covered transitions from `L₃`. -/
noncomputable def minQuotientL4 [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (Quotient (simEquivSetoid L.toLTS x)) Label :=
  removeAllCovered (minQuotientL3 L x) x

/-- State type of `L₅`, `L₆`, `L₇` in Algorithm 2 (`main.tex:973-979`). -/
abbrev MinQuotientState [Finite State] (L : PointedLTS State Label) (x : SimKind) : Type u :=
  {s : Quotient (simEquivSetoid L.toLTS x) //
    (minQuotientL4 L x).toLTS.CanReach (minQuotientL4 L x).init s}

/-- Step `L₅` of Algorithm 2 (`main.tex:973`): remove unreachable states from `L₄`. -/
noncomputable def minQuotientL5 [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (MinQuotientState L x) Label :=
  (minQuotientL4 L x).reachableSubLTS

/-- Minimal cover `X_p` chosen for each state `p` of `L₅` (`main.tex:975`). -/
noncomputable def minCoverChoice [Finite State] (L : PointedLTS State Label) (x : SimKind)
    (p : MinQuotientState L x) :
    Set (MinQuotientState L x × Label × MinQuotientState L x) :=
  (exists_isMinimalCover (L := minQuotientL5 L x) (x := x) (p := p)).choose

theorem minCoverChoice_isMinimalCover [Finite State] (L : PointedLTS State Label) (x : SimKind)
    (p : MinQuotientState L x) :
    IsMinimalCover (minQuotientL5 L x) x p (minCoverChoice L x p) :=
  (exists_isMinimalCover (L := minQuotientL5 L x) (x := x) (p := p)).choose_spec

/-- Step `L₆` of Algorithm 2 (`main.tex:977`): `L₅ ∪ ⋃_p X_p`. -/
noncomputable def minQuotientL6 [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (MinQuotientState L x) Label :=
  saturateWithCovers (minQuotientL5 L x) (minCoverChoice L x)

/-- Step `L₇` of Algorithm 2 (`main.tex:978`): remove covered transitions from `L₆`. -/
noncomputable def minQuotientL7 [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (MinQuotientState L x) Label :=
  removeAllCovered (minQuotientL6 L x) x

/-- Algorithm 2 (`MinQuotient`, `main.tex:964-982`): returns `L₇`. -/
noncomputable def minQuotient [Finite State] (L : PointedLTS State Label) (x : SimKind) :
    PointedLTS (MinQuotientState L x) Label :=
  minQuotientL7 L x

private theorem minQuotientL1_to_L3_props {L : PointedLTS State Label} (hL : L.IsFinite)
    (x : SimKind) :
    let _ := hL.finite_state
    ((minQuotientL1 L x).IsFinite ∧ NoInert (minQuotientL1 L x).toLTS x ∧
      IsQuotient (minQuotientL1 L x).toLTS x) ∧
    ((minQuotientL2 L x).IsFinite ∧ NoInert (minQuotientL2 L x).toLTS x ∧
      IsQuotient (minQuotientL2 L x).toLTS x) ∧
    ((minQuotientL3 L x).IsFinite ∧ NoInert (minQuotientL3 L x).toLTS x ∧
      IsQuotient (minQuotientL3 L x).toLTS x ∧
      IsDesaturated (minQuotientL3 L x).toLTS x) := by
  have := hL.finite_state
  have hfin₁ : (minQuotientL1 L x).IsFinite := forallQuotient_isFinite hL x
  have hni₁ : NoInert (minQuotientL1 L x).toLTS x := forallQuotient_noInert x
  have hq₁ : IsQuotient (minQuotientL1 L x).toLTS x := forallQuotient_isQuotient x
  have hfin₂ : (minQuotientL2 L x).IsFinite := removeAllCovered_isFinite hfin₁ x
  have hni₂ : NoInert (minQuotientL2 L x).toLTS x := removeAllCovered_noInert hfin₁ hni₁ hq₁
  have hq₂ : IsQuotient (minQuotientL2 L x).toLTS x := removeAllCovered_isQuotient hfin₁ hni₁ hq₁
  exact ⟨⟨hfin₁, hni₁, hq₁⟩, ⟨hfin₂, hni₂, hq₂⟩,
    ⟨desaturate_isFinite hfin₂ x, desaturate_noInert hni₂,
      desaturate_isQuotient hni₂ hq₂, desaturate_isDesaturated hni₂⟩⟩

/-- Basic invariants of `minQuotientL1`..`minQuotientL7`: `L₅` is reduced and equivalent to `L`,
and `L₇` is a finite quotient LTS equivalent to `L`. -/
theorem minQuotientL5_isReduced {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    IsReduced (minQuotientL5 L x) x := by
  have := hL.finite_state
  obtain ⟨_, _, hfin₃, hni₃, hq₃, hd₃⟩ := minQuotientL1_to_L3_props hL x
  exact
    { desaturated := hd₃.removeAllCovered.reachableSubLTS
      noCovered := reachableSubLTS_noCovered (removeAllCovered_noCovered hfin₃ hni₃ hq₃)
      allReachable := (minQuotientL4 L x).reachableSubLTS_allReachable
      noInert := reachableSubLTS_noInert (removeAllCovered_noInert hfin₃ hni₃ hq₃)
      isQuotient := reachableSubLTS_isQuotient (removeAllCovered_isQuotient hfin₃ hni₃ hq₃) }

theorem minQuotientL5_ltsEquiv {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    LTSEquiv (minQuotientL5 L x) L x := by
  have := hL.finite_state
  obtain ⟨⟨hfin₁, hni₁, hq₁⟩, _, hfin₃, hni₃, hq₃, _⟩ := minQuotientL1_to_L3_props hL x
  have h54 : LTSEquiv (minQuotientL5 L x) (minQuotientL4 L x) x := reachableSubLTS_ltsEquiv _ x
  have h43 : LTSEquiv (minQuotientL4 L x) (minQuotientL3 L x) x :=
    ltsEquiv_symm (removeAllCovered_ltsEquiv hfin₃ hni₃ hq₃)
  have h32 : LTSEquiv (minQuotientL3 L x) (minQuotientL2 L x) x :=
    ltsEquiv_symm (desaturate_ltsEquiv _ x)
  have h21 : LTSEquiv (minQuotientL2 L x) (minQuotientL1 L x) x :=
    ltsEquiv_symm (removeAllCovered_ltsEquiv hfin₁ hni₁ hq₁)
  have h10 : LTSEquiv (minQuotientL1 L x) L x := ltsEquiv_symm (forallQuotient_ltsEquiv x)
  exact ltsEquiv_trans h54
    (ltsEquiv_trans h43 (ltsEquiv_trans h32 (ltsEquiv_trans h21 h10)))

/-- Observation (`main.tex:984`): `L₅` of Algorithm 2 is isomorphic to `CanQuotient L`. -/
theorem minQuotientL5_isIso_canQuotient {L : PointedLTS State Label} (hL : L.IsFinite)
    (x : SimKind) :
    let _ := hL.finite_state
    PointedLTS.IsIso (minQuotientL5 L x) (canQuotient L x) := by
  have := hL.finite_state
  exact (reduced_ltsEquiv_iff_isIso_hetero
    (minQuotientL5_isReduced hL x) (canQuotient_isReduced hL x)).mp
    (ltsEquiv_trans (minQuotientL5_ltsEquiv hL x) (ltsEquiv_symm (canQuotient_ltsEquiv hL x)))

theorem minQuotientL5_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    (minQuotientL5 L x).IsFinite := by
  have := hL.finite_state
  exact (removeAllCovered_isFinite
    (desaturate_isFinite (removeAllCovered_isFinite (forallQuotient_isFinite hL x) x) x) x
    ).reachableSubLTS

theorem minQuotient_isFinite {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    (minQuotient L x).IsFinite := by
  have := hL.finite_state
  exact removeAllCovered_isFinite
    (saturateWithCovers_isFinite (minQuotientL5_isFinite hL x) (minCoverChoice_isMinimalCover L x))
    x

theorem minQuotient_ltsEquiv {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    LTSEquiv (minQuotient L x) L x := by
  have := hL.finite_state
  have hred := minQuotientL5_isReduced hL x
  have hfin₆ :=
    saturateWithCovers_isFinite (minQuotientL5_isFinite hL x) (minCoverChoice_isMinimalCover L x)
  have hni₆ := saturateWithCovers_noInert hred.noInert (minCoverChoice_isMinimalCover L x)
  have hq₆ := saturateWithCovers_isQuotient hred.isQuotient (minCoverChoice_isMinimalCover L x)
  have h76 : LTSEquiv (minQuotientL7 L x) (minQuotientL6 L x) x :=
    ltsEquiv_symm (removeAllCovered_ltsEquiv hfin₆ hni₆ hq₆)
  have h65 : LTSEquiv (minQuotientL6 L x) (minQuotientL5 L x) x := by
    refine ltsEquiv_symm ?_
    rw [ltsEquiv_iff, minQuotientL6, saturateWithCovers_init]
    exact saturateWithCovers_state_equiv (minCoverChoice_isMinimalCover L x)
      (minQuotientL5 L x).init
  exact ltsEquiv_trans h76 (ltsEquiv_trans h65 (minQuotientL5_ltsEquiv hL x))

theorem minQuotient_isQuotient {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    IsQuotient (minQuotient L x).toLTS x := by
  have := hL.finite_state
  have hred := minQuotientL5_isReduced hL x
  have hfin₆ :=
    saturateWithCovers_isFinite (minQuotientL5_isFinite hL x) (minCoverChoice_isMinimalCover L x)
  have hni₆ := saturateWithCovers_noInert hred.noInert (minCoverChoice_isMinimalCover L x)
  have hq₆ := saturateWithCovers_isQuotient hred.isQuotient (minCoverChoice_isMinimalCover L x)
  exact removeAllCovered_isQuotient hfin₆ hni₆ hq₆

/-- Per-state equivalence between `L₅` and `L₂` for every state `p` of `L₅`. -/
private theorem minQuotientL5_L2_state_equiv {L : PointedLTS State Label} (hL : L.IsFinite)
    (x : SimKind) (p :
      let _ := hL.finite_state
      MinQuotientState L x) :
    let _ := hL.finite_state
    CrossSimEquiv (minQuotientL5 L x).toLTS (minQuotientL2 L x).toLTS x p p.1 := by
  have := hL.finite_state
  obtain ⟨_, _, hfin₃, hni₃, hq₃, _⟩ := minQuotientL1_to_L3_props hL x
  have h54 := reachableSubLTS_state_equiv (minQuotientL4 L x) x p
  have h43 := crossSimEquiv_symm (removeAllCovered_state_equiv hfin₃ hni₃ hq₃ p.1)
  have h32 := crossSimEquiv_symm (desaturate_state_equiv (minQuotientL2 L x) x p.1)
  exact crossSimEquiv_trans h54 (crossSimEquiv_trans h43 h32)

/-- The set `Z_p` of `τ`-transitions from `p` present in `L₂` and removed by desaturation in `L₃`
(`main.tex:1065, 1074`). -/
def desaturateRemovedSet [Finite State] (L : PointedLTS State Label) (x : SimKind)
    (p : MinQuotientState L x) :
    Set (MinQuotientState L x × Label × MinQuotientState L x) :=
  {t | t.1 = p ∧ t.2.1 = HasTau.τ ∧
    (minQuotientL2 L x).Tr p.1 HasTau.τ t.2.2.1 ∧ ¬ (minQuotientL3 L x).Tr p.1 HasTau.τ t.2.2.1}

theorem mem_desaturateRemovedSet_iff [Finite State] (L : PointedLTS State Label) (x : SimKind)
    (p : MinQuotientState L x) (t : MinQuotientState L x × Label × MinQuotientState L x) :
    t ∈ desaturateRemovedSet L x p ↔
      t.1 = p ∧ t.2.1 = HasTau.τ ∧
        (minQuotientL2 L x).Tr p.1 HasTau.τ t.2.2.1 ∧
        ¬ (minQuotientL3 L x).Tr p.1 HasTau.τ t.2.2.1 := by
  rfl

/-- Corollary `cor:desaturate_new` (`main.tex:1064-1066`): when `L₂` and `L₇` have the same state
set (equivalently all states of `L₄` are reachable), every transition of `L₅` not already in `L₂`
is covered in `L₅ ∪ {(p, τ, p')}` for some `(p, τ, p') ∈ Z_p`. -/
theorem cor_desaturate_new {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind)
    (hreach : let _ := hL.finite_state
      ∀ s : Quotient (simEquivSetoid L.toLTS x),
        (minQuotientL4 L x).toLTS.CanReach (minQuotientL4 L x).init s)
    {p q : let _ := hL.finite_state; MinQuotientState L x} {α : Label}
    (h5 : let _ := hL.finite_state; (minQuotientL5 L x).Tr p α q)
    (hnot2 : ¬ (minQuotientL2 L x).Tr p.1 α q.1) :
    let _ := hL.finite_state
    ∃ t ∈ desaturateRemovedSet L x p, (p, α, q) ∈ CoverableBy (minQuotientL5 L x) x p t.2.2 := by
  have := hL.finite_state
  have hfin₁ : (minQuotientL1 L x).IsFinite := forallQuotient_isFinite hL x
  have hni₁ : NoInert (minQuotientL1 L x).toLTS x := forallQuotient_noInert x
  have hq₁ : IsQuotient (minQuotientL1 L x).toLTS x := forallQuotient_isQuotient x
  have hni₂ : NoInert (minQuotientL2 L x).toLTS x := removeAllCovered_noInert hfin₁ hni₁ hq₁
  have h3 : (minQuotientL3 L x).Tr p.1 α q.1 :=
    ((removeAllCovered_tr_iff (minQuotientL3 L x) x).mp
      ((PointedLTS.reachableSubLTS_tr_iff (minQuotientL4 L x)).mp h5)).1
  obtain ⟨p', hp'ne, hL2pp', hL2p'αq, hnot3⟩ :=
    desaturate_new_tr hni₂ (desaturate_steps (minQuotientL2 L x) x) h3 hnot2
  let p'₅ : MinQuotientState L x := ⟨p', hreach p'⟩
  have hmemZ : (p, HasTau.τ, p'₅) ∈ desaturateRemovedSet L x p := ⟨rfl, rfl, hL2pp', hnot3⟩
  have hp'p_2 : SimStrict (minQuotientL2 L x).toLTS x p' p.1 :=
    simStrict_of_tau_tr_of_noInert hni₂ hL2pp'
  have heqv52 : ∀ s : MinQuotientState L x,
      CrossSimEquiv (minQuotientL5 L x).toLTS (minQuotientL2 L x).toLTS x s s.1 :=
    minQuotientL5_L2_state_equiv hL x
  have hp'p_5 : SimStrict (minQuotientL5 L x).toLTS x p'₅ p := by
    rw [simStrict_iff] at hp'p_2 ⊢
    exact ⟨(simPreorder_iff_of_crossSimEquiv (heqv52 p'₅) (heqv52 p)).mpr hp'p_2.1,
      fun h => hp'p_2.2 ((simPreorder_iff_of_crossSimEquiv (heqv52 p) (heqv52 p'₅)).mp h)⟩
  refine ⟨(p, HasTau.τ, p'₅), hmemZ,
    (mem_coverableBy_iff (minQuotientL5 L x) x p p'₅ (p, α, q)).mpr ⟨rfl, h5, ?_⟩⟩
  by_cases hα : α = HasTau.τ
  · subst hα
    have hqp'_2 : SimPreorder (minQuotientL2 L x).toLTS x q.1 p' :=
      simPreorder_of_tauSTr ((sTr_tau_iff (minQuotientL2 L x).toLTS).mp hL2p'αq)
    have hqp'_5 : SimPreorder (minQuotientL5 L x).toLTS x q p'₅ :=
      (simPreorder_iff_of_crossSimEquiv (heqv52 q) (heqv52 p'₅)).mpr hqp'_2
    have hqp'_ne : q ≠ p'₅ := fun h => by
      have hq1 : q.1 = p' := congrArg Subtype.val h
      rw [hq1] at h3
      exact hnot3 h3
    refine (isCovered_iff (saturateStep (minQuotientL5 L x) p p'₅).toLTS x p HasTau.τ q).mpr
      ⟨p, p'₅, (coveredBy_iff (saturateStep (minQuotientL5 L x) p p'₅).toLTS
        x p q p p'₅ HasTau.τ).mpr ?_⟩
    exact ⟨(saturateStep_tr_iff (minQuotientL5 L x) p p'₅ p q HasTau.τ).mpr (Or.inl h5),
      (saturateStep_tr_iff (minQuotientL5 L x) p p'₅ p p'₅ HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩),
      τSTr.refl,
      (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp'p_5.le q)
        (saturateStep_state_equiv hp'p_5.le p'₅)).mp hqp'_5,
      fun h => hqp'_ne (Prod.mk.inj h).2⟩
  · -- `α ≠ τ`: transfer `L₂.STr p' α q.1` across `CrossSimEquiv` to `L₅.STr p'₅ α q'`.
    obtain ⟨q', hq'_sTr, hqq'⟩ :
        ∃ q' : MinQuotientState L x,
          (minQuotientL5 L x).toLTS.STr p'₅ α q' ∧
            SimPreorder (minQuotientL5 L x).toLTS x q q' := by
      have hpre : SimPreorder
          (disjointUnion (minQuotientL5 L x).toLTS (minQuotientL2 L x).toLTS)
          x (.inr p'₅.1) (.inl p'₅) :=
        ((crossSimEquiv_iff _ _ _ _ _).mp (heqv52 p'₅)).ge
      have hs : (disjointUnion (minQuotientL5 L x).toLTS (minQuotientL2 L x).toLTS).STr
          (.inr p'₅.1) α (.inr q.1) :=
        disjointUnion_sTr_inr_iff.mpr ⟨q.1, rfl, hL2p'αq⟩
      obtain ⟨w, hw, hqw⟩ := simPreorder_sTr hpre hs
      obtain ⟨q', rfl, hq'_sTr⟩ := disjointUnion_sTr_inl_iff.mp hw
      have hqq' : SimPreorder (minQuotientL5 L x).toLTS x q q' := by
        have h1 := ((crossSimEquiv_iff _ _ _ _ _).mp (heqv52 q)).le
        exact simPreorder_disjointUnion_inl_iff.mp (simPreorder_trans h1 hqw)
      exact ⟨q', hq'_sTr, hqq'⟩
    rcases (sTr_ne_tau_iff (minQuotientL5 L x).toLTS hα).mp hq'_sTr with
      ⟨r₁, r₂, hp'r₁, hr₁r₂, hr₂q'⟩
    have hqr₂ : SimPreorder (minQuotientL5 L x).toLTS x q r₂ :=
      simPreorder_trans hqq' (simPreorder_of_tauSTr hr₂q')
    have hr₁p : SimStrict (minQuotientL5 L x).toLTS x r₁ p :=
      simStrict_of_le_of_lt (simPreorder_of_tauSTr hp'r₁) hp'p_5
    have hpr₁_ne : p ≠ r₁ := fun h => by
      subst h
      exact simStrict_irrefl p hr₁p
    have hpr₁_step : (saturateStep (minQuotientL5 L x) p p'₅).toLTS.τSTr p r₁ :=
      Relation.ReflTransGen.head
        ((saturateStep_tr_iff (minQuotientL5 L x) p p'₅ p p'₅ HasTau.τ).mpr
          (Or.inr ⟨rfl, rfl, rfl⟩))
        (saturateStep_tauSTr_of_left hp'r₁)
    refine (isCovered_iff (saturateStep (minQuotientL5 L x) p p'₅).toLTS x p α q).mpr
      ⟨r₁, r₂, (coveredBy_iff (saturateStep (minQuotientL5 L x) p p'₅).toLTS
        x p q r₁ r₂ α).mpr ?_⟩
    exact ⟨(saturateStep_tr_iff (minQuotientL5 L x) p p'₅ p q α).mpr (Or.inl h5),
      (saturateStep_tr_iff (minQuotientL5 L x) p p'₅ r₁ r₂ α).mpr (Or.inl hr₁r₂),
      hpr₁_step,
      (simPreorder_iff_of_crossSimEquiv (saturateStep_state_equiv hp'p_5.le q)
        (saturateStep_state_equiv hp'p_5.le r₂)).mp hqr₂,
      fun h => hpr₁_ne (Prod.mk.inj h).1⟩

/-- Lemma `lem:cover` (`main.tex:1070-1077`): when all states of `L₄` are reachable, if `Y_p`
covers `{t ∈ Coverable₅(p) | L₂.Tr p t.2.1 t.2.2}`, then `Y_p ∪ Z_p` is a cover of `p` in `L₅`. -/
theorem union_cover_of_minQuotient {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind)
    (hreach : let _ := hL.finite_state
      ∀ s : Quotient (simEquivSetoid L.toLTS x),
        (minQuotientL4 L x).toLTS.CanReach (minQuotientL4 L x).init s)
    (p : let _ := hL.finite_state; MinQuotientState L x)
    (Y : Set (let _ := hL.finite_state;
      MinQuotientState L x × Label × MinQuotientState L x))
    (hY : let _ := hL.finite_state
      IsCoverOf (minQuotientL5 L x) x p
        {t ∈ Coverable (minQuotientL5 L x) x p | (minQuotientL2 L x).Tr p.1 t.2.1 t.2.2.1} Y) :
    let _ := hL.finite_state
    IsCover (minQuotientL5 L x) x p (Y ∪ desaturateRemovedSet L x p) := by
  have := hL.finite_state
  have hfin₁ : (minQuotientL1 L x).IsFinite := forallQuotient_isFinite hL x
  have hni₁ : NoInert (minQuotientL1 L x).toLTS x := forallQuotient_noInert x
  have hq₁ : IsQuotient (minQuotientL1 L x).toLTS x := forallQuotient_isQuotient x
  have hni₂ : NoInert (minQuotientL2 L x).toLTS x := removeAllCovered_noInert hfin₁ hni₁ hq₁
  have heqv52 : ∀ s : MinQuotientState L x,
      CrossSimEquiv (minQuotientL5 L x).toLTS (minQuotientL2 L x).toLTS x s s.1 :=
    minQuotientL5_L2_state_equiv hL x
  rw [isCover_iff, isCoverOf_iff]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases ht with htY | htZ
    · exact hY.mem_spec htY
    · rcases (mem_desaturateRemovedSet_iff L x p t).mp htZ with ⟨ht1, ht2, hL2tr, _⟩
      have hst2 : SimStrict (minQuotientL2 L x).toLTS x t.2.2.1 p.1 :=
        simStrict_of_tau_tr_of_noInert hni₂ hL2tr
      have hst5 : SimStrict (minQuotientL5 L x).toLTS x t.2.2 p := by
        rw [simStrict_iff] at hst2 ⊢
        exact ⟨(simPreorder_iff_of_crossSimEquiv (heqv52 t.2.2) (heqv52 p)).mpr hst2.1,
          fun h => hst2.2 ((simPreorder_iff_of_crossSimEquiv (heqv52 p) (heqv52 t.2.2)).mp h)⟩
      exact ⟨ht1, ht2, hst5⟩
  · obtain ⟨p', _, hcov⟩ := (mem_coverable_iff (minQuotientL5 L x) x p t).mp ht
    rcases (mem_coverableBy_iff (minQuotientL5 L x) x p p' t).mp hcov with ⟨ht1, h5tr, _⟩
    by_cases h2tr : (minQuotientL2 L x).Tr p.1 t.2.1 t.2.2.1
    · obtain ⟨u, huY, htu⟩ := Set.mem_iUnion₂.mp (hY.subset ⟨ht, h2tr⟩)
      exact Set.mem_iUnion₂.mpr ⟨u, Or.inl huY, htu⟩
    · obtain ⟨u, huZ, htu⟩ := cor_desaturate_new hL x hreach h5tr h2tr
      have hteq : (p, t.2.1, t.2.2) = t := Prod.ext ht1.symm (Prod.ext rfl rfl)
      rw [hteq] at htu
      exact Set.mem_iUnion₂.mpr ⟨u, Or.inr huZ, htu⟩

omit [HasTau Label] in
/-- Helper: partition of a finite transition set `trSet` by source state. -/
private theorem trCount_eq_sum_out [Fintype State] {L : PointedLTS State Label} (hL : L.IsFinite) :
    L.trCount = ∑ p : State, {t ∈ L.trSet | t.1 = p}.ncard := by
  classical
  have hfin_p : ∀ p : State, {t ∈ L.trSet | t.1 = p}.Finite :=
    fun p => hL.finite_tr.subset fun t ht => ht.1
  have hdisj : ∀ p₁ p₂ : State, p₁ ≠ p₂ → Disjoint (hfin_p p₁).toFinset (hfin_p p₂).toFinset := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have h1 := ((hfin_p p₁).mem_toFinset.mp ht₁).2
    have h2 := ((hfin_p p₂).mem_toFinset.mp ht₂).2
    exact hne (h1.symm.trans h2)
  have hunion : Finset.biUnion Finset.univ (fun p : State => (hfin_p p).toFinset) =
      hL.finite_tr.toFinset := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => ⟨t.1, ht, rfl⟩⟩
  rw [PointedLTS.trCount_eq_ncard, Set.ncard_eq_toFinset_card _ hL.finite_tr, ← hunion,
    Finset.card_biUnion (fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Set.ncard_eq_toFinset_card _ (hfin_p p)]

/-- Theorem `thm:min` (`main.tex:1081-1138`): for every finite LTS `L`, the output `L₇` of
Algorithm 2 satisfies `|L₇| ≤ |L|`. -/
theorem minQuotient_sizeLe {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    (minQuotient L x).SizeLe L := by
  classical
  have := hL.finite_state
  have hL2_le : (minQuotientL2 L x).SizeLe L := coveredQuotient_sizeLe hL x
  suffices h72 : (minQuotientL7 L x).SizeLe (minQuotientL2 L x) from h72.trans hL2_le
  let Q := Quotient (simEquivSetoid L.toLTS x)
  let R5 := MinQuotientState L x
  have hfinQ : Finite Q := inferInstance
  have hFintypeQ : Fintype Q := Fintype.ofFinite Q
  have hFintypeR5 : Fintype R5 := Fintype.ofFinite R5
  have hcard_le : (minQuotientL7 L x).stateCount ≤ (minQuotientL2 L x).stateCount := by
    rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [PointedLTS.sizeLe_iff]
  by_cases hlt : (minQuotientL7 L x).stateCount < (minQuotientL2 L x).stateCount
  · exact Or.inl hlt
  · have heq_card : (minQuotientL7 L x).stateCount = (minQuotientL2 L x).stateCount := by omega
    refine Or.inr ⟨heq_card, ?_⟩
    -- Since `|R5| = |Q|`, every state of `L₄` is reachable (`Subtype.val : R5 → Q` is bijective).
    have hsurj : Function.Surjective (Subtype.val : R5 → Q) := by
      have hcard_eq : Fintype.card R5 = Fintype.card Q := by
        simpa [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card] using heq_card
      exact (Fintype.bijective_iff_injective_and_card (Subtype.val : R5 → Q)).mpr
        ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    have hreach : ∀ s : Q, (minQuotientL4 L x).toLTS.CanReach (minQuotientL4 L x).init s := by
      intro s
      obtain ⟨r, hr⟩ := hsurj s
      exact hr ▸ r.2
    have hred5 := minQuotientL5_isReduced hL x
    have hfin5 := minQuotientL5_isFinite hL x
    have hfin2 : (minQuotientL2 L x).IsFinite :=
      removeAllCovered_isFinite (forallQuotient_isFinite hL x) x
    have hfin7 : (minQuotientL7 L x).IsFinite := minQuotient_isFinite hL x
    let eR5Q : R5 ≃ Q := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, hsurj⟩
    rw [trCount_eq_sum_out hfin7, trCount_eq_sum_out hfin2]
    rw [← Fintype.sum_equiv eR5Q
      (fun p : R5 => {t ∈ (minQuotientL2 L x).trSet | t.1 = p.1}.ncard)
      (fun q : Q => {t ∈ (minQuotientL2 L x).trSet | t.1 = q}.ncard) (fun _ => rfl)]
    refine Finset.sum_le_sum fun p _ => ?_
    -- Per-state transition count bound `|L₇(p)| ≤ |L₂(p.1)|`.
    let A : Set (R5 × Label × R5) :=
      {t | t.1 = p ∧ (minQuotientL5 L x).Tr p t.2.1 t.2.2 ∧
        t ∉ Coverable (minQuotientL5 L x) x p}
    let Xp : Set (R5 × Label × R5) := minCoverChoice L x p
    let Yhat : Set (R5 × Label × R5) :=
      {t ∈ Coverable (minQuotientL5 L x) x p | (minQuotientL2 L x).Tr p.1 t.2.1 t.2.2.1}
    let Zp : Set (R5 × Label × R5) := desaturateRemovedSet L x p
    have hA_fin : A.Finite := hfin5.finite_tr.subset fun t ht => by
      rcases ht with ⟨ht1, h5tr, _⟩
      exact (PointedLTS.mem_trSet_iff (minQuotientL5 L x)).mpr (ht1.symm ▸ h5tr)
    have hXp_fin : Xp.Finite := (minCoverChoice_isMinimalCover L x p).finite
    have hYhat_fin : Yhat.Finite := hfin5.finite_tr.subset fun t ht => by
      obtain ⟨p', _, hcov⟩ := (mem_coverable_iff (minQuotientL5 L x) x p t).mp ht.1
      rcases (mem_coverableBy_iff (minQuotientL5 L x) x p p' t).mp hcov with ⟨ht1, h5tr, _⟩
      exact (PointedLTS.mem_trSet_iff (minQuotientL5 L x)).mpr (ht1.symm ▸ h5tr)
    have hZp_fin : Zp.Finite := by
      have hsub : Zp ⊆ (fun q' : R5 => (p, HasTau.τ, q')) '' Set.univ := by
        intro t ht
        rcases (mem_desaturateRemovedSet_iff L x p t).mp ht with ⟨ht1, ht2, _, _⟩
        exact ⟨t.2.2, trivial, Prod.ext ht1.symm (Prod.ext ht2.symm rfl)⟩
      exact (Set.finite_univ.image _).subset hsub
    -- Step 1: `{t ∈ L₇.trSet | t.1 = p} = A ∪ Xp`, hence `|L₇(p)| ≤ |A| + |Xp|`.
    have hL7_eq : {t ∈ (minQuotientL7 L x).trSet | t.1 = p} = A ∪ Xp := by
      ext ⟨u, α, q⟩
      simp only [Set.mem_ofPred_eq, PointedLTS.mem_trSet_iff, Set.mem_union, A, Xp]
      constructor
      · rintro ⟨h7tr, hu⟩
        subst hu
        rcases (removeAllCovered_saturateWithCovers_tr_iff hred5
          (minCoverChoice_isMinimalCover L x) u q α).mp h7tr with ⟨h5tr, hncov⟩ | hmem
        · exact Or.inl ⟨rfl, h5tr, hncov⟩
        · exact Or.inr hmem
      · rintro (⟨hu, h5tr, hncov⟩ | hmem)
        · subst hu
          exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hred5
            (minCoverChoice_isMinimalCover L x) u q α).mpr (Or.inl ⟨h5tr, hncov⟩), rfl⟩
        · have hu : u = p := ((minCoverChoice_isMinimalCover L x p).isCover.mem_spec hmem).1
          subst hu
          exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hred5
            (minCoverChoice_isMinimalCover L x) u q α).mpr (Or.inr hmem), rfl⟩
    have hL7_le : {t ∈ (minQuotientL7 L x).trSet | t.1 = p}.ncard ≤ A.ncard + Xp.ncard := by
      rw [hL7_eq]
      exact Set.ncard_union_le A Xp
    -- Step 2: Take a minimal cover `Yp` of `Yhat`. Then `|Xp| ≤ |Yp| + |Zp|` and `|Yp| ≤ |Yhat|`.
    obtain ⟨Yp, hYp⟩ := exists_isMinimalCoverOf (L := minQuotientL5 L x) (x := x) (p := p)
      (Y := Yhat) (fun _ ht => ht.1)
    have hYZ_cov : IsCover (minQuotientL5 L x) x p (Yp ∪ Zp) :=
      union_cover_of_minQuotient hL x hreach p Yp hYp.isCoverOf
    have hXp_le : Xp.ncard ≤ Yp.ncard + Zp.ncard :=
      le_trans ((minCoverChoice_isMinimalCover L x p).card_le hYZ_cov (hYp.finite.union hZp_fin))
        (Set.ncard_union_le Yp Zp)
    have hYp_le : Yp.ncard ≤ Yhat.ncard := ncard_le_of_isMinimalCoverOf hYp hYhat_fin
    -- Step 3: `A`, `Yhat`, `Zp` are pairwise disjoint and inject via `Subtype.val` into `L₂(p.1)`.
    have hdisj_AY : Disjoint A Yhat := by
      rw [Set.disjoint_left]
      intro t htA htY
      exact htA.2.2 htY.1
    have hdisj_AZ : Disjoint A Zp := by
      rw [Set.disjoint_left]
      intro t htA htZ
      rcases htA with ⟨rfl, h5tr, _⟩
      rcases (mem_desaturateRemovedSet_iff L x t.1 t).mp htZ with ⟨_, ht2, _, hnot3⟩
      have h3 : (minQuotientL3 L x).Tr t.1.1 t.2.1 t.2.2.1 :=
        ((removeAllCovered_tr_iff (minQuotientL3 L x) x).mp
          ((PointedLTS.reachableSubLTS_tr_iff (minQuotientL4 L x)).mp h5tr)).1
      rw [ht2] at h3
      exact hnot3 h3
    have hdisj_YZ : Disjoint Yhat Zp := by
      rw [Set.disjoint_left]
      intro t htY htZ
      obtain ⟨p', _, hcov⟩ := (mem_coverable_iff (minQuotientL5 L x) x p t).mp htY.1
      rcases (mem_coverableBy_iff (minQuotientL5 L x) x p p' t).mp hcov with ⟨ht1, h5tr, _⟩
      rcases (mem_desaturateRemovedSet_iff L x p t).mp htZ with ⟨_, ht2, _, hnot3⟩
      have h3 : (minQuotientL3 L x).Tr p.1 t.2.1 t.2.2.1 :=
        ((removeAllCovered_tr_iff (minQuotientL3 L x) x).mp
          ((PointedLTS.reachableSubLTS_tr_iff (minQuotientL4 L x)).mp h5tr)).1
      rw [ht2] at h3
      exact hnot3 h3
    let lift : R5 × Label × R5 → Q × Label × Q := fun t => (t.1.1, t.2.1, t.2.2.1)
    have hlift_inj : Function.Injective lift := by
      intro ⟨a₁, α₁, b₁⟩ ⟨a₂, α₂, b₂⟩ h
      rcases Prod.mk.inj h with ⟨ha, h'⟩
      rcases Prod.mk.inj h' with ⟨rfl, hb⟩
      exact Prod.ext (Subtype.ext ha) (Prod.ext rfl (Subtype.ext hb))
    have himg_sub : lift '' (A ∪ Yhat ∪ Zp) ⊆ {t ∈ (minQuotientL2 L x).trSet | t.1 = p.1} := by
      rintro _ ⟨t, (htA | htY) | htZ, rfl⟩
      · rcases htA with ⟨ht1, h5tr, hncov⟩
        refine ⟨(PointedLTS.mem_trSet_iff (minQuotientL2 L x)).mpr ?_, congrArg Subtype.val ht1⟩
        dsimp only [lift]
        by_contra hnot2
        rw [ht1] at hnot2
        obtain ⟨u, huZ, htu⟩ := cor_desaturate_new hL x hreach h5tr hnot2
        have hp'p : SimStrict (minQuotientL5 L x).toLTS x u.2.2 p := by
          have hcov_all := union_cover_of_minQuotient hL x hreach p Yp hYp.isCoverOf
          exact (hcov_all.mem_spec (Or.inr huZ)).2.2
        have hteq : (p, t.2.1, t.2.2) = t := Prod.ext ht1.symm (Prod.ext rfl rfl)
        rw [hteq] at htu
        exact hncov ((mem_coverable_iff (minQuotientL5 L x) x p t).mpr ⟨u.2.2, hp'p, htu⟩)
      · obtain ⟨p', _, hcov⟩ := (mem_coverable_iff (minQuotientL5 L x) x p t).mp htY.1
        have ht1 := ((mem_coverableBy_iff (minQuotientL5 L x) x p p' t).mp hcov).1
        refine ⟨(PointedLTS.mem_trSet_iff (minQuotientL2 L x)).mpr ?_, congrArg Subtype.val ht1⟩
        dsimp only [lift]
        rw [ht1]
        exact htY.2
      · rcases (mem_desaturateRemovedSet_iff L x p t).mp htZ with ⟨ht1, ht2, h2tr, _⟩
        refine ⟨(PointedLTS.mem_trSet_iff (minQuotientL2 L x)).mpr ?_, congrArg Subtype.val ht1⟩
        dsimp only [lift]
        rw [ht1, ht2]
        exact h2tr
    have hL2p_fin : {t ∈ (minQuotientL2 L x).trSet | t.1 = p.1}.Finite :=
      hfin2.finite_tr.subset fun _ ht => ht.1
    have hsum_le : A.ncard + Yhat.ncard + Zp.ncard ≤
        {t ∈ (minQuotientL2 L x).trSet | t.1 = p.1}.ncard := by
      have hdisj_AY_Z : Disjoint (A ∪ Yhat) Zp := Disjoint.union_left hdisj_AZ hdisj_YZ
      have hcard_union : (A ∪ Yhat ∪ Zp).ncard = A.ncard + Yhat.ncard + Zp.ncard := by
        rw [Set.ncard_union_eq hdisj_AY_Z (hA_fin.union hYhat_fin) hZp_fin,
          Set.ncard_union_eq hdisj_AY hA_fin hYhat_fin]
      rw [← hcard_union, ← Set.ncard_image_of_injective _ hlift_inj]
      exact Set.ncard_le_ncard himg_sub hL2p_fin
    omega

/-- Transport of `CoverableBy` across an LTS isomorphism. -/
private theorem iso_coverableBy_iff {M₁ : PointedLTS State Label} {M₂ : PointedLTS State' Label}
    {x : SimKind} (f : PointedLTS.Iso M₁ M₂) (p p' q : State) (α : Label) :
    (p, α, q) ∈ CoverableBy M₁ x p p' ↔
      (f.toEquiv p, α, f.toEquiv q) ∈ CoverableBy M₂ x (f.toEquiv p) (f.toEquiv p') := by
  let f_step :
      PointedLTS.Iso (saturateStep M₁ p p') (saturateStep M₂ (f.toEquiv p) (f.toEquiv p')) :=
    { toEquiv := f.toEquiv
      map_init := by rw [saturateStep_init, saturateStep_init]; exact f.map_init
      map_tr_iff := fun a β b => by
        rw [saturateStep_tr_iff, saturateStep_tr_iff, f.map_tr_iff]
        simp [f.toEquiv.injective.eq_iff] }
  have hcov_iff : IsCovered (saturateStep M₁ p p').toLTS x p α q ↔
      IsCovered (saturateStep M₂ (f.toEquiv p) (f.toEquiv p')).toLTS x
        (f.toEquiv p) α (f.toEquiv q) := by
    have hτ_fwd : ∀ {a b}, (saturateStep M₁ p p').toLTS.τSTr a b →
        (saturateStep M₂ (f.toEquiv p) (f.toEquiv p')).toLTS.τSTr (f.toEquiv a) (f.toEquiv b) := by
      intro a b h
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih ((f_step.map_tr_iff _ _ _).mp hstep)
    have hτ_bwd : ∀ {a b},
        (saturateStep M₂ (f.toEquiv p) (f.toEquiv p')).toLTS.τSTr a b →
        (saturateStep M₁ p p').toLTS.τSTr (f.toEquiv.symm a) (f.toEquiv.symm b) := by
      intro a b h
      induction h with
      | refl => exact τSTr.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        have hstep' : (saturateStep M₂ (f.toEquiv p) (f.toEquiv p')).Tr _ HasTau.τ _ := hstep
        exact (f_step.map_tr_iff (f.toEquiv.symm _) HasTau.τ (f.toEquiv.symm _)).mpr
          (by simpa [f_step] using hstep')
    constructor
    · intro h
      obtain ⟨r', q', hcb⟩ := (isCovered_iff _ _ _ _ _).mp h
      rcases (coveredBy_iff _ _ _ _ _ _ _).mp hcb with ⟨htr1, htr2, hτ, hle, hne⟩
      refine (isCovered_iff _ _ _ _ _).mpr ⟨f.toEquiv r', f.toEquiv q',
        (coveredBy_iff _ _ _ _ _ _ _).mpr ?_⟩
      exact ⟨(f_step.map_tr_iff _ _ _).mp htr1, (f_step.map_tr_iff _ _ _).mp htr2,
        hτ_fwd hτ,
        (simPreorder_iff_of_crossSimEquiv (f_step.crossSimEquiv x q)
          (f_step.crossSimEquiv x q')).mp hle,
        fun heq => hne (Prod.ext (f.toEquiv.injective (Prod.mk.inj heq).1)
          (f.toEquiv.injective (Prod.mk.inj heq).2))⟩
    · intro h
      obtain ⟨r', q', hcb⟩ := (isCovered_iff _ _ _ _ _).mp h
      rcases (coveredBy_iff _ _ _ _ _ _ _).mp hcb with ⟨htr1, htr2, hτ, hle, hne⟩
      refine (isCovered_iff _ _ _ _ _).mpr ⟨f.toEquiv.symm r', f.toEquiv.symm q',
        (coveredBy_iff _ _ _ _ _ _ _).mpr ?_⟩
      have h1 : (saturateStep M₁ p p').Tr p α q := (f_step.map_tr_iff p α q).mpr htr1
      have h2 : (saturateStep M₁ p p').Tr (f.toEquiv.symm r') α (f.toEquiv.symm q') :=
        (f_step.map_tr_iff _ α _).mpr (by simpa [f_step] using htr2)
      have h3 : (saturateStep M₁ p p').toLTS.τSTr p (f.toEquiv.symm r') := by
        simpa using hτ_bwd hτ
      have h4 : SimPreorder (saturateStep M₁ p p').toLTS x q (f.toEquiv.symm q') := by
        have hq' := f_step.crossSimEquiv x (f.toEquiv.symm q')
        simp only [f_step, Equiv.apply_symm_apply] at hq'
        exact (simPreorder_iff_of_crossSimEquiv (f_step.crossSimEquiv x q) hq').mpr hle
      have h5 : (p, q) ≠ (f.toEquiv.symm r', f.toEquiv.symm q') := fun heq => by
        rcases Prod.mk.inj heq with ⟨hp, hq⟩
        exact hne (Prod.ext (by rw [hp]; simp) (by rw [hq]; simp))
      exact ⟨h1, h2, h3, h4, h5⟩
  rw [mem_coverableBy_iff, mem_coverableBy_iff]
  simp only [true_and, f.map_tr_iff, hcov_iff]

private theorem iso_coverable_iff {M₁ : PointedLTS State Label} {M₂ : PointedLTS State' Label}
    {x : SimKind} (f : PointedLTS.Iso M₁ M₂) (p q : State) (α : Label) :
    (p, α, q) ∈ Coverable M₁ x p ↔
      (f.toEquiv p, α, f.toEquiv q) ∈ Coverable M₂ x (f.toEquiv p) := by
  have hst_iff : ∀ a b,
      SimStrict M₁.toLTS x a b ↔ SimStrict M₂.toLTS x (f.toEquiv a) (f.toEquiv b) :=
    fun a b => by
      rw [simStrict_iff, simStrict_iff,
        simPreorder_iff_of_crossSimEquiv (f.crossSimEquiv x a) (f.crossSimEquiv x b),
        simPreorder_iff_of_crossSimEquiv (f.crossSimEquiv x b) (f.crossSimEquiv x a)]
  rw [mem_coverable_iff, mem_coverable_iff]
  constructor
  · rintro ⟨p', hp'p, hcov⟩
    exact ⟨f.toEquiv p', (hst_iff p' p).mp hp'p, (iso_coverableBy_iff f p p' q α).mp hcov⟩
  · rintro ⟨p₂, hp₂, hcov⟩
    refine ⟨f.toEquiv.symm p₂, (hst_iff _ p).mpr (by simpa using hp₂),
      (iso_coverableBy_iff f p (f.toEquiv.symm p₂) q α).mpr (by simpa using hcov)⟩

private theorem iso_isCover_map {M₁ : PointedLTS State Label} {M₂ : PointedLTS State' Label}
    {x : SimKind} (f : PointedLTS.Iso M₁ M₂) (p : State) (X : Set (State × Label × State))
    (hX : IsCover M₁ x p X) :
    IsCover M₂ x (f.toEquiv p)
      ((fun t : State × Label × State => (f.toEquiv t.1, t.2.1, f.toEquiv t.2.2)) '' X) := by
  have hst_iff : ∀ a b,
      SimStrict M₁.toLTS x a b ↔ SimStrict M₂.toLTS x (f.toEquiv a) (f.toEquiv b) :=
    fun a b => by
      rw [simStrict_iff, simStrict_iff,
        simPreorder_iff_of_crossSimEquiv (f.crossSimEquiv x a) (f.crossSimEquiv x b),
        simPreorder_iff_of_crossSimEquiv (f.crossSimEquiv x b) (f.crossSimEquiv x a)]
  rw [isCover_iff, isCoverOf_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, htX, rfl⟩
    rcases hX.mem_spec htX with ⟨ht1, ht2, hst⟩
    exact ⟨congrArg f.toEquiv ht1, ht2, (hst_iff t.2.2 p).mp hst⟩
  · rintro ⟨u, α, q⟩ hmem
    obtain ⟨p₂, _, hcov₂⟩ := (mem_coverable_iff M₂ x (f.toEquiv p) (u, α, q)).mp hmem
    have hu : u = f.toEquiv p := ((mem_coverableBy_iff M₂ x (f.toEquiv p) p₂ (u, α, q)).mp hcov₂).1
    subst hu
    have hmem₁ : (p, α, f.toEquiv.symm q) ∈ Coverable M₁ x p :=
      (iso_coverable_iff f p (f.toEquiv.symm q) α).mpr (by simpa using hmem)
    obtain ⟨t, htX, htcov⟩ := Set.mem_iUnion₂.mp (hX.subset hmem₁)
    refine Set.mem_iUnion₂.mpr ⟨(f.toEquiv t.1, t.2.1, f.toEquiv t.2.2), ⟨t, htX, rfl⟩, ?_⟩
    simpa using (iso_coverableBy_iff f p t.2.2 (f.toEquiv.symm q) α).mp htcov

/-- Two finite reduced LTSs that are isomorphic produce minimal-cover saturations with identical
state and transition counts (`main.tex:1549-1556`). -/
theorem size_eq_of_isReduced_iso {M₁ : PointedLTS State Label} {M₂ : PointedLTS State' Label}
    {x : SimKind} (hM₁_fin : M₁.IsFinite) (hM₂_fin : M₂.IsFinite)
    (hM₁ : IsReduced M₁ x) (hM₂ : IsReduced M₂ x) (f : PointedLTS.Iso M₁ M₂)
    {X₁ : State → Set (State × Label × State)} {X₂ : State' → Set (State' × Label × State')}
    (hX₁ : ∀ p, IsMinimalCover M₁ x p (X₁ p)) (hX₂ : ∀ p, IsMinimalCover M₂ x p (X₂ p)) :
    (removeAllCovered (saturateWithCovers M₁ X₁) x).stateCount =
        (removeAllCovered (saturateWithCovers M₂ X₂) x).stateCount ∧
      (removeAllCovered (saturateWithCovers M₁ X₁) x).trCount =
        (removeAllCovered (saturateWithCovers M₂ X₂) x).trCount := by
  classical
  have := hM₁_fin.finite_state
  have := hM₂_fin.finite_state
  have : Fintype State := Fintype.ofFinite State
  have : Fintype State' := Fintype.ofFinite State'
  have hS : (removeAllCovered (saturateWithCovers M₁ X₁) x).stateCount =
      (removeAllCovered (saturateWithCovers M₂ X₂) x).stateCount := by
    rw [PointedLTS.stateCount_eq_natCard, PointedLTS.stateCount_eq_natCard,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr f.toEquiv
  refine ⟨hS, ?_⟩
  let N₁ := removeAllCovered (saturateWithCovers M₁ X₁) x
  let N₂ := removeAllCovered (saturateWithCovers M₂ X₂) x
  have hN₁_fin : N₁.IsFinite :=
    removeAllCovered_isFinite (saturateWithCovers_isFinite hM₁_fin hX₁) x
  have hN₂_fin : N₂.IsFinite :=
    removeAllCovered_isFinite (saturateWithCovers_isFinite hM₂_fin hX₂) x
  rw [trCount_eq_sum_out hN₁_fin, trCount_eq_sum_out hN₂_fin]
  refine Fintype.sum_equiv f.toEquiv _ _ fun p => ?_
  let f_inv : PointedLTS.Iso M₂ M₁ :=
    { toEquiv := f.toEquiv.symm
      map_init := by rw [← f.map_init, Equiv.symm_apply_apply]
      map_tr_iff := fun a α b => by
        simpa only [Equiv.apply_symm_apply] using
          (f.map_tr_iff (f.toEquiv.symm a) α (f.toEquiv.symm b)).symm }
  let mapT : State × Label × State → State' × Label × State' :=
    fun t => (f.toEquiv t.1, t.2.1, f.toEquiv t.2.2)
  have hmap_inj : Function.Injective mapT := by
    intro ⟨a₁, α₁, b₁⟩ ⟨a₂, α₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨ha, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, hb⟩
    exact Prod.ext (f.toEquiv.injective ha) (Prod.ext rfl (f.toEquiv.injective hb))
  let A₁ : Set (State × Label × State) :=
    {t | t.1 = p ∧ M₁.Tr p t.2.1 t.2.2 ∧ t ∉ Coverable M₁ x p}
  let A₂ : Set (State' × Label × State') :=
    {t | t.1 = f.toEquiv p ∧ M₂.Tr (f.toEquiv p) t.2.1 t.2.2 ∧
      t ∉ Coverable M₂ x (f.toEquiv p)}
  have hA₁_fin : A₁.Finite := hM₁_fin.finite_tr.subset fun t ht =>
    (PointedLTS.mem_trSet_iff M₁).mpr (ht.1.symm ▸ ht.2.1)
  have hA₂_fin : A₂.Finite := hM₂_fin.finite_tr.subset fun t ht =>
    (PointedLTS.mem_trSet_iff M₂).mpr (ht.1.symm ▸ ht.2.1)
  have hdisj₁ : Disjoint A₁ (X₁ p) := by
    rw [Set.disjoint_left]
    intro t htA htX
    exact not_tr_of_mem_isMinimalCover hM₁.noCovered (hX₁ p) htX (htA.1.symm ▸ htA.2.1)
  have hdisj₂ : Disjoint A₂ (X₂ (f.toEquiv p)) := by
    rw [Set.disjoint_left]
    intro t htA htX
    exact not_tr_of_mem_isMinimalCover hM₂.noCovered (hX₂ (f.toEquiv p)) htX (htA.1.symm ▸ htA.2.1)
  have hN₁_eq : {t ∈ N₁.trSet | t.1 = p} = A₁ ∪ X₁ p := by
    ext ⟨u, α, q⟩
    simp only [Set.mem_ofPred_eq, PointedLTS.mem_trSet_iff, Set.mem_union, A₁, N₁]
    constructor
    · rintro ⟨htr, hu⟩
      subst hu
      rcases (removeAllCovered_saturateWithCovers_tr_iff hM₁ hX₁ u q α).mp htr with
        ⟨hM, hnc⟩ | hmem
      · exact Or.inl ⟨rfl, hM, hnc⟩
      · exact Or.inr hmem
    · rintro (⟨hu, hM, hnc⟩ | hmem)
      · subst hu
        exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hM₁ hX₁ u q α).mpr
          (Or.inl ⟨hM, hnc⟩), rfl⟩
      · have hu : u = p := ((hX₁ p).isCover.mem_spec hmem).1
        subst hu
        exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hM₁ hX₁ u q α).mpr (Or.inr hmem), rfl⟩
  have hN₂_eq : {t ∈ N₂.trSet | t.1 = f.toEquiv p} = A₂ ∪ X₂ (f.toEquiv p) := by
    ext ⟨u, α, q⟩
    simp only [Set.mem_ofPred_eq, PointedLTS.mem_trSet_iff, Set.mem_union, A₂, N₂]
    constructor
    · rintro ⟨htr, hu⟩
      subst hu
      rcases (removeAllCovered_saturateWithCovers_tr_iff hM₂ hX₂ (f.toEquiv p) q α).mp htr with
        ⟨hM, hnc⟩ | hmem
      · exact Or.inl ⟨rfl, hM, hnc⟩
      · exact Or.inr hmem
    · rintro (⟨hu, hM, hnc⟩ | hmem)
      · subst hu
        exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hM₂ hX₂ (f.toEquiv p) q α).mpr
          (Or.inl ⟨hM, hnc⟩), rfl⟩
      · have hu : u = f.toEquiv p := ((hX₂ (f.toEquiv p)).isCover.mem_spec hmem).1
        subst hu
        exact ⟨(removeAllCovered_saturateWithCovers_tr_iff hM₂ hX₂ (f.toEquiv p) q α).mpr
          (Or.inr hmem), rfl⟩
  have hA_eq : A₁.ncard = A₂.ncard := by
    have himg : mapT '' A₁ = A₂ := by
      ext ⟨u, α, q⟩
      constructor
      · rintro ⟨⟨a, β, b⟩, ⟨ha, hMtr, hnc⟩, heq⟩
        dsimp only at ha hMtr hnc
        subst ha
        rcases Prod.mk.inj heq with ⟨hu, h'⟩
        rcases Prod.mk.inj h' with ⟨hβ, hq⟩
        dsimp only [mapT] at hu hβ hq
        subst hu; subst hβ; subst hq
        exact ⟨rfl, (f.map_tr_iff a β b).mp hMtr,
          fun h => hnc ((iso_coverable_iff f a b β).mpr h)⟩
      · rintro ⟨hu, hMtr, hnc⟩
        dsimp only at hu hMtr hnc
        subst hu
        refine ⟨(p, α, f.toEquiv.symm q),
          ⟨rfl, (f.map_tr_iff p α (f.toEquiv.symm q)).mpr (by simpa using hMtr),
            fun h => hnc (by simpa using (iso_coverable_iff f p (f.toEquiv.symm q) α).mp h)⟩,
          by simp [mapT]⟩
    rw [← himg, Set.ncard_image_of_injective A₁ hmap_inj]
  have hX_eq : (X₁ p).ncard = (X₂ (f.toEquiv p)).ncard := by
    have h12 : (X₂ (f.toEquiv p)).ncard ≤ (X₁ p).ncard := by
      have hcov₂ := iso_isCover_map f p (X₁ p) (hX₁ p).isCover
      have hle := (hX₂ (f.toEquiv p)).card_le hcov₂ ((hX₁ p).finite.image mapT)
      rwa [Set.ncard_image_of_injective (X₁ p) hmap_inj] at hle
    have h21 : (X₁ p).ncard ≤ (X₂ (f.toEquiv p)).ncard := by
      let mapT' : State' × Label × State' → State × Label × State :=
        fun t => (f_inv.toEquiv t.1, t.2.1, f_inv.toEquiv t.2.2)
      have hmap'_inj : Function.Injective mapT' := by
        intro ⟨a₁, α₁, b₁⟩ ⟨a₂, α₂, b₂⟩ h
        rcases Prod.mk.inj h with ⟨ha, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, hb⟩
        exact Prod.ext (f_inv.toEquiv.injective ha) (Prod.ext rfl (f_inv.toEquiv.injective hb))
      have hcov₁ := iso_isCover_map f_inv (f.toEquiv p) (X₂ (f.toEquiv p))
        (hX₂ (f.toEquiv p)).isCover
      have hfp : f_inv.toEquiv (f.toEquiv p) = p := f.toEquiv.symm_apply_apply p
      rw [hfp] at hcov₁
      have hle := (hX₁ p).card_le hcov₁ ((hX₂ (f.toEquiv p)).finite.image mapT')
      rwa [Set.ncard_image_of_injective (X₂ (f.toEquiv p)) hmap'_inj] at hle
    omega
  rw [hN₁_eq, hN₂_eq, Set.ncard_union_eq hdisj₁ hA₁_fin (hX₁ p).finite,
    Set.ncard_union_eq hdisj₂ hA₂_fin (hX₂ (f.toEquiv p)).finite, hA_eq, hX_eq]

/-- Corollary `minquotient` (`main.tex:1140-1142`): Algorithm 2 computes a minimal quotient w.r.t.
`≡_x` (minimal among all finite equivalent LTSs). -/
theorem minQuotient_isMinimal {L : PointedLTS State Label} (hL : L.IsFinite) (x : SimKind) :
    let _ := hL.finite_state
    IsMinimal (minQuotient L x) x := by
  have := hL.finite_state
  rw [isMinimal_iff]
  intro State' L' hL' heqv
  have := hL'.finite_state
  have h5_eqv : LTSEquiv (minQuotientL5 L x) (minQuotientL5 L' x) x := by
    have hL5L : LTSEquiv (minQuotientL5 L x) L x := minQuotientL5_ltsEquiv hL x
    have hLL7 : LTSEquiv L (minQuotient L x) x := ltsEquiv_symm (minQuotient_ltsEquiv hL x)
    have hL'L'5 : LTSEquiv L' (minQuotientL5 L' x) x := ltsEquiv_symm (minQuotientL5_ltsEquiv hL' x)
    exact ltsEquiv_trans hL5L (ltsEquiv_trans hLL7 (ltsEquiv_trans heqv hL'L'5))
  have hIso5 : PointedLTS.IsIso (minQuotientL5 L x) (minQuotientL5 L' x) :=
    (reduced_ltsEquiv_iff_isIso_hetero
      (minQuotientL5_isReduced hL x) (minQuotientL5_isReduced hL' x)).mp h5_eqv
  obtain ⟨f⟩ := (PointedLTS.isIso_iff _ _).mp hIso5
  obtain ⟨hS_eq, hT_eq⟩ := size_eq_of_isReduced_iso
    (minQuotientL5_isFinite hL x) (minQuotientL5_isFinite hL' x)
    (minQuotientL5_isReduced hL x) (minQuotientL5_isReduced hL' x) f
    (minCoverChoice_isMinimalCover L x) (minCoverChoice_isMinimalCover L' x)
  have hL'7_le : (minQuotient L' x).SizeLe L' := minQuotient_sizeLe hL' x
  rw [PointedLTS.sizeLe_iff] at hL'7_le ⊢
  rcases hL'7_le with hlt | ⟨hs, ht⟩
  · exact Or.inl (by rw [minQuotient, minQuotientL7, minQuotientL6, hS_eq]; exact hlt)
  · exact Or.inr ⟨by rw [minQuotient, minQuotientL7, minQuotientL6, hS_eq]; exact hs,
      by rw [minQuotient, minQuotientL7, minQuotientL6, hT_eq]; exact ht⟩

/-! ### Deterministic Canonical Minimal Quotients (`main.tex:1153-1155`) -/

/-- Binary-array lexicographic rank of a cover `X` of `e i` under a state ordering `e : Fin n ≃ S`
(`main.tex:1153`): bit `j` is `1` iff `(e i, τ, e j) ∈ X`, weighted by `2 ^ (n - 1 - j)`. -/
noncomputable def coverLexRank {n : ℕ} (e : Fin n ≃ State) (i : Fin n)
    (X : Set (State × Label × State)) : ℕ :=
  let _ := Classical.propDecidable
  ∑ j : Fin n, if (e i, HasTau.τ, e j) ∈ X then 2 ^ (n - 1 - j.val) else 0

theorem coverLexRank_injective {n : ℕ} (e : Fin n ≃ State) (i : Fin n)
    {X₁ X₂ : Set (State × Label × State)}
    (h₁ : ∀ t ∈ X₁, t.1 = e i ∧ t.2.1 = HasTau.τ)
    (h₂ : ∀ t ∈ X₂, t.1 = e i ∧ t.2.1 = HasTau.τ)
    (hrank : coverLexRank e i X₁ = coverLexRank e i X₂) : X₁ = X₂ := by
  classical
  have hbits : ∀ j : Fin n,
      ((e i, HasTau.τ, e j) ∈ X₁) ↔ ((e i, HasTau.τ, e j) ∈ X₂) := by
    by_contra hne
    have hne' : ∃ j : Fin n, ¬ (((e i, HasTau.τ, e j) ∈ X₁) ↔ ((e i, HasTau.τ, e j) ∈ X₂)) := by
      simpa only [not_forall] using hne
    let S : Finset (Fin n) := Finset.univ.filter fun j =>
      ¬ (((e i, HasTau.τ, e j) ∈ X₁) ↔ ((e i, HasTau.τ, e j) ∈ X₂))
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hne'
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.min' hSne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hSne
    have hj₀_diff : ¬ (((e i, HasTau.τ, e j₀) ∈ X₁) ↔ ((e i, HasTau.τ, e j₀) ∈ X₂)) :=
      (Finset.mem_filter.mp hj₀_mem).2
    have hlt_eq : ∀ j : Fin n, j.val < j₀.val →
        ((e i, HasTau.τ, e j) ∈ X₁ ↔ (e i, HasTau.τ, e j) ∈ X₂) := by
      intro j hj
      by_contra h
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
      have hle : j₀ ≤ j := Finset.min'_le S j hjS
      omega
    -- Compare the binary sums: terms for `j < j₀` agree, term at `j₀` differs by `2^(n-1-j₀)`,
    -- and all terms for `j > j₀` sum to `< 2^(n-1-j₀)`.
    have htail_lt : ∀ (X : Set (State × Label × State)),
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀.val < j.val),
          if (e i, HasTau.τ, e j) ∈ X then 2 ^ (n - 1 - j.val) else 0) <
        2 ^ (n - 1 - j₀.val) := by
      intro X
      let k := n - 1 - j₀.val
      have hle1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀.val < j.val),
          if (e i, HasTau.τ, e j) ∈ X then 2 ^ (n - 1 - j.val) else 0) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀.val < j.val), 2 ^ (n - 1 - j.val) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      have hsub_sum :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀.val < j.val), 2 ^ (n - 1 - j.val)) ≤
          ∑ m ∈ Finset.range k, 2 ^ m := by
        let g : Fin n → ℕ := fun j => n - 1 - j.val
        have hg_inj : Set.InjOn g ↑(Finset.univ.filter (fun j : Fin n => j₀.val < j.val)) := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          exact Fin.ext (by dsimp [g] at hab; omega)
        have hg_img : Finset.image g (Finset.univ.filter (fun j : Fin n => j₀.val < j.val)) ⊆
            Finset.range k := by
          intro m hm
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          have hj_gt := (Finset.mem_filter.mp hj).2
          have hj_lt := j.isLt
          exact Finset.mem_range.mpr (by dsimp [g, k]; omega)
        rw [← Finset.sum_image (fun a ha b hb hab => hg_inj ha hb hab)]
        exact Finset.sum_le_sum_of_subset hg_img
      have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range m, 2 ^ r < 2 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
      exact lt_of_le_of_lt (le_trans hle1 hsub_sum) (hgeom k)
    have hsplit : ∀ X : Set (State × Label × State),
        coverLexRank e i X =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j₀.val),
            if (e i, HasTau.τ, e j) ∈ X then 2 ^ (n - 1 - j.val) else 0) +
          (if (e i, HasTau.τ, e j₀) ∈ X then 2 ^ (n - 1 - j₀.val) else 0) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀.val < j.val),
            if (e i, HasTau.τ, e j) ∈ X then 2 ^ (n - 1 - j.val) else 0) := by
      intro X
      let P1 := Finset.univ.filter (fun j : Fin n => j.val < j₀.val)
      let P2 := Finset.univ.filter (fun j : Fin n => j₀.val < j.val)
      have hd1 : Disjoint P1 {j₀} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        omega
      have hd2 : Disjoint (P1 ∪ {j₀}) P2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hgt := (Finset.mem_filter.mp hj2).2
        rcases Finset.mem_union.mp hj1 with hlt | heq
        · have := (Finset.mem_filter.mp hlt).2; omega
        · have := Finset.mem_singleton.mp heq; subst this; omega
      have hunion : (P1 ∪ {j₀}) ∪ P2 = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true, P1, P2]
        rcases lt_trichotomy j.val j₀.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Fin.ext h))
        · exact Or.inr h
      unfold coverLexRank
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hpre_eq :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j₀.val),
          if (e i, HasTau.τ, e j) ∈ X₁ then 2 ^ (n - 1 - j.val) else 0) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < j₀.val),
          if (e i, HasTau.τ, e j) ∈ X₂ then 2 ^ (n - 1 - j.val) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hlt_eq j (Finset.mem_filter.mp hj).2]
    have ht1 := htail_lt X₁
    have ht2 := htail_lt X₂
    rw [hsplit X₁, hsplit X₂, hpre_eq] at hrank
    by_cases h1j : (e i, HasTau.τ, e j₀) ∈ X₁
    · have h2j : (e i, HasTau.τ, e j₀) ∉ X₂ := fun h2 => hj₀_diff ⟨fun _ => h2, fun _ => h1j⟩
      simp only [h1j, h2j, ↓reduceIte] at hrank
      omega
    · have h2j : (e i, HasTau.τ, e j₀) ∈ X₂ := by
        by_contra h2
        exact hj₀_diff ⟨fun h => absurd h h1j, fun h => absurd h h2⟩
      simp only [h1j, h2j, ↓reduceIte] at hrank
      omega
  ext ⟨u, α, q⟩
  constructor
  · intro hm
    rcases h₁ (u, α, q) hm with ⟨rfl, rfl⟩
    have := (hbits (e.symm q)).mp (by simpa using hm)
    simpa using this
  · intro hm
    rcases h₂ (u, α, q) hm with ⟨rfl, rfl⟩
    have := (hbits (e.symm q)).mpr (by simpa using hm)
    simpa using this

/-- The unique lexicographically minimal cover of `e i` in `M` w.r.t. a state ordering `e`. -/
noncomputable def lexMinCover {n : ℕ} (M : PointedLTS State Label) (x : SimKind)
    (e : Fin n ≃ State) (i : Fin n) : Set (State × Label × State) :=
  let _ := Classical.propDecidable
  have : Finite State := Finite.of_equiv (Fin n) e
  have hEx : ∃ r : ℕ, ∃ X, IsMinimalCover M x (e i) X ∧ coverLexRank e i X = r := by
    obtain ⟨X, hX⟩ := exists_isMinimalCover (L := M) (x := x) (p := e i)
    exact ⟨coverLexRank e i X, X, hX, rfl⟩
  (Nat.find_spec hEx).choose

theorem lexMinCover_spec {n : ℕ} (M : PointedLTS State Label) (x : SimKind)
    (e : Fin n ≃ State) (i : Fin n) :
    IsMinimalCover M x (e i) (lexMinCover M x e i) ∧
      ∀ X, IsMinimalCover M x (e i) X →
        coverLexRank e i (lexMinCover M x e i) ≤ coverLexRank e i X := by
  classical
  unfold lexMinCover
  have : Finite State := Finite.of_equiv (Fin n) e
  have hEx : ∃ r : ℕ, ∃ X, IsMinimalCover M x (e i) X ∧ coverLexRank e i X = r := by
    obtain ⟨X, hX⟩ := exists_isMinimalCover (L := M) (x := x) (p := e i)
    exact ⟨coverLexRank e i X, X, hX, rfl⟩
  have hspec := (Nat.find_spec hEx).choose_spec
  refine ⟨hspec.1, fun X hX => ?_⟩
  rw [hspec.2]
  exact Nat.find_min' hEx ⟨X, hX, rfl⟩

/-- Canonical-ordering minimal quotient remark (`main.tex:1153-1155`): given two reduced LTSs `M₁`,
`M₂` with state orderings `e₁ : Fin n ≃ State`, `e₂ : Fin n ≃ State'` whose induced bijection
`e₂ ∘ e₁⁻¹` is an isomorphism `M₁ ~ M₂`, selecting the lexicographically minimal cover at each
state yields isomorphic minimal quotients. -/
theorem canonicalMinQuotient_isIso {n : ℕ} {M₁ : PointedLTS State Label}
    {M₂ : PointedLTS State' Label} {x : SimKind}
    (hM₁ : IsReduced M₁ x) (hM₂ : IsReduced M₂ x)
    (e₁ : Fin n ≃ State) (e₂ : Fin n ≃ State')
    (hiso : PointedLTS.Iso M₁ M₂) (hcompat : hiso.toEquiv = e₁.symm.trans e₂) :
    PointedLTS.IsIso
      (removeAllCovered (saturateWithCovers M₁ (fun p => lexMinCover M₁ x e₁ (e₁.symm p))) x)
      (removeAllCovered (saturateWithCovers M₂ (fun p => lexMinCover M₂ x e₂ (e₂.symm p))) x) := by
  let X₁ : State → Set (State × Label × State) := fun p => lexMinCover M₁ x e₁ (e₁.symm p)
  let X₂ : State' → Set (State' × Label × State') := fun p => lexMinCover M₂ x e₂ (e₂.symm p)
  have hX₁ : ∀ p, IsMinimalCover M₁ x p (X₁ p) := fun p => by
    simpa [X₁] using (lexMinCover_spec M₁ x e₁ (e₁.symm p)).1
  have hX₂ : ∀ p, IsMinimalCover M₂ x p (X₂ p) := fun p => by
    simpa [X₂] using (lexMinCover_spec M₂ x e₂ (e₂.symm p)).1
  let hiso_inv : PointedLTS.Iso M₂ M₁ :=
    { toEquiv := hiso.toEquiv.symm
      map_init := by rw [← hiso.map_init, Equiv.symm_apply_apply]
      map_tr_iff := fun a α b => by
        simpa only [Equiv.apply_symm_apply] using
          (hiso.map_tr_iff (hiso.toEquiv.symm a) α (hiso.toEquiv.symm b)).symm }
  have hmap_e : ∀ i : Fin n, hiso.toEquiv (e₁ i) = e₂ i := by
    intro i
    rw [hcompat]
    simp
  have hmap_symm : ∀ i : Fin n, hiso_inv.toEquiv (e₂ i) = e₁ i := by
    intro i
    exact hiso.toEquiv.injective (by simp [hiso_inv, hmap_e i])
  let mapT : State × Label × State → State' × Label × State' :=
    fun t => (hiso.toEquiv t.1, t.2.1, hiso.toEquiv t.2.2)
  let mapT' : State' × Label × State' → State × Label × State :=
    fun t => (hiso_inv.toEquiv t.1, t.2.1, hiso_inv.toEquiv t.2.2)
  have hmap_inj : Function.Injective mapT := by
    intro ⟨a₁, α₁, b₁⟩ ⟨a₂, α₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨ha, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, hb⟩
    exact Prod.ext (hiso.toEquiv.injective ha) (Prod.ext rfl (hiso.toEquiv.injective hb))
  have hmap'_inj : Function.Injective mapT' := by
    intro ⟨a₁, α₁, b₁⟩ ⟨a₂, α₂, b₂⟩ h
    rcases Prod.mk.inj h with ⟨ha, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, hb⟩
    exact Prod.ext (hiso_inv.toEquiv.injective ha) (Prod.ext rfl (hiso_inv.toEquiv.injective hb))
  have hX_eq : ∀ i : Fin n, mapT '' lexMinCover M₁ x e₁ i = lexMinCover M₂ x e₂ i := by
    intro i
    have hspec₁ := lexMinCover_spec M₁ x e₁ i
    have hspec₂ := lexMinCover_spec M₂ x e₂ i
    have hcov₂ : IsCover M₂ x (e₂ i) (mapT '' lexMinCover M₁ x e₁ i) := by
      have hc := iso_isCover_map hiso (e₁ i) (lexMinCover M₁ x e₁ i) hspec₁.1.isCover
      rwa [hmap_e i] at hc
    have hcov₁ : IsCover M₁ x (e₁ i) (mapT' '' lexMinCover M₂ x e₂ i) := by
      have hc := iso_isCover_map hiso_inv (e₂ i) (lexMinCover M₂ x e₂ i) hspec₂.1.isCover
      rwa [hmap_symm i] at hc
    have hmin₂ : IsMinimalCover M₂ x (e₂ i) (mapT '' lexMinCover M₁ x e₁ i) := by
      rw [isMinimalCover_iff, isMinimalCoverOf_iff]
      refine ⟨(isCover_iff _ _ _ _).mp hcov₂, hspec₁.1.finite.image mapT, fun X' hX' hX'fin => ?_⟩
      have hX'1 := iso_isCover_map hiso_inv (e₂ i) X' ((isCover_iff _ _ _ _).mpr hX')
      rw [hmap_symm i] at hX'1
      have hle := hspec₁.1.card_le hX'1 (hX'fin.image mapT')
      change (lexMinCover M₁ x e₁ i).ncard ≤ (mapT' '' X').ncard at hle
      rw [Set.ncard_image_of_injective _ hmap'_inj] at hle
      rw [Set.ncard_image_of_injective _ hmap_inj]
      exact hle
    have hmin₁ : IsMinimalCover M₁ x (e₁ i) (mapT' '' lexMinCover M₂ x e₂ i) := by
      rw [isMinimalCover_iff, isMinimalCoverOf_iff]
      refine ⟨(isCover_iff _ _ _ _).mp hcov₁, hspec₂.1.finite.image mapT', fun X' hX' hX'fin => ?_⟩
      have hX'2 := iso_isCover_map hiso (e₁ i) X' ((isCover_iff _ _ _ _).mpr hX')
      rw [hmap_e i] at hX'2
      have hle := hspec₂.1.card_le hX'2 (hX'fin.image mapT)
      change (lexMinCover M₂ x e₂ i).ncard ≤ (mapT '' X').ncard at hle
      rw [Set.ncard_image_of_injective _ hmap_inj] at hle
      rw [Set.ncard_image_of_injective _ hmap'_inj]
      exact hle
    have hrank_map : ∀ X, coverLexRank e₂ i (mapT '' X) = coverLexRank e₁ i X := by
      intro X
      classical
      unfold coverLexRank
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (e₂ i, HasTau.τ, e₂ j) ∈ mapT '' X ↔ (e₁ i, HasTau.τ, e₁ j) ∈ X := by
        constructor
        · rintro ⟨t, htX, ht⟩
          have h1 : t = (e₁ i, HasTau.τ, e₁ j) := hmap_inj (by
            simpa [mapT, hmap_e i, hmap_e j] using ht)
          exact h1 ▸ htX
        · intro hmem
          exact ⟨(e₁ i, HasTau.τ, e₁ j), hmem, by simp [mapT, hmap_e i, hmap_e j]⟩
      simp only [hiff]
    have hrank_map' : ∀ X, coverLexRank e₁ i (mapT' '' X) = coverLexRank e₂ i X := by
      intro X
      classical
      unfold coverLexRank
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : (e₁ i, HasTau.τ, e₁ j) ∈ mapT' '' X ↔ (e₂ i, HasTau.τ, e₂ j) ∈ X := by
        constructor
        · rintro ⟨t, htX, ht⟩
          have h1 : t = (e₂ i, HasTau.τ, e₂ j) := hmap'_inj (by
            simpa [mapT', hmap_symm i, hmap_symm j] using ht)
          exact h1 ▸ htX
        · intro hmem
          exact ⟨(e₂ i, HasTau.τ, e₂ j), hmem, by simp [mapT', hmap_symm i, hmap_symm j]⟩
      simp only [hiff]
    have hle1 : coverLexRank e₂ i (lexMinCover M₂ x e₂ i) ≤
        coverLexRank e₂ i (mapT '' lexMinCover M₁ x e₁ i) := hspec₂.2 _ hmin₂
    have hle2 : coverLexRank e₁ i (lexMinCover M₁ x e₁ i) ≤
        coverLexRank e₁ i (mapT' '' lexMinCover M₂ x e₂ i) := hspec₁.2 _ hmin₁
    rw [hrank_map] at hle1
    rw [hrank_map'] at hle2
    have hrank_eq : coverLexRank e₂ i (mapT '' lexMinCover M₁ x e₁ i) =
        coverLexRank e₂ i (lexMinCover M₂ x e₂ i) := by
      rw [hrank_map]
      omega
    exact coverLexRank_injective e₂ i
      (fun t ht => ⟨(hcov₂.mem_spec ht).1, (hcov₂.mem_spec ht).2.1⟩)
      (fun t ht => ⟨(hspec₂.1.isCover.mem_spec ht).1, (hspec₂.1.isCover.mem_spec ht).2.1⟩) hrank_eq
  refine (PointedLTS.isIso_iff _ _).mpr ⟨{
    toEquiv := hiso.toEquiv
    map_init := by
      rw [removeAllCovered_init, removeAllCovered_init,
        saturateWithCovers_init, saturateWithCovers_init]
      exact hiso.map_init
    map_tr_iff := fun p α q => by
      rw [removeAllCovered_saturateWithCovers_tr_iff hM₁ hX₁,
        removeAllCovered_saturateWithCovers_tr_iff hM₂ hX₂,
        hiso.map_tr_iff, iso_coverable_iff hiso p q α]
      have hX_iff : (p, α, q) ∈ X₁ p ↔
          (hiso.toEquiv p, α, hiso.toEquiv q) ∈ X₂ (hiso.toEquiv p) := by
        have hpe : e₂.symm (hiso.toEquiv p) = e₁.symm p := by
          rw [hcompat]
          simp
        dsimp only [X₁, X₂]
        rw [hpe, ← hX_eq (e₁.symm p)]
        exact ⟨fun h => ⟨(p, α, q), h, rfl⟩,
          fun ⟨t, ht, hteq⟩ => by
            have hteq' : mapT t = mapT (p, α, q) := hteq
            exact hmap_inj hteq' ▸ ht⟩
      rw [hX_iff] }⟩

end MinQuotientAlg

/-! ### Example `eg:cover1` (`main.tex:907-945`) and Non-Vacuity Witnesses -/

section ExamplesAndWitnesses

/-- Action alphabet for Example `eg:cover1` (`main.tex:931-936`): `τ`, `b`, `a₁`, `a₂`, `a₃`, `a₄`.
-/
inductive CoverExAction where
  | tau
  | b
  | a1
  | a2
  | a3
  | a4
  deriving DecidableEq, Repr

instance : HasTau CoverExAction := ⟨.tau⟩

private theorem coverExAction_finite : Finite CoverExAction := by
  let f : CoverExAction → Fin 6
    | .tau => 0 | .b => 1 | .a1 => 2 | .a2 => 3 | .a3 => 4 | .a4 => 5
  refine Finite.of_injective f ?_
  intro a c h
  cases a <;> cases c <;> first | rfl | exact absurd h (by decide)

/-- The 5-state LTS of Example `eg:cover1` (`main.tex:907-945`):
`0 = u`, `1 = s₁`, `2 = s₂`, `3 = s₃`, `4 = ⊥`. -/
def coverExampleLTS : PointedLTS (Fin 5) CoverExAction where
  init := 0
  Tr
    | 0, .b, 1 | 0, .b, 2 | 0, .b, 3 => True
    | 0, .a1, 4 | 0, .a2, 4 | 0, .a3, 4 | 0, .a4, 4 | 0, .tau, 4 => True
    | 1, .a1, 4 | 1, .a2, 4 | 1, .tau, 4 => True
    | 2, .a2, 4 | 2, .a3, 4 | 2, .tau, 4 => True
    | 3, .a3, 4 | 3, .a4, 4 | 3, .tau, 4 => True
    | _, _, _ => False

private theorem coverExample_deadlock (α : CoverExAction) (t : Fin 5) :
    ¬ coverExampleLTS.Tr 4 α t := by
  intro h; exact h

/-- In Example `eg:cover1` (`main.tex:907-945`), each `sᵢ` (`i = 1, 2, 3`) satisfies `sᵢ ⊏_x u`,
and `{(u, τ, s₁), (u, τ, s₃)}` covers all five `u →^α ⊥` transitions while adding only two
transitions, whereas adding `(u, τ, s₂)` covers only three (`a₂, a₃, τ`). -/
theorem coverExample_strict_and_cover (x : SimKind) :
    SimStrict coverExampleLTS.toLTS x 1 0 ∧
    SimStrict coverExampleLTS.toLTS x 2 0 ∧
    SimStrict coverExampleLTS.toLTS x 3 0 ∧
    {(0, CoverExAction.a1, 4), (0, CoverExAction.a2, 4), (0, CoverExAction.a3, 4),
      (0, CoverExAction.a4, 4), (0, CoverExAction.tau, 4)} ⊆
        CoverableBy coverExampleLTS x 0 1 ∪ CoverableBy coverExampleLTS x 0 3 ∧
    (0, CoverExAction.a1, 4) ∉ CoverableBy coverExampleLTS x 0 2 ∧
    (0, CoverExAction.a4, 4) ∉ CoverableBy coverExampleLTS x 0 2 := by
  have hle_i : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 → SimPreorder coverExampleLTS.toLTS x i 0 := by
    intro i hi
    let R : Fin 5 → Fin 5 → Prop := fun a b => (a = i ∧ b = 0) ∨ a = 4
    have hweak : IsWeakSimulation coverExampleLTS.toLTS R := by
      rw [isWeakSimulation_iff]
      intro a b hab α a' htr
      rcases hab with ⟨rfl, rfl⟩ | rfl
      · rcases hi with rfl | rfl | rfl
        · cases α <;> fin_cases a' <;> first | exact False.elim htr |
            exact ⟨4, STr.single (by trivial), Or.inr rfl⟩
        · cases α <;> fin_cases a' <;> first | exact False.elim htr |
            exact ⟨4, STr.single (by trivial), Or.inr rfl⟩
        · cases α <;> fin_cases a' <;> first | exact False.elim htr |
            exact ⟨4, STr.single (by trivial), Or.inr rfl⟩
      · exact False.elim (coverExample_deadlock α a' htr)
    have hsim : IsSim coverExampleLTS.toLTS x R := by
      cases x with
      | weakSim => exact (isSim_weakSim_iff _ _).mpr hweak
      | coupledSim =>
        rw [isSim_coupledSim_iff, isCoupledSimulation_iff]
        refine ⟨hweak, fun a b hab => ?_⟩
        rcases hab with ⟨rfl, rfl⟩ | rfl
        · exact ⟨4, Relation.ReflTransGen.single (by trivial), Or.inr rfl⟩
        · fin_cases b
          · exact ⟨4, Relation.ReflTransGen.single (by trivial), Or.inr rfl⟩
          · exact ⟨4, Relation.ReflTransGen.single (by trivial), Or.inr rfl⟩
          · exact ⟨4, Relation.ReflTransGen.single (by trivial), Or.inr rfl⟩
          · exact ⟨4, Relation.ReflTransGen.single (by trivial), Or.inr rfl⟩
          · exact ⟨4, τSTr.refl, Or.inr rfl⟩
    exact (simPreorder_iff _ _ _ _).mpr ⟨R, hsim, Or.inl ⟨rfl, rfl⟩⟩
  have hnot_i : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 3 → ¬ SimPreorder coverExampleLTS.toLTS x 0 i := by
    intro i hi h0i
    obtain ⟨q, hq, _⟩ := (isSim_simPreorder coverExampleLTS.toLTS x).isWeakSimulation.step h0i
      (by trivial : coverExampleLTS.Tr 0 .b 1)
    rcases (sTr_ne_tau_iff coverExampleLTS.toLTS (by decide : CoverExAction.b ≠ HasTau.τ)).mp hq
      with ⟨r₁, r₂, hir₁, hr₁r₂, _⟩
    have hr₁_ne0 : r₁ ≠ 0 := by
      have aux : ∀ a c : Fin 5, coverExampleLTS.toLTS.τSTr a c → a ≠ 0 → c ≠ 0 := by
        intro a c h ha
        induction h with
        | refl => exact ha
        | @tail mid _ _ hstep _ =>
          intro h0
          subst h0
          fin_cases mid <;> exact hstep
      exact aux i r₁ hir₁ (by rcases hi with rfl | rfl | rfl <;> decide)
    fin_cases r₁
    · exact hr₁_ne0 rfl
    · fin_cases r₂ <;> exact hr₁r₂
    · fin_cases r₂ <;> exact hr₁r₂
    · fin_cases r₂ <;> exact hr₁r₂
    · exact coverExample_deadlock .b r₂ hr₁r₂
  have h10 : SimStrict coverExampleLTS.toLTS x 1 0 :=
    (simStrict_iff _ _ _ _).mpr ⟨hle_i 1 (Or.inl rfl), hnot_i 1 (Or.inl rfl)⟩
  have h20 : SimStrict coverExampleLTS.toLTS x 2 0 :=
    (simStrict_iff _ _ _ _).mpr ⟨hle_i 2 (Or.inr (Or.inl rfl)), hnot_i 2 (Or.inr (Or.inl rfl))⟩
  have h30 : SimStrict coverExampleLTS.toLTS x 3 0 :=
    (simStrict_iff _ _ _ _).mpr ⟨hle_i 3 (Or.inr (Or.inr rfl)), hnot_i 3 (Or.inr (Or.inr rfl))⟩
  have hcov_step : ∀ (s : Fin 5) (α : CoverExAction),
      coverExampleLTS.Tr 0 α 4 → coverExampleLTS.Tr s α 4 → s ≠ 0 →
      (0, α, 4) ∈ CoverableBy coverExampleLTS x 0 s := by
    intro s α h04 hs4 hs0
    refine (mem_coverableBy_iff coverExampleLTS x 0 s (0, α, 4)).mpr ⟨rfl, h04, ?_⟩
    refine (isCovered_iff (saturateStep coverExampleLTS 0 s).toLTS x 0 α 4).mpr
      ⟨s, 4, (coveredBy_iff (saturateStep coverExampleLTS 0 s).toLTS x 0 4 s 4 α).mpr ?_⟩
    exact ⟨(saturateStep_tr_iff coverExampleLTS 0 s 0 4 α).mpr (Or.inl h04),
      (saturateStep_tr_iff coverExampleLTS 0 s s 4 α).mpr (Or.inl hs4),
      Relation.ReflTransGen.single
        ((saturateStep_tr_iff coverExampleLTS 0 s 0 s HasTau.τ).mpr (Or.inr ⟨rfl, rfl, rfl⟩)),
      simPreorder_refl _ x 4,
      fun h => hs0 (Prod.mk.inj h).1.symm⟩
  have hnot_cov_2 : ∀ α : CoverExAction, α = .a1 ∨ α = .a4 →
      (0, α, 4) ∉ CoverableBy coverExampleLTS x 0 2 := by
    intro α hα hmem
    obtain ⟨r', q', hcb⟩ := (isCovered_iff (saturateStep coverExampleLTS 0 2).toLTS x 0 α 4).mp
      ((mem_coverableBy_iff coverExampleLTS x 0 2 (0, α, 4)).mp hmem).2.2
    rcases (coveredBy_iff (saturateStep coverExampleLTS 0 2).toLTS x 0 4 r' q' α).mp hcb with
      ⟨_, hr'q', h0r', _, hne⟩
    have hr'_in : r' = 0 ∨ r' = 2 ∨ r' = 4 := by
      have aux : ∀ a c : Fin 5, (saturateStep coverExampleLTS 0 2).toLTS.τSTr a c →
          (a = 0 ∨ a = 2 ∨ a = 4) → (c = 0 ∨ c = 2 ∨ c = 4) := by
        intro a c h ha
        induction h with
        | refl => exact ha
        | @tail _ dst _ hstep ih =>
          rcases (saturateStep_tr_iff coverExampleLTS 0 2 _ _ HasTau.τ).mp hstep with
            hL | ⟨rfl, _, rfl⟩
          · rcases ih with rfl | rfl | rfl
            · fin_cases dst <;> first | exact False.elim hL | exact Or.inr (Or.inr rfl)
            · fin_cases dst <;> first | exact False.elim hL | exact Or.inr (Or.inr rfl)
            · exact False.elim (coverExample_deadlock .tau _ hL)
          · exact Or.inr (Or.inl rfl)
      exact aux 0 r' h0r' (Or.inl rfl)
    rcases (saturateStep_tr_iff coverExampleLTS 0 2 r' q' α).mp hr'q' with hL | ⟨_, hτ, _⟩
    · rcases hr'_in with rfl | rfl | rfl
      · rcases hα with rfl | rfl <;> fin_cases q' <;>
          first | exact False.elim hL | exact hne rfl
      · rcases hα with rfl | rfl <;> fin_cases q' <;> exact hL
      · exact coverExample_deadlock α q' hL
    · rcases hα with rfl | rfl <;> exact absurd hτ (by decide)
  refine ⟨h10, h20, h30, ?_, hnot_cov_2 .a1 (Or.inl rfl), hnot_cov_2 .a4 (Or.inr rfl)⟩
  intro t ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hcov_step 1 .a1 (by trivial) (by trivial) (by decide))
  · exact Or.inl (hcov_step 1 .a2 (by trivial) (by trivial) (by decide))
  · exact Or.inr (hcov_step 3 .a3 (by trivial) (by trivial) (by decide))
  · exact Or.inr (hcov_step 3 .a4 (by trivial) (by trivial) (by decide))
  · exact Or.inl (hcov_step 1 .tau (by trivial) (by trivial) (by decide))

/-- Non-degenerate joint-hypothesis witness for Theorems `thm:can`, `thm:min`, and Corollary
`minquotient`: `coverExampleLTS` is a 5-state non-trivial finite LTS whose canonical and minimal
quotients satisfy all hypotheses and conclusions of Algorithms 1 and 2. -/
theorem nonvacuity_algorithms_witness (x : SimKind) :
    ∃ L : PointedLTS (Fin 5) CoverExAction,
      L.IsFinite ∧
      L.stateCount = 5 ∧
      LTSEquiv (canQuotient L x) L x ∧
      IsReduced (canQuotient L x) x ∧
      LTSEquiv (minQuotient L x) L x ∧
      IsMinimal (minQuotient L x) x ∧
      (minQuotient L x).SizeLe L := by
  have : Finite CoverExAction := coverExAction_finite
  have hfin : coverExampleLTS.IsFinite := ⟨inferInstance, Set.toFinite _⟩
  exact ⟨coverExampleLTS, hfin,
    by rw [PointedLTS.stateCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin],
    canQuotient_ltsEquiv hfin x,
    canQuotient_isReduced hfin x,
    minQuotient_ltsEquiv hfin x,
    minQuotient_isMinimal hfin x,
    minQuotient_sizeLe hfin x⟩

end ExamplesAndWitnesses

end

end Papers.arxiv_2606_21450
