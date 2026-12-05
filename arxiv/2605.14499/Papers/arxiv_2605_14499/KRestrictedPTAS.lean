module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.KRestrictedLocalSearch
public import Papers.arxiv_2605_14499.APXHardnessDefs
public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import Mathlib.Data.Finset.Card

/-!
# PTAS for Unweighted Hitting Set on `k`-Restricted Instances (Section 5, Theorem `thm:krestrict`)

Formalizes Theorem `thm:krestrict` (`main.tex:928-936`) of Rajiv Raman, Siddhartha Sarkar, and
Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted Points" (`arXiv:2605.14499`), as a
genuine `Cslib.Complexity.NPOptimizationProblem.PTAS` entirely under standard Lean axioms.

## Main definitions

- `DiscreteVertSeg`, `encDiscreteVertSeg`: discrete vertical segment `(x, (y₁, y₂))` and its
  standard binary encoding.
- `DiscreteAxisData`, `encDiscreteAxisData`, `ValidKRestricted`, `KRestrictedInput`: discrete
  `k`-restricted axis-parallel hitting-set instances and their standard binary encoding.
- `kRestrictedHittingSetProblem`: the `k`-restricted unweighted minimum hitting set problem as a
  Cslib `NPOptimizationProblem`.
- `localSearchSolver`: polynomial-time `t`-local search solver iterating swap improvements.

## Main results

- `kRestrictedHittingSetProblem_PTAS` (Theorem `thm:krestrict`): for every fixed `k : ℕ`,
  `kRestrictedHittingSetProblem k` admits a polynomial-time approximation scheme (`PTAS`).
-/

public section

namespace Papers.arxiv_2605_14499

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Discrete `k`-restricted hitting set carrier and `NPOptimizationProblem` -/

/-- A discrete vertical segment `(x, (y₁, y₂))` representing `{x} × [y₁, y₂]`. -/
public abbrev DiscreteVertSeg : Type := ℕ × (ℕ × ℕ)

/-- Standard binary encoding of a discrete vertical segment. -/
public abbrev encDiscreteVertSeg : DiscreteVertSeg ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Raw data `(P, (H, V))` for a discrete unweighted axis-parallel hitting set instance. -/
public abbrev DiscreteAxisData : Type :=
  List DiscretePt × (List DiscreteHorSeg × List DiscreteVertSeg)

/-- Standard binary encoding of raw discrete axis-parallel hitting set data. -/
public abbrev encDiscreteAxisData : DiscreteAxisData ↪ List Bool :=
  encPair (encList encDiscretePt)
    (encPair (encList encDiscreteHorSeg) (encList encDiscreteVertSeg))

/-- Boolean test that point `p` lies on discrete vertical segment `v`. -/
@[expose] def discretePtHitsVertSeg (p : DiscretePt) (v : DiscreteVertSeg) : Bool :=
  decide (p.1 = v.1 ∧ v.2.1 ≤ p.2 ∧ p.2 ≤ v.2.2)

/-- Boolean test that discrete horizontal segment `h` intersects discrete vertical segment `v`. -/
@[expose] def discreteHorIntersectsVert (h : DiscreteHorSeg) (v : DiscreteVertSeg) : Bool :=
  decide (h.2.1 ≤ v.1 ∧ v.1 ≤ h.2.2 ∧ v.2.1 ≤ h.1 ∧ h.1 ≤ v.2.2)

/-- Validity predicate for a discrete `k`-restricted axis-parallel hitting set instance:
the point list is duplicate-free, every segment has ordered endpoints and contains at least one
input point, and the segment family is `k`-restricted (`main.tex:852-857`). -/
@[expose] def ValidKRestricted (k : ℕ) (d : DiscreteAxisData) : Prop :=
  d.1.Nodup ∧
  (∀ h ∈ d.2.1, h.2.1 ≤ h.2.2 ∧ ∃ p ∈ d.1, discretePtHitsHorSeg p h = true) ∧
  (∀ v ∈ d.2.2, v.2.1 ≤ v.2.2 ∧ ∃ p ∈ d.1, discretePtHitsVertSeg p v = true) ∧
  (∀ h ∈ d.2.1,
    ∃ X : Finset ℕ, X.card ≤ k ∧ ∀ v ∈ d.2.2, discreteHorIntersectsVert h v = true → v.1 ∈ X) ∧
  (∀ v ∈ d.2.2,
    ∃ Y : Finset ℕ, Y.card ≤ k ∧ ∀ h ∈ d.2.1, discreteHorIntersectsVert h v = true → h.1 ∈ Y)

/-- Valid discrete `k`-restricted axis-parallel hitting set input. -/
public abbrev KRestrictedInput (k : ℕ) : Type :=
  { d : DiscreteAxisData // ValidKRestricted k d }

/-- Standard binary encoding of `KRestrictedInput k`. -/
public abbrev encKRestricted (k : ℕ) : KRestrictedInput k ↪ List Bool :=
  (Function.Embedding.subtype (ValidKRestricted k)).trans encDiscreteAxisData

/-- Whether a list of discrete points `sol` hits every horizontal and vertical segment in `d`. -/
@[expose] def IsDiscreteAxisHittingSet (d : DiscreteAxisData) (sol : List DiscretePt) : Prop :=
  (∀ h ∈ d.2.1, ∃ p ∈ sol, discretePtHitsHorSeg p h = true) ∧
  (∀ v ∈ d.2.2, ∃ p ∈ sol, discretePtHitsVertSeg p v = true)

/-- Boolean checker for `IsDiscreteAxisHittingSet`. -/
@[expose] def isDiscreteAxisHittingSetBool (d : DiscreteAxisData)
    (sol : List DiscretePt) : Bool :=
  (d.2.1.all fun h => sol.any fun p => discretePtHitsHorSeg p h) &&
  (d.2.2.all fun v => sol.any fun p => discretePtHitsVertSeg p v)

/-- `isDiscreteAxisHittingSetBool` decides `IsDiscreteAxisHittingSet`. -/
theorem isDiscreteAxisHittingSetBool_eq_true (d : DiscreteAxisData) (sol : List DiscretePt) :
    isDiscreteAxisHittingSetBool d sol = true ↔ IsDiscreteAxisHittingSet d sol := by
  simp only [isDiscreteAxisHittingSetBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    IsDiscreteAxisHittingSet]

/-- Embed a discrete point into `ℝ × ℝ`. -/
@[expose] def discretePtToReal (p : DiscretePt) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- `discretePtToReal` is injective. -/
theorem discretePtToReal_injective : Function.Injective discretePtToReal := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)

/-- Image of a list of discrete points in `Finset (ℝ × ℝ)`. -/
noncomputable def toRealPtSet (sol : List DiscretePt) : Finset (ℝ × ℝ) := by
  classical
  exact sol.toFinset.image discretePtToReal

/-- Cardinality of `toRealPtSet sol` equals `sol.length` when `sol.Nodup`. -/
theorem card_toRealPtSet_eq_length {sol : List DiscretePt} (hnd : sol.Nodup) :
    (toRealPtSet sol).card = sol.length := by
  classical
  unfold toRealPtSet
  rw [Finset.card_image_of_injective _ discretePtToReal_injective, List.toFinset_card_of_nodup hnd]

/-- Embed a valid discrete `k`-restricted input into `AxisParallelInstance` with unit weights. -/
noncomputable def KRestrictedInput.toRealInstance {k : ℕ}
    (a : KRestrictedInput k) : AxisParallelInstance := by
  classical
  exact
    { points := toRealPtSet a.1.1
      weight := fun _ => 1
      weight_nonneg := fun _ _ => zero_le_one
      horSegs := a.1.2.1.toFinset.attach.image fun h =>
        ⟨(h.1.1 : ℝ), (h.1.2.1 : ℝ), (h.1.2.2 : ℝ),
          Nat.cast_le.mpr (a.2.2.1 h.1 (List.mem_toFinset.mp h.2)).1⟩
      vertSegs := a.1.2.2.toFinset.attach.image fun v =>
        ⟨(v.1.1 : ℝ), (v.1.2.1 : ℝ), (v.1.2.2 : ℝ),
          Nat.cast_le.mpr (a.2.2.2.1 v.1 (List.mem_toFinset.mp v.2)).1⟩
      hor_nonempty := by
        intro s hs
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
        rcases hs with ⟨h, hh, rfl⟩
        obtain ⟨_, p, hp, hhit⟩ := a.2.2.1 h (List.mem_toFinset.mp hh)
        rw [discretePtHitsHorSeg_eq_true] at hhit
        refine ⟨discretePtToReal p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, ?_⟩
        exact ⟨by dsimp only [discretePtToReal]; exact_mod_cast hhit.1,
          by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.1,
          by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.2⟩
      vert_nonempty := by
        intro s hs
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
        rcases hs with ⟨v, hv, rfl⟩
        obtain ⟨_, p, hp, hhit⟩ := a.2.2.2.1 v (List.mem_toFinset.mp hv)
        simp only [discretePtHitsVertSeg, decide_eq_true_eq] at hhit
        refine ⟨discretePtToReal p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, ?_⟩
        exact ⟨by dsimp only [discretePtToReal]; exact_mod_cast hhit.1,
          by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.1,
          by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.2⟩ }

/-- The real embedding of a `KRestrictedInput k` is `k`-restricted. -/
theorem KRestrictedInput.toRealInstance_isKRestricted {k : ℕ} (a : KRestrictedInput k) :
    IsKRestricted a.toRealInstance k := by
  classical
  rw [isKRestricted_iff]
  constructor
  · intro s hs
    simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs
    rcases hs with ⟨h, hh, rfl⟩
    obtain ⟨X, hXcard, hXcov⟩ := a.2.2.2.2.1 h (List.mem_toFinset.mp hh)
    refine ⟨X.image (Nat.cast : ℕ → ℝ), Finset.card_image_le.trans hXcard, fun s' hs' hint => ?_⟩
    simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs'
    rcases hs' with ⟨v, hv, rfl⟩
    have hdis : discreteHorIntersectsVert h v = true := by
      simp only [discreteHorIntersectsVert, decide_eq_true_eq]
      rcases (HorSeg.intersectsVert_iff _ _).mp hint with ⟨p, ⟨hpy, hpx1, hpx2⟩, ⟨hpx, hpy1, hpy2⟩⟩
      dsimp only at hpy hpx1 hpx2 hpx hpy1 hpy2
      rw [hpx] at hpx1 hpx2
      rw [hpy] at hpy1 hpy2
      exact ⟨Nat.cast_le.mp hpx1, Nat.cast_le.mp hpx2,
        Nat.cast_le.mp hpy1, Nat.cast_le.mp hpy2⟩
    exact Finset.mem_image.mpr ⟨v.1, hXcov v (List.mem_toFinset.mp hv) hdis, rfl⟩
  · intro s hs
    simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs
    rcases hs with ⟨v, hv, rfl⟩
    obtain ⟨Y, hYcard, hYcov⟩ := a.2.2.2.2.2 v (List.mem_toFinset.mp hv)
    refine ⟨Y.image (Nat.cast : ℕ → ℝ), Finset.card_image_le.trans hYcard, fun s' hs' hint => ?_⟩
    simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hs'
    rcases hs' with ⟨h, hh, rfl⟩
    have hdis : discreteHorIntersectsVert h v = true := by
      simp only [discreteHorIntersectsVert, decide_eq_true_eq]
      rcases (HorSeg.intersectsVert_iff _ _).mp hint with ⟨p, ⟨hpy, hpx1, hpx2⟩, ⟨hpx, hpy1, hpy2⟩⟩
      dsimp only at hpy hpx1 hpx2 hpx hpy1 hpy2
      rw [hpx] at hpx1 hpx2
      rw [hpy] at hpy1 hpy2
      exact ⟨Nat.cast_le.mp hpx1, Nat.cast_le.mp hpx2,
        Nat.cast_le.mp hpy1, Nat.cast_le.mp hpy2⟩
    exact Finset.mem_image.mpr ⟨h.1, hYcov h (List.mem_toFinset.mp hh) hdis, rfl⟩

/-- Bridge between discrete hitting sets and real `AxisParallelInstance.IsHittingSet`. -/
theorem KRestrictedInput.isHittingSet_toRealPtSet_iff {k : ℕ} (a : KRestrictedInput k)
    {sol : List DiscretePt} (hsub : ∀ p ∈ sol, p ∈ a.1.1) :
    a.toRealInstance.IsHittingSet (toRealPtSet sol) ↔ IsDiscreteAxisHittingSet a.1 sol := by
  classical
  rw [AxisParallelInstance.isHittingSet_iff]
  have hpts : toRealPtSet sol ⊆ a.toRealInstance.points := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp)), rfl⟩
  constructor
  · rintro ⟨_, hH, hV⟩
    refine ⟨fun h hh => ?_, fun v hv => ?_⟩
    · have hs :
          (⟨(h.1 : ℝ), (h.2.1 : ℝ), (h.2.2 : ℝ),
            Nat.cast_le.mpr (a.2.2.1 h hh).1⟩ : HorSeg) ∈ a.toRealInstance.horSegs := by
        simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact ⟨h, List.mem_toFinset.mpr hh, rfl⟩
      obtain ⟨q, hq, hcont⟩ := hH _ hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, List.mem_toFinset.mp hp, ?_⟩
      rw [discretePtHitsHorSeg_eq_true]
      exact ⟨Nat.cast_injective hcont.1, Nat.cast_le.mp hcont.2.1, Nat.cast_le.mp hcont.2.2⟩
    · have hs :
          (⟨(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ),
            Nat.cast_le.mpr (a.2.2.2.1 v hv).1⟩ : VertSeg) ∈ a.toRealInstance.vertSegs := by
        simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists]
        exact ⟨v, List.mem_toFinset.mpr hv, rfl⟩
      obtain ⟨q, hq, hcont⟩ := hV _ hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, List.mem_toFinset.mp hp, ?_⟩
      simp only [discretePtHitsVertSeg, decide_eq_true_eq]
      exact ⟨Nat.cast_injective hcont.1, Nat.cast_le.mp hcont.2.1, Nat.cast_le.mp hcont.2.2⟩
  · rintro ⟨hH, hV⟩
    refine ⟨hpts, fun s hs => ?_, fun s hs => ?_⟩
    · simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hs
      rcases hs with ⟨h, hh, rfl⟩
      obtain ⟨p, hp, hhit⟩ := hH h (List.mem_toFinset.mp hh)
      rw [discretePtHitsHorSeg_eq_true] at hhit
      refine ⟨discretePtToReal p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, ?_⟩
      exact ⟨by dsimp only [discretePtToReal]; exact_mod_cast hhit.1,
        by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.1,
        by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.2⟩
    · simp only [KRestrictedInput.toRealInstance, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hs
      rcases hs with ⟨v, hv, rfl⟩
      obtain ⟨p, hp, hhit⟩ := hV v (List.mem_toFinset.mp hv)
      simp only [discretePtHitsVertSeg, decide_eq_true_eq] at hhit
      refine ⟨discretePtToReal p, Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, ?_⟩
      exact ⟨by dsimp only [discretePtToReal]; exact_mod_cast hhit.1,
        by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.1,
        by dsimp only [discretePtToReal]; exact_mod_cast hhit.2.2⟩

/-! ### 2. Polynomial-time feasibility checker and `kRestrictedHittingSetProblem` -/

private theorem computableInPolyTime_discretePtHitsVertSeg :
    ComputableInPolyTime (fun q : DiscreteVertSeg × DiscretePt => discretePtHitsVertSeg q.2 q.1)
      (encPair encDiscreteVertSeg encDiscretePt) encBool := by
  have hq1 : ComputableInPolyTime (fun q : DiscreteVertSeg × DiscretePt => q.1)
      (encPair encDiscreteVertSeg encDiscretePt) encDiscreteVertSeg := ComputableInPolyTime.fst _ _
  have hq2 : ComputableInPolyTime (fun q : DiscreteVertSeg × DiscretePt => q.2)
      (encPair encDiscreteVertSeg encDiscretePt) encDiscretePt := ComputableInPolyTime.snd _ _
  have he1 := ComputableInPolyTime.decide_eq' hq2.fst' hq1.fst'
  have he2 := ComputableInPolyTime.binary_le' hq1.snd'.fst' hq2.snd'
  have he3 := ComputableInPolyTime.binary_le' hq2.snd' hq1.snd'.snd'
  have h23 : ComputableInPolyTime
      (fun a : DiscreteVertSeg × DiscretePt => decide (a.1.2.1 ≤ a.2.2 ∧ a.2.2 ≤ a.1.2.2))
      (encPair encDiscreteVertSeg encDiscretePt) encBool := by
    simpa only [Bool.decide_and, Function.comp_def] using
      ComputableInPolyTime.bool_and.comp (he2.prod he3)
  simpa only [discretePtHitsVertSeg, Bool.decide_and, Function.comp_def] using
    ComputableInPolyTime.bool_and.comp (he1.prod h23)

private theorem computableInPolyTime_isDiscreteAxisHittingSetBool :
    ComputableInPolyTime
      (fun p : DiscreteAxisData × List DiscretePt => isDiscreteAxisHittingSetBool p.1 p.2)
      (encPair encDiscreteAxisData (encList encDiscretePt)) encBool := by
  let encP := encPair encDiscreteAxisData (encList encDiscretePt)
  have hd : ComputableInPolyTime (fun p : DiscreteAxisData × List DiscretePt => p.1)
      encP encDiscreteAxisData := ComputableInPolyTime.fst _ _
  have hsol : ComputableInPolyTime (fun p : DiscreteAxisData × List DiscretePt => p.2)
      encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
  have hH : ComputableInPolyTime
      (fun p : DiscreteAxisData × List DiscretePt =>
        p.1.2.1.all fun h => p.2.any fun x => discretePtHitsHorSeg x h) encP encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List DiscretePt × DiscreteHorSeg =>
        q.1.any fun x => discretePtHitsHorSeg x q.2)
      (ComputableInPolyTime.anyWith computableInPolyTime_discretePtHitsHorSeg
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))
      hsol hd.snd'.fst'
  have hV : ComputableInPolyTime
      (fun p : DiscreteAxisData × List DiscretePt =>
        p.1.2.2.all fun v => p.2.any fun x => discretePtHitsVertSeg x v) encP encBool :=
    ComputableInPolyTime.allWith
      (test := fun q : List DiscretePt × DiscreteVertSeg =>
        q.1.any fun x => discretePtHitsVertSeg x q.2)
      (ComputableInPolyTime.anyWith computableInPolyTime_discretePtHitsVertSeg
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))
      hsol hd.snd'.snd'
  unfold isDiscreteAxisHittingSetBool
  exact ComputableInPolyTime.bool_and.comp (hH.prod hV)

/-- Unweighted minimum hitting set for `k`-restricted axis-parallel segments formalized as a
Cslib `NPOptimizationProblem` (minimization). -/
@[expose] noncomputable def kRestrictedHittingSetProblem (k : ℕ) :
    NPOptimizationProblem (encKRestricted k) (encList encDiscretePt) where
  Feasible a sol :=
    sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧ IsDiscreteAxisHittingSet a.1 sol
  exists_feasible a :=
    ⟨a.1.1, a.2.1, fun _ hp => hp,
      ⟨fun h hh => (a.2.2.1 h hh).2, fun v hv => (a.2.2.2.1 v hv).2⟩⟩
  feasible_mem_P := by
    rw [mem_P]
    let dec : KRestrictedInput k × List DiscretePt → Bool := fun p =>
      (p.2.all fun x => decide (p.2.count x = 1)) &&
      (p.2.all fun x => decide (x ∈ p.1.1.1)) &&
      isDiscreteAxisHittingSetBool p.1.1 p.2
    refine ⟨dec, ?_, ?_⟩
    · let encP := encPair (encKRestricted k) (encList encDiscretePt)
      have hval : ComputableInPolyTime (fun p : KRestrictedInput k × List DiscretePt => p.1.1)
          encP encDiscreteAxisData :=
        (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
      have hsol : ComputableInPolyTime (fun p : KRestrictedInput k × List DiscretePt => p.2)
          encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
      have h1 : ComputableInPolyTime
          (fun p : KRestrictedInput k × List DiscretePt =>
            p.2.all fun x => decide (p.2.count x = 1)) encP encBool :=
        ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.1.count q.2 = 1))
          (ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst _ _)
              (ComputableInPolyTime.snd _ _))
            (ComputableInPolyTime.const 1))
          hsol hsol
      have h2 : ComputableInPolyTime
          (fun p : KRestrictedInput k × List DiscretePt =>
            p.2.all fun x => decide (x ∈ p.1.1.1)) encP encBool :=
        ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.2 ∈ q.1))
          (ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))
          hval.fst' hsol
      have h3 : ComputableInPolyTime
          (fun p : KRestrictedInput k × List DiscretePt => isDiscreteAxisHittingSetBool p.1.1 p.2)
          encP encBool :=
        computableInPolyTime_isDiscreteAxisHittingSetBool.comp (hval.prod hsol)
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
    · intro ⟨a, sol⟩
      change (sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧ IsDiscreteAxisHittingSet a.1 sol) ↔
        dec (a, sol) = true
      rw [list_nodup_iff_all_count_one]
      simp only [dec, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        isDiscreteAxisHittingSetBool_eq_true]
      tauto
  solution_length_bound := by
    refine ⟨Polynomial.X, fun a sol hsol => ?_⟩
    have hle := length_encList_le_of_nodup_subset encDiscretePt hsol.1 a.2.1 hsol.2.1
    have henc : (encKRestricted k a).length = (encDiscreteAxisData a.1).length := rfl
    simp only [Polynomial.eval_X, henc, length_encPair]
    omega
  value p := p.2.length
  computableInPolyTime_value := by
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encDiscretePt).comp (ComputableInPolyTime.snd _ _))
  goal := .minimize

/-! ### 3. Polynomial-time `t`-local search algorithm (`main.tex:863-867`) -/

/-- Enumerate all lists of length at most `r` with elements drawn from `xs`. -/
@[expose] def tuplesLe : ℕ → List DiscretePt → List (List DiscretePt)
  | 0, _ => [[]]
  | r + 1, xs => [] :: xs.flatMap fun x => (tuplesLe r xs).map fun ys => x :: ys

/-- Every list in `tuplesLe r xs` has length `≤ r` and elements in `xs`. -/
private theorem mem_tuplesLe_imp {r : ℕ} {xs l : List DiscretePt}
    (hl : l ∈ tuplesLe r xs) : l.length ≤ r ∧ ∀ x ∈ l, x ∈ xs := by
  induction r generalizing l with
  | zero =>
    simp only [tuplesLe, List.mem_singleton] at hl
    subst hl
    exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  | succ r ih =>
    simp only [tuplesLe, List.mem_cons, List.mem_flatMap, List.mem_map] at hl
    rcases hl with rfl | ⟨x, hx, ys, hys, rfl⟩
    · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    · obtain ⟨hlen, hmem⟩ := ih hys
      refine ⟨by simp [hlen], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hmem z hz'

/-- Every list of length `≤ r` with elements in `xs` appears in `tuplesLe r xs`. -/
private theorem mem_tuplesLe_of_length_le {r : ℕ} {xs l : List DiscretePt}
    (hlen : l.length ≤ r) (hsub : ∀ x ∈ l, x ∈ xs) : l ∈ tuplesLe r xs := by
  induction r generalizing l with
  | zero =>
    cases l with
    | nil => simp [tuplesLe]
    | cons _ _ => simp at hlen
  | succ r ih =>
    cases l with
    | nil => simp [tuplesLe]
    | cons x ys =>
      simp only [tuplesLe, List.mem_cons, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨x, hsub x (List.mem_cons_self ..), ys, ?_, rfl⟩
      exact ih (by simp at hlen; omega) fun y hy => hsub y (List.mem_cons_of_mem _ hy)

/-- For every fixed `r : ℕ`, `tuplesLe r` is computable in polynomial time. -/
private theorem computableInPolyTime_tuplesLe (r : ℕ) :
    ComputableInPolyTime (tuplesLe r) (encList encDiscretePt)
      (encList (encList encDiscretePt)) := by
  induction r with
  | zero =>
    exact ComputableInPolyTime.const [[]]
  | succ r ih =>
    have hbody : ComputableInPolyTime
        (fun p : List DiscretePt × DiscretePt =>
          (tuplesLe r p.1).map fun ys => p.2 :: ys)
        (encPair (encList encDiscretePt) encDiscretePt)
        (encList (encList encDiscretePt)) := by
      refine ComputableInPolyTime.mapWithInput
        (ih.comp (ComputableInPolyTime.fst _ _)) ?_
      have hx : ComputableInPolyTime
          (fun q : (List DiscretePt × DiscretePt) × List DiscretePt => q.1.2)
          (encPair (encPair (encList encDiscretePt) encDiscretePt) (encList encDiscretePt))
          encDiscretePt :=
        (ComputableInPolyTime.fst _ _).snd'
      have hys : ComputableInPolyTime
          (fun q : (List DiscretePt × DiscretePt) × List DiscretePt => q.2)
          (encPair (encPair (encList encDiscretePt) encDiscretePt) (encList encDiscretePt))
          (encList encDiscretePt) :=
        ComputableInPolyTime.snd _ _
      have hcons := (ComputableInPolyTime.cons encDiscretePt).comp (hx.prod hys)
      exact (funext fun _ => rfl : _ = fun q : (List DiscretePt × DiscretePt) × List DiscretePt =>
        q.1.2 :: q.2) ▸ hcons
    have hflat : ComputableInPolyTime
        (fun xs : List DiscretePt =>
          xs.flatMap fun x => (tuplesLe r xs).map fun ys => x :: ys)
        (encList encDiscretePt) (encList (encList encDiscretePt)) :=
      ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hbody
    have hres := (ComputableInPolyTime.cons (encList encDiscretePt)).comp
      ((ComputableInPolyTime.const []).prod hflat)
    exact (funext fun _ => rfl : _ = tuplesLe (r + 1)) ▸ hres

/-- Apply swap `(rem, add)` while preserving canonical order as a sublist of `pts`. -/
@[expose] def applySwap (pts L rem add : List DiscretePt) : List DiscretePt :=
  pts.filter fun p => (decide (p ∈ L) && !decide (p ∈ rem)) || decide (p ∈ add)

/-- `applySwap` always produces a sublist of `pts`. -/
private theorem applySwap_sublist (pts L rem add : List DiscretePt) :
    (applySwap pts L rem add).Sublist pts :=
  List.filter_sublist

/-- One local-search improvement step: test all `(rem, add)` pairs of size at most `t`, returning
the first strictly smaller hitting set or `L` itself if `L` is `t`-locally optimal. -/
@[expose] def improveStep (t : ℕ) (d : DiscreteAxisData) (L : List DiscretePt) :
    List DiscretePt :=
  let cands : List (List DiscretePt) :=
    (tuplesLe t L).flatMap fun rem =>
      (tuplesLe t d.1).map fun add => applySwap d.1 L rem add
  (cands.find? fun cand =>
    decide (cand.length < L.length) && isDiscreteAxisHittingSetBool d cand).getD L

/-- Fixed-`t` local-search solver: run `a.1.1.length + 1` improvement steps from `a.1.1`. -/
@[expose] def localSearchSolver {k : ℕ} (t : ℕ) (a : KRestrictedInput k) : List DiscretePt :=
  (improveStep t a.1)^[a.1.1.length + 1] a.1.1

private theorem computableInPolyTime_applySwap :
    ComputableInPolyTime
      (fun q : ((DiscreteAxisData × List DiscretePt) × List DiscretePt) × List DiscretePt =>
        applySwap q.1.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encDiscreteAxisData (encList encDiscretePt))
        (encList encDiscretePt)) (encList encDiscretePt))
      (encList encDiscretePt) := by
  let encQ := encPair (encPair (encPair encDiscreteAxisData (encList encDiscretePt))
    (encList encDiscretePt)) (encList encDiscretePt)
  have hpts : ComputableInPolyTime
      (fun q : ((DiscreteAxisData × List DiscretePt) × List DiscretePt) × List DiscretePt =>
        q.1.1.1.1) encQ (encList encDiscretePt) :=
    (ComputableInPolyTime.fst _ _).fst'.fst'.fst'
  unfold applySwap
  refine ComputableInPolyTime.filterWithInput hpts ?_
  have hq := ComputableInPolyTime.fst encQ encDiscretePt
  have hp := ComputableInPolyTime.snd encQ encDiscretePt
  have hL := hq.fst'.fst'.snd'
  have hrem := hq.fst'.snd'
  have hadd := hq.snd'
  have hmL := ComputableInPolyTime.decide_mem hL hp
  have hmRem := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hrem hp)
  have hmAdd := ComputableInPolyTime.decide_mem hadd hp
  exact ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.bool_and.comp (hmL.prod hmRem)).prod hmAdd)

private theorem computableInPolyTime_improveStep (t : ℕ) :
    ComputableInPolyTime (fun p : DiscreteAxisData × List DiscretePt => improveStep t p.1 p.2)
      (encPair encDiscreteAxisData (encList encDiscretePt)) (encList encDiscretePt) := by
  let encP := encPair encDiscreteAxisData (encList encDiscretePt)
  have hd : ComputableInPolyTime (fun p : DiscreteAxisData × List DiscretePt => p.1)
      encP encDiscreteAxisData := ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime (fun p : DiscreteAxisData × List DiscretePt => p.2)
      encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
  have hcands : ComputableInPolyTime
      (fun p : DiscreteAxisData × List DiscretePt =>
        (tuplesLe t p.2).flatMap fun rem =>
          (tuplesLe t p.1.1).map fun add => applySwap p.1.1 p.2 rem add)
      encP (encList (encList encDiscretePt)) := by
    refine ComputableInPolyTime.flatMapWithInput ((computableInPolyTime_tuplesLe t).comp hL) ?_
    have hpts2 : ComputableInPolyTime
        (fun r : (DiscreteAxisData × List DiscretePt) × List DiscretePt => r.1.1.1)
        (encPair encP (encList encDiscretePt)) (encList encDiscretePt) :=
      (ComputableInPolyTime.fst _ _).fst'.fst'
    exact ComputableInPolyTime.mapWithInput ((computableInPolyTime_tuplesLe t).comp hpts2)
      computableInPolyTime_applySwap
  have hfind : ComputableInPolyTime
      (fun p : DiscreteAxisData × List DiscretePt =>
        ((tuplesLe t p.2).flatMap fun rem =>
          (tuplesLe t p.1.1).map fun add => applySwap p.1.1 p.2 rem add).find? fun cand =>
            decide (cand.length < p.2.length) && isDiscreteAxisHittingSetBool p.1 cand)
      encP (encOption (encList encDiscretePt)) := by
    refine ComputableInPolyTime.findWithInput hcands ?_
    have hp := ComputableInPolyTime.fst encP (encList encDiscretePt)
    have hcand := ComputableInPolyTime.snd encP (encList encDiscretePt)
    have hlen1 := (ComputableInPolyTime.length_list encDiscretePt).comp hcand
    have hlen2 := (ComputableInPolyTime.length_list encDiscretePt).comp hp.snd'
    have hlt := ComputableInPolyTime.unary_lt' hlen1 hlen2
    have hhit := computableInPolyTime_isDiscreteAxisHittingSetBool.comp (hp.fst'.prod hcand)
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hhit)
  unfold improveStep
  exact ComputableInPolyTime.optionGetDWithInput hfind hL

/-! ### 4. Correctness of `improveStep` and Theorem `thm:krestrict` -/

/-- If `improveStep t a.1 L` finds no improving candidate, then `toRealPtSet L` is `t`-locally
optimal in `a.toRealInstance`. -/
private theorem isTLocallyOptimal_of_find_none {k : ℕ} (t : ℕ) (a : KRestrictedInput k)
    {L : List DiscretePt} (hsub : L.Sublist a.1.1) (hhit : IsDiscreteAxisHittingSet a.1 L)
    (hnone :
      (((tuplesLe t L).flatMap fun rem =>
        (tuplesLe t a.1.1).map fun add => applySwap a.1.1 L rem add).find? fun cand =>
          decide (cand.length < L.length) && isDiscreteAxisHittingSetBool a.1 cand) = none) :
    IsTLocallyOptimal a.toRealInstance t (toRealPtSet L) := by
  classical
  have hLnd : L.Nodup := hsub.nodup a.2.1
  have hLhit : a.toRealInstance.IsHittingSet (toRealPtSet L) :=
    (a.isHittingSet_toRealPtSet_iff hsub.subset).mpr hhit
  refine ⟨hLhit, fun L' O' hL'sub hO'sub hL'card hO'lt hswapHit => ?_⟩
  let rem : List DiscretePt := L.filter fun p => decide (discretePtToReal p ∈ L')
  let add : List DiscretePt := a.1.1.filter fun p => decide (discretePtToReal p ∈ O')
  have hrem_mem_L : ∀ p ∈ rem, p ∈ L := fun p hp => (List.mem_filter.mp hp).1
  have hadd_mem_pts : ∀ p ∈ add, p ∈ a.1.1 := fun p hp => (List.mem_filter.mp hp).1
  have hrem_real : toRealPtSet rem = L' := by
    ext x
    simp only [toRealPtSet, Finset.mem_image, List.mem_toFinset, rem, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hp'⟩, rfl⟩; exact hp'
    · intro hx
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (hL'sub hx)
      exact ⟨p, ⟨List.mem_toFinset.mp hpL, hx⟩, rfl⟩
  have hadd_real : toRealPtSet add = O' := by
    ext x
    simp only [toRealPtSet, Finset.mem_image, List.mem_toFinset, add, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hp'⟩, rfl⟩; exact hp'
    · intro hx
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (hO'sub hx)
      exact ⟨p, ⟨List.mem_toFinset.mp hpP, hx⟩, rfl⟩
  have hrem_len : rem.length ≤ t := by
    have hnd : rem.Nodup := List.filter_sublist.nodup hLnd
    rw [← card_toRealPtSet_eq_length hnd, hrem_real]
    exact hL'card
  have hadd_len : add.length ≤ t := by
    have hnd : add.Nodup := List.filter_sublist.nodup a.2.1
    rw [← card_toRealPtSet_eq_length hnd, hadd_real]
    omega
  let cand := applySwap a.1.1 L rem add
  have hcand_mem :
      cand ∈ (tuplesLe t L).flatMap fun r =>
        (tuplesLe t a.1.1).map fun ad => applySwap a.1.1 L r ad := by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨rem, mem_tuplesLe_of_length_le hrem_len hrem_mem_L,
      add, mem_tuplesLe_of_length_le hadd_len hadd_mem_pts, rfl⟩
  have hcand_real : toRealPtSet cand = (toRealPtSet L \ L') ∪ O' := by
    ext x
    simp only [toRealPtSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
      List.mem_toFinset, cand, applySwap, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨p, ⟨_, (⟨hpL, hpnotrem⟩ | hpadd)⟩, rfl⟩
      · refine Or.inl ⟨⟨p, hpL, rfl⟩, fun hpL' => hpnotrem ?_⟩
        exact List.mem_filter.mpr ⟨hpL, decide_eq_true hpL'⟩
      · exact Or.inr (of_decide_eq_true (List.mem_filter.mp hpadd).2)
    · rintro (⟨⟨p, hpL, rfl⟩, hpnotL'⟩ | hxO')
      · refine ⟨p, ⟨hsub.subset hpL, Or.inl ⟨hpL, fun hprem => ?_⟩⟩, rfl⟩
        exact hpnotL' (of_decide_eq_true (List.mem_filter.mp hprem).2)
      · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (hO'sub hxO')
        refine ⟨p, ⟨List.mem_toFinset.mp hpP, Or.inr ?_⟩, rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hpP, decide_eq_true hxO'⟩
  have hcand_nd : cand.Nodup := (applySwap_sublist a.1.1 L rem add).nodup a.2.1
  have hcand_lt : cand.length < L.length := by
    rw [← card_toRealPtSet_eq_length hcand_nd, ← card_toRealPtSet_eq_length hLnd, hcand_real]
    have h1 := Finset.card_union_le (toRealPtSet L \ L') O'
    have h2 := Finset.card_sdiff_add_card_eq_card hL'sub
    omega
  have hcand_hit : isDiscreteAxisHittingSetBool a.1 cand = true := by
    rw [isDiscreteAxisHittingSetBool_eq_true,
      ← a.isHittingSet_toRealPtSet_iff (applySwap_sublist a.1.1 L rem add).subset, hcand_real]
    exact hswapHit
  have hfalse := List.find?_eq_none.mp hnone cand hcand_mem
  simp [hcand_lt, hcand_hit] at hfalse

/-- If `toRealPtSet L` is already `t`-locally optimal, `improveStep t a.1 L` cannot find a
strictly smaller hitting set candidate. -/
private theorem find_none_of_isTLocallyOptimal {k : ℕ} (t : ℕ) (a : KRestrictedInput k)
    {L : List DiscretePt} (hsub : L.Sublist a.1.1)
    (hopt : IsTLocallyOptimal a.toRealInstance t (toRealPtSet L)) :
    (((tuplesLe t L).flatMap fun rem =>
      (tuplesLe t a.1.1).map fun add => applySwap a.1.1 L rem add).find? fun cand =>
        decide (cand.length < L.length) && isDiscreteAxisHittingSetBool a.1 cand) = none := by
  classical
  rw [List.find?_eq_none]
  intro cand hcand
  simp only [List.mem_flatMap, List.mem_map] at hcand
  rcases hcand with ⟨rem, hrem, add, hadd, rfl⟩
  intro hgood
  simp only [Bool.and_eq_true, decide_eq_true_eq, isDiscreteAxisHittingSetBool_eq_true] at hgood
  obtain ⟨hlt, hhit⟩ := hgood
  obtain ⟨hrem_len, hrem_sub⟩ := mem_tuplesLe_imp hrem
  obtain ⟨_, hadd_sub⟩ := mem_tuplesLe_imp hadd
  have hLnd : L.Nodup := hsub.nodup a.2.1
  have hcand_nd : (applySwap a.1.1 L rem add).Nodup :=
    (applySwap_sublist a.1.1 L rem add).nodup a.2.1
  let L' : Finset (ℝ × ℝ) := toRealPtSet rem
  let O' : Finset (ℝ × ℝ) := toRealPtSet add \ (toRealPtSet L \ L')
  have hL'sub : L' ⊆ toRealPtSet L := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr (hrem_sub p (List.mem_toFinset.mp hp)),
      rfl⟩
  have hO'sub : O' ⊆ a.toRealInstance.points := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr (hadd_sub p (List.mem_toFinset.mp hp)),
      rfl⟩
  have hL'card : L'.card ≤ t := by
    calc L'.card ≤ rem.toFinset.card := Finset.card_image_le
      _ ≤ rem.length := List.toFinset_card_le rem
      _ ≤ t := hrem_len
  have hcand_real : toRealPtSet (applySwap a.1.1 L rem add) = (toRealPtSet L \ L') ∪ O' := by
    ext x
    simp only [toRealPtSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
      List.mem_toFinset, applySwap, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, L', O']
    constructor
    · rintro ⟨p, ⟨_, (⟨hpL, hpnotrem⟩ | hpadd)⟩, rfl⟩
      · refine Or.inl ⟨⟨p, hpL, rfl⟩, fun ⟨q, hq, hEq⟩ => ?_⟩
        exact hpnotrem (discretePtToReal_injective hEq ▸ hq)
      · by_cases h1 : (∃ q ∈ L, discretePtToReal q = discretePtToReal p) ∧
            ¬ ∃ q ∈ rem, discretePtToReal q = discretePtToReal p
        · exact Or.inl h1
        · exact Or.inr ⟨⟨p, hpadd, rfl⟩, h1⟩
    · rintro (⟨⟨p, hpL, rfl⟩, hpnotrem⟩ | ⟨⟨p, hpadd, rfl⟩, _⟩)
      · refine ⟨p, ⟨hsub.subset hpL, Or.inl ⟨hpL, fun hprem => ?_⟩⟩, rfl⟩
        exact hpnotrem ⟨p, hprem, rfl⟩
      · exact ⟨p, ⟨hadd_sub p hpadd, Or.inr hpadd⟩, rfl⟩
  have hdisj : Disjoint (toRealPtSet L \ L') O' := disjoint_sdiff_self_right
  have hO'lt : O'.card < L'.card := by
    have h1 : (applySwap a.1.1 L rem add).length = (toRealPtSet L \ L').card + O'.card := by
      rw [← card_toRealPtSet_eq_length hcand_nd, hcand_real,
        Finset.card_union_of_disjoint hdisj]
    have h2 : L.length = (toRealPtSet L \ L').card + L'.card := by
      rw [← card_toRealPtSet_eq_length hLnd]
      exact (Finset.card_sdiff_add_card_eq_card hL'sub).symm
    omega
  have hswapHit : a.toRealInstance.IsHittingSet ((toRealPtSet L \ L') ∪ O') := by
    rw [← hcand_real]
    exact (a.isHittingSet_toRealPtSet_iff (applySwap_sublist a.1.1 L rem add).subset).mpr hhit
  exact hopt.2 L' O' hL'sub hO'sub hL'card hO'lt hswapHit

/-- Polynomial-time computability and `t`-local optimality of `localSearchSolver t`. -/
theorem localSearchSolver_spec (k t : ℕ) :
    ComputableInPolyTime (localSearchSolver (k := k) t) (encKRestricted k)
      (encList encDiscretePt) ∧
    ∀ a : KRestrictedInput k,
      (localSearchSolver t a).Sublist a.1.1 ∧
      IsDiscreteAxisHittingSet a.1 (localSearchSolver t a) ∧
      IsTLocallyOptimal a.toRealInstance t (toRealPtSet (localSearchSolver t a)) := by
  let inv : KRestrictedInput k → ℕ → List DiscretePt → Prop := fun a i L =>
    L.Sublist a.1.1 ∧ IsDiscreteAxisHittingSet a.1 L ∧
    (L.length + i ≤ a.1.1.length ∨ IsTLocallyOptimal a.toRealInstance t (toRealPtSet L))
  have hpar : ComputableInPolyTime (fun a : KRestrictedInput k => a.1)
      (encKRestricted k) encDiscreteAxisData :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hcount : ComputableInPolyTime (fun a : KRestrictedInput k => a.1.1.length + 1)
      (encKRestricted k) encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encDiscretePt).comp hpar.fst')
      (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime (fun a : KRestrictedInput k => a.1.1)
      (encKRestricted k) (encList encDiscretePt) := hpar.fst'
  have hiter := ComputableInPolyTime.iterateWith_spec
    (par := fun a : KRestrictedInput k => a.1)
    (count := fun a : KRestrictedInput k => a.1.1.length + 1)
    (init := fun a : KRestrictedInput k => a.1.1)
    (step := improveStep t)
    hpar hcount hinit (computableInPolyTime_improveStep t) inv
    (fun a => ⟨List.Sublist.refl _,
      ⟨fun h hh => (a.2.2.1 h hh).2, fun v hv => (a.2.2.2.1 v hv).2⟩,
      Or.inl (by omega)⟩)
    (fun a i L _ ⟨hsub, hhit, hprog⟩ => by
      dsimp only [inv, improveStep]
      set cands := (tuplesLe t L).flatMap fun rem =>
        (tuplesLe t a.1.1).map fun add => applySwap a.1.1 L rem add
      cases hfind : cands.find? fun cand =>
          decide (cand.length < L.length) && isDiscreteAxisHittingSetBool a.1 cand with
      | none =>
        simp only [Option.getD_none]
        exact ⟨hsub, hhit, Or.inr (isTLocallyOptimal_of_find_none t a hsub hhit hfind)⟩
      | some cand =>
        simp only [Option.getD_some]
        have hcand_mem : cand ∈ cands := List.mem_of_find?_eq_some hfind
        have hcand_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          isDiscreteAxisHittingSetBool_eq_true] at hcand_pred
        simp only [cands, List.mem_flatMap, List.mem_map] at hcand_mem
        rcases hcand_mem with ⟨rem, _, add, _, rfl⟩
        refine ⟨applySwap_sublist a.1.1 L rem add, hcand_pred.2, ?_⟩
        rcases hprog with hlen | hopt
        · exact Or.inl (by omega)
        · exact ((Option.some_ne_none _
            (hfind.symm.trans (find_none_of_isTLocallyOptimal t a hsub hopt)))).elim)
    (size := fun a : KRestrictedInput k => (encKRestricted k a).length)
    PolyBounded.self
    (fun a _ L _ ⟨hsub, _, _⟩ => by
      have hle := length_encList_le_of_nodup_subset encDiscretePt
        (hsub.nodup a.2.1) a.2.1 hsub.subset
      have henc : (encKRestricted k a).length = (encDiscreteAxisData a.1).length := rfl
      simp only [henc, length_encPair]
      omega)
  refine ⟨hiter.1, fun a => ?_⟩
  obtain ⟨hsub, hhit, hprog⟩ := hiter.2 a
  refine ⟨hsub, hhit, ?_⟩
  rcases hprog with hcontra | hopt
  · omega
  · exact hopt

/-- **Theorem `thm:krestrict` (Section 5, `main.tex:928-936`)**: For every fixed `k : ℕ`, the
unweighted minimum hitting set problem for `k`-restricted axis-parallel segments admits a
polynomial-time approximation scheme (`PTAS`). -/
theorem kRestrictedHittingSetProblem_PTAS (k : ℕ) :
    (kRestrictedHittingSetProblem k).PTAS := by
  intro m _hm
  let t : ℕ := localSearchThreshold k m
  obtain ⟨hpoly, hspec⟩ := localSearchSolver_spec k t
  refine ⟨localSearchSolver t, hpoly, fun a => ?_⟩
  obtain ⟨hsub, hhit, hloc⟩ := hspec a
  have hfeas : (kRestrictedHittingSetProblem k).Feasible a (localSearchSolver t a) :=
    ⟨hsub.nodup a.2.1, hsub.subset, hhit⟩
  refine ⟨hfeas, fun other hother => ?_⟩
  have hother_real : a.toRealInstance.IsHittingSet (toRealPtSet other) :=
    (a.isHittingSet_toRealPtSet_iff hother.2.1).mpr hother.2.2
  have happrox := localSearch_approx_of_isKRestricted a.toRealInstance
    a.toRealInstance_isKRestricted hloc hother_real
  rw [card_toRealPtSet_eq_length hfeas.1, card_toRealPtSet_eq_length hother.1] at happrox
  exact happrox

end Papers.arxiv_2605_14499
