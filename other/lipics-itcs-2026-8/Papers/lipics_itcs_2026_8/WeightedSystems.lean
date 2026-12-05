module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev and Nikita Gaevoy,
   "Intersection Theorems: A Potential Approach to Proof Complexity Lower Bounds",
   lipics-itcs-2026-8, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.8. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_8.Blackboard
import Mathlib.Tactic.Linarith

/-!
# Unary Weighted Proof Systems and Equivalence with Catalytic Systems (Appendix A)

This module formalizes Appendix A of the source paper:

* **Definition 32** (`WeightedDerivation`, `WeightedRefutation`, `WeightedTermRefutation`):
  unary weighted proof systems `u-wP` (and their terminal variant `u-wP^T`) over a reversible rule
  set `R`, operating on multisets of signed clauses (tracked as pairs `(P, N)` of positive and
  negative clause multisets) with positive/negative rule applications and sign introduction /
  elimination rules `∅ ⊢ {(C, -), (C, +)}` and `{(C, -), (C, +)} ⊢ ∅`.
* **Lemma 34** (`lemma34_cat_to_weighted`, `lemma34_weighted_to_cat`, and their terminal variants
  `lemma34_cat_to_weighted_terminals`, `lemma34_weighted_to_cat_terminals`): `u-wP` and `CatP`
  are linearly equivalent in size (`Θ(S)`) with identical width `w` (and likewise for `u-wP^T`
  and `CatP^T`).

## Main definitions

* `Papers.lipics_itcs_2026_8.WeightedDerivation`: signed blackboard derivations for `u-wP`.
* `Papers.lipics_itcs_2026_8.WeightedRefutation`,
  `Papers.lipics_itcs_2026_8.WeightedTermRefutation`: refutations in `u-wP` and `u-wP^T`.

## Main results

* `Papers.lipics_itcs_2026_8.WeightedRefutation.unsatisfiable`: soundness of `u-wP`.
* `Papers.lipics_itcs_2026_8.lemma34_cat_to_weighted`,
  `Papers.lipics_itcs_2026_8.lemma34_weighted_to_cat`: Lemma 34 (`CatP ↔ u-wP`).
* `Papers.lipics_itcs_2026_8.lemma34_cat_to_weighted_terminals`,
  `Papers.lipics_itcs_2026_8.lemma34_weighted_to_cat_terminals`: Lemma 34 with terminals
  (`CatP^T ↔ u-wP^T`).
-/

public section

namespace Papers.lipics_itcs_2026_8

/-- A **unary weighted derivation** (Definition 32) over rule set `R`, represented by the multiset
of positive clauses `P` and the multiset of negative clauses `N` at each state. -/
inductive WeightedDerivation {T : Type*} (R : RuleSet T) :
    Multiset (TClause T) → Multiset (TClause T) →
    Multiset (TClause T) → Multiset (TClause T) → Type _
  /-- Zero-step derivation from `(P, N)` to `(P, N)`. -/
  | refl (P N : Multiset (TClause T)) : WeightedDerivation R P N P N
  /-- Apply a rule `(F, G) ∈ R` to positive clauses: `(F + K, N) ⊢ (G + K, N)`. -/
  | posStep {P N P' N' : Multiset (TClause T)} (F G K : Multiset (TClause T))
      (hr : (F, G) ∈ R) (hP : P = F + K)
      (rest : WeightedDerivation R (G + K) N P' N') : WeightedDerivation R P N P' N'
  /-- Apply a rule `(F, G) ∈ R` to negative clauses: `(P, F + K) ⊢ (P, G + K)`. -/
  | negStep {P N P' N' : Multiset (TClause T)} (F G K : Multiset (TClause T))
      (hr : (F, G) ∈ R) (hN : N = F + K)
      (rest : WeightedDerivation R P (G + K) P' N') : WeightedDerivation R P N P' N'
  /-- Sign introduction: `∅ ⊢ {(C, +), (C, -)}`. -/
  | signIntro {P N P' N' : Multiset (TClause T)} (C : TClause T)
      (rest : WeightedDerivation R ({C} + P) ({C} + N) P' N') : WeightedDerivation R P N P' N'
  /-- Sign elimination: `{(C, +), (C, -)} ⊢ ∅`. -/
  | signElim {P N P' N' : Multiset (TClause T)} (C : TClause T) (K₁ K₂ : Multiset (TClause T))
      (hP : P = {C} + K₁) (hN : N = {C} + K₂)
      (rest : WeightedDerivation R K₁ K₂ P' N') : WeightedDerivation R P N P' N'

namespace WeightedDerivation

variable {V T : Type*} {R : RuleSet T}

/-- Step size of a unary weighted derivation. -/
def stepSize (ts : TermSystem V T) :
    ∀ {P N P' N' : Multiset (TClause T)}, WeightedDerivation R P N P' N' → ℕ
  | _, _, _, _, .refl _ _ => 0
  | _, _, _, _, .posStep F G _ _ _ rest =>
      1 + multisetSize ts F + multisetSize ts G + rest.stepSize ts
  | _, _, _, _, .negStep F G _ _ _ rest =>
      1 + multisetSize ts F + multisetSize ts G + rest.stepSize ts
  | _, _, _, _, .signIntro C rest => 1 + 2 * clauseSize ts C + rest.stepSize ts
  | _, _, _, _, .signElim C _ _ _ _ rest => 1 + 2 * clauseSize ts C + rest.stepSize ts

/-- Total size of a unary weighted derivation. -/
def size (ts : TermSystem V T) {P N P' N' : Multiset (TClause T)}
    (d : WeightedDerivation R P N P' N') : ℕ :=
  multisetSize ts P + multisetSize ts N + d.stepSize ts

/-- Maximum clause width occurring anywhere in a unary weighted derivation. -/
def width (ts : TermSystem V T) :
    ∀ {P N P' N' : Multiset (TClause T)}, WeightedDerivation R P N P' N' → ℕ
  | P, N, _, _, .refl _ _ => max (multisetWidth ts P) (multisetWidth ts N)
  | P, N, _, _, .posStep _ _ _ _ _ rest =>
      max (max (multisetWidth ts P) (multisetWidth ts N)) (rest.width ts)
  | P, N, _, _, .negStep _ _ _ _ _ rest =>
      max (max (multisetWidth ts P) (multisetWidth ts N)) (rest.width ts)
  | P, N, _, _, .signIntro _ rest =>
      max (max (multisetWidth ts P) (multisetWidth ts N)) (rest.width ts)
  | P, N, _, _, .signElim _ _ _ _ _ rest =>
      max (max (multisetWidth ts P) (multisetWidth ts N)) (rest.width ts)

theorem multisetWidth_init_le_width (ts : TermSystem V T) {P N P' N' : Multiset (TClause T)}
    (d : WeightedDerivation R P N P' N') :
    max (multisetWidth ts P) (multisetWidth ts N) ≤ d.width ts := by
  cases d <;> simp only [width, le_refl, le_max_left]

/-- Strong soundness invariant for unary weighted derivations. -/
theorem falsifiedCount_invariant {ts : TermSystem V T}
    (hR : ∀ r ∈ R, IsStronglySoundRule ts r)
    {P N P' N' : Multiset (TClause T)} (d : WeightedDerivation R P N P' N') (σ : V → Bool) :
    falsifiedCount ts σ P + falsifiedCount ts σ N' =
      falsifiedCount ts σ P' + falsifiedCount ts σ N := by
  induction d with
  | refl _ _ => omega
  | posStep F G K hr hP rest ih =>
    have hFG : falsifiedCount ts σ F = falsifiedCount ts σ G := (hR (F, G) hr).eq σ
    simp only [hP, falsifiedCount_add] at ih ⊢
    omega
  | negStep F G K hr hN rest ih =>
    have hFG : falsifiedCount ts σ F = falsifiedCount ts σ G := (hR (F, G) hr).eq σ
    simp only [hN, falsifiedCount_add] at ih ⊢
    omega
  | signIntro C rest ih =>
    simp only [falsifiedCount_add] at ih
    omega
  | signElim C K₁ K₂ hP hN rest ih =>
    simp only [hP, hN, falsifiedCount_add] at ih ⊢
    omega

/-- Concatenate two unary weighted derivations. -/
def append : ∀ {P₁ N₁ P₂ N₂ P₃ N₃ : Multiset (TClause T)},
    WeightedDerivation R P₁ N₁ P₂ N₂ → WeightedDerivation R P₂ N₂ P₃ N₃ →
    WeightedDerivation R P₁ N₁ P₃ N₃
  | _, _, _, _, _, _, .refl _ _, d₂ => d₂
  | _, _, _, _, _, _, .posStep F G K hr hP rest, d₂ => .posStep F G K hr hP (rest.append d₂)
  | _, _, _, _, _, _, .negStep F G K hr hN rest, d₂ => .negStep F G K hr hN (rest.append d₂)
  | _, _, _, _, _, _, .signIntro C rest, d₂ => .signIntro C (rest.append d₂)
  | _, _, _, _, _, _, .signElim C K₁ K₂ hP hN rest, d₂ =>
      .signElim C K₁ K₂ hP hN (rest.append d₂)

@[simp] theorem stepSize_append (ts : TermSystem V T) {P₁ N₁ P₂ N₂ P₃ N₃ : Multiset (TClause T)}
    (d₁ : WeightedDerivation R P₁ N₁ P₂ N₂) (d₂ : WeightedDerivation R P₂ N₂ P₃ N₃) :
    (d₁.append d₂).stepSize ts = d₁.stepSize ts + d₂.stepSize ts := by
  induction d₁ with
  | refl _ _ => simp [append, stepSize]
  | posStep _ _ _ _ _ _ ih => simp [append, stepSize, ih, add_assoc]
  | negStep _ _ _ _ _ _ ih => simp [append, stepSize, ih, add_assoc]
  | signIntro _ _ ih => simp only [append, stepSize, ih, add_assoc]
  | signElim _ _ _ _ _ _ ih => simp [append, stepSize, ih, add_assoc]

@[simp] theorem width_append (ts : TermSystem V T) {P₁ N₁ P₂ N₂ P₃ N₃ : Multiset (TClause T)}
    (d₁ : WeightedDerivation R P₁ N₁ P₂ N₂) (d₂ : WeightedDerivation R P₂ N₂ P₃ N₃) :
    (d₁.append d₂).width ts = max (d₁.width ts) (d₂.width ts) := by
  induction d₁ with
  | refl _ _ =>
    simp [append, width, max_eq_right (d₂.multisetWidth_init_le_width ts)]
  | posStep _ _ _ _ _ _ ih => simp only [append, width, ih, max_assoc]
  | negStep _ _ _ _ _ _ ih => simp only [append, width, ih, max_assoc]
  | signIntro _ _ ih => simp only [append, width, ih, max_assoc]
  | signElim _ _ _ _ _ _ ih => simp only [append, width, ih, max_assoc]

/-- Transport endpoints of a weighted derivation along equalities. -/
def cast {P₁ N₁ P₂ N₂ P₁' N₁' P₂' N₂' : Multiset (TClause T)}
    (hP₁ : P₁ = P₁') (hN₁ : N₁ = N₁') (hP₂ : P₂ = P₂') (hN₂ : N₂ = N₂')
    (d : WeightedDerivation R P₁ N₁ P₂ N₂) : WeightedDerivation R P₁' N₁' P₂' N₂' :=
  hP₁ ▸ hN₁ ▸ hP₂ ▸ hN₂ ▸ d

@[simp] theorem stepSize_cast (ts : TermSystem V T)
    {P₁ N₁ P₂ N₂ P₁' N₁' P₂' N₂' : Multiset (TClause T)}
    (hP₁ : P₁ = P₁') (hN₁ : N₁ = N₁') (hP₂ : P₂ = P₂') (hN₂ : N₂ = N₂')
    (d : WeightedDerivation R P₁ N₁ P₂ N₂) :
    (d.cast hP₁ hN₁ hP₂ hN₂).stepSize ts = d.stepSize ts := by
  subst hP₁; subst hN₁; subst hP₂; subst hN₂; rfl

@[simp] theorem width_cast (ts : TermSystem V T)
    {P₁ N₁ P₂ N₂ P₁' N₁' P₂' N₂' : Multiset (TClause T)}
    (hP₁ : P₁ = P₁') (hN₁ : N₁ = N₁') (hP₂ : P₂ = P₂') (hN₂ : N₂ = N₂')
    (d : WeightedDerivation R P₁ N₁ P₂ N₂) :
    (d.cast hP₁ hN₁ hP₂ hN₂).width ts = d.width ts := by
  subst hP₁; subst hN₁; subst hP₂; subst hN₂; rfl

/-- Embed a plain `RevP` derivation into `u-wP` acting on the positive part while carrying negative
clauses `N` untouched. -/
def ofPos (N : Multiset (TClause T)) :
    ∀ {L H : Multiset (TClause T)}, Derivation R L H → WeightedDerivation R L N H N
  | _, _, .refl L => .refl L N
  | _, _, .step F G K hr hL rest => .posStep F G K hr hL (ofPos N rest)

@[simp] theorem stepSize_ofPos (ts : TermSystem V T) (N : Multiset (TClause T))
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (ofPos N d).stepSize ts = d.stepSize ts := by
  induction d with
  | refl _ => simp [ofPos, stepSize]
  | step _ _ _ _ _ _ ih => simp [ofPos, stepSize, ih]

@[simp] theorem width_ofPos (ts : TermSystem V T) (N : Multiset (TClause T))
    {L H : Multiset (TClause T)} (d : Derivation R L H) :
    (ofPos N d).width ts = max (d.width ts) (multisetWidth ts N) := by
  induction d with
  | refl _ => simp [ofPos, width]
  | step _ _ _ _ _ _ ih =>
    simp only [ofPos, width, Derivation.width_step, ih]
    omega

/-- Introduce a multiset `D` with both `+` and `-` signs: `(P, N) ⊢ (D + P, D + N)`. -/
theorem introMultiset (ts : TermSystem V T) (D P N : Multiset (TClause T)) :
    ∃ d : WeightedDerivation R P N (D + P) (D + N),
      d.stepSize ts ≤ 3 * multisetSize ts D ∧
      d.width ts ≤ max (max (multisetWidth ts P) (multisetWidth ts N)) (multisetWidth ts D) := by
  induction D using Multiset.induction generalizing P N with
  | empty =>
    refine ⟨(WeightedDerivation.refl P N).cast rfl rfl (by simp) (by simp), by simp [stepSize], ?_⟩
    simp [width]
  | cons C D ih =>
    obtain ⟨d_rest, hstep_r, hwid_r⟩ := ih ({C} + P) ({C} + N)
    let d_all : WeightedDerivation R P N ((C ::ₘ D) + P) ((C ::ₘ D) + N) :=
      (WeightedDerivation.signIntro C d_rest).cast rfl rfl
        (by rw [← Multiset.singleton_add]; ac_rfl)
        (by rw [← Multiset.singleton_add]; ac_rfl)
    refine ⟨d_all, ?_, ?_⟩
    · have hC1 : 1 ≤ clauseSize ts C := one_le_clauseSize ts C
      have hstep : d_all.stepSize ts = 1 + 2 * clauseSize ts C + d_rest.stepSize ts := by
        simp only [d_all, stepSize_cast, stepSize]
      have hDsz : multisetSize ts (C ::ₘ D) = clauseSize ts C + multisetSize ts D := by
        rw [← Multiset.singleton_add, multisetSize_add, multisetSize_singleton]
      omega
    · have hwid : d_all.width ts =
          max (max (multisetWidth ts P) (multisetWidth ts N)) (d_rest.width ts) := by
        simp only [d_all, width_cast, width]
      have hDwid : multisetWidth ts (C ::ₘ D) = max (clauseWidth ts C) (multisetWidth ts D) := by
        rw [← Multiset.singleton_add, multisetWidth_add, multisetWidth_singleton]
      simp only [multisetWidth_add, multisetWidth_singleton] at hwid_r
      omega

/-- Eliminate a multiset `D` from both `+` and `-` sides: `(D + P, D + N) ⊢ (P, N)`. -/
theorem elimMultiset (ts : TermSystem V T) (D P N : Multiset (TClause T)) :
    ∃ d : WeightedDerivation R (D + P) (D + N) P N,
      d.stepSize ts ≤ 3 * multisetSize ts D ∧
      d.width ts ≤ max (max (multisetWidth ts P) (multisetWidth ts N)) (multisetWidth ts D) := by
  induction D using Multiset.induction generalizing P N with
  | empty =>
    refine ⟨(WeightedDerivation.refl P N).cast (by simp) (by simp) rfl rfl, by simp [stepSize], ?_⟩
    simp [width]
  | cons C D ih =>
    obtain ⟨d_rest, hstep_r, hwid_r⟩ := ih P N
    let d_all : WeightedDerivation R ((C ::ₘ D) + P) ((C ::ₘ D) + N) P N :=
      .signElim C (D + P) (D + N)
        (by rw [← Multiset.singleton_add, add_assoc])
        (by rw [← Multiset.singleton_add, add_assoc])
        d_rest
    refine ⟨d_all, ?_, ?_⟩
    · have hC1 : 1 ≤ clauseSize ts C := one_le_clauseSize ts C
      have hstep : d_all.stepSize ts = 1 + 2 * clauseSize ts C + d_rest.stepSize ts := by
        simp [d_all, stepSize]
      have hDsz : multisetSize ts (C ::ₘ D) = clauseSize ts C + multisetSize ts D := by
        rw [← Multiset.singleton_add, multisetSize_add, multisetSize_singleton]
      omega
    · have hwid : d_all.width ts =
          max (max (multisetWidth ts ((C ::ₘ D) + P)) (multisetWidth ts ((C ::ₘ D) + N)))
            (d_rest.width ts) := by
        simp [d_all, width]
      have hDwid : multisetWidth ts (C ::ₘ D) = max (clauseWidth ts C) (multisetWidth ts D) := by
        rw [← Multiset.singleton_add, multisetWidth_add, multisetWidth_singleton]
      simp only [multisetWidth_add] at hwid
      omega

/-- Key compilation for Lemma 34 (`1 ⇒ 2`): compile any `WeightedDerivation R P N P' N'` into a
pure `RevP` derivation `Derivation R (P + I) (P' + E)` for multisets `I, E` satisfying the
balance equation `N + I = N' + E`, with linear size overhead and identical width bound. -/
theorem toCatDerivation (ts : TermSystem V T) (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R)
    {P N P' N' : Multiset (TClause T)} (d : WeightedDerivation R P N P' N') :
    ∃ (I E : Multiset (TClause T)) (d' : Derivation R (P + I) (P' + E)),
      N + I = N' + E ∧
      d'.stepSize ts ≤ d.stepSize ts ∧
      multisetSize ts I ≤ d.stepSize ts ∧
      d'.width ts ≤ d.width ts := by
  induction d with
  | refl P N =>
    refine ⟨0, 0, (Derivation.refl P).cast (by simp) (by simp),
      by simp, by simp [stepSize], by simp, ?_⟩
    simp [width]
  | @posStep P N P' N' F G K hr hP rest ih =>
    obtain ⟨I, E, d_r, hbal, hstep_r, hI_r, hwid_r⟩ := ih
    let d_all : Derivation R (P + I) (P' + E) :=
      .step F G (K + I) hr (by rw [hP, add_assoc]) (d_r.cast (by ac_rfl) rfl)
    have hI_w : multisetWidth ts I ≤ rest.width ts := by
      have := d_r.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact ((le_max_right _ _).trans this).trans hwid_r
    refine ⟨I, E, d_all, hbal, ?_, ?_, ?_⟩
    · simp only [d_all, Derivation.stepSize_step, Derivation.stepSize_cast, stepSize]
      omega
    · simp only [stepSize]
      omega
    · simp only [d_all, Derivation.width_step, Derivation.width_cast, width, multisetWidth_add]
      omega
  | @negStep P N P' N' F G K hr hN rest ih =>
    obtain ⟨I, E, d_r, hbal, hstep_r, hI_r, hwid_r⟩ := ih
    let d_step : Derivation R (P + (G + I)) ((P + I) + F) :=
      (Derivation.single G F (P + I) (hrev F G hr)).cast (by ac_rfl) (by ac_rfl)
    let d_all : Derivation R (P + (G + I)) (P' + (F + E)) :=
      d_step.append ((d_r.addFrame F).cast rfl (by ac_rfl))
    have hF_w : multisetWidth ts F ≤ multisetWidth ts N := by
      rw [hN, multisetWidth_add]; exact le_max_left _ _
    have hG_w : multisetWidth ts G ≤ rest.width ts := by
      have := rest.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans this
    have hI_w : multisetWidth ts I ≤ rest.width ts := by
      have := d_r.multisetWidth_init_le_width ts
      rw [multisetWidth_add] at this
      exact ((le_max_right _ _).trans this).trans hwid_r
    refine ⟨G + I, F + E, d_all, ?_, ?_, ?_, ?_⟩
    · calc N + (G + I) = F + ((G + K) + I) := by rw [hN]; ac_rfl
        _ = F + (N' + E) := by rw [hbal]
        _ = N' + (F + E) := by ac_rfl
    · simp only [d_all, d_step, Derivation.stepSize_append, Derivation.stepSize_cast,
        Derivation.stepSize_single, Derivation.stepSize_addFrame, stepSize]
      omega
    · simp only [multisetSize_add, stepSize]
      omega
    · simp only [d_all, d_step, Derivation.width_append, Derivation.width_cast,
        Derivation.width_single_eq, Derivation.width_addFrame, width, multisetWidth_add]
      omega
  | @signIntro P N P' N' C rest ih =>
    obtain ⟨I, E, d_r, hbal, hstep_r, hI_r, hwid_r⟩ := ih
    let d_all : Derivation R (P + ({C} + I)) (P' + E) := d_r.cast (by ac_rfl) rfl
    refine ⟨{C} + I, E, d_all, ?_, ?_, ?_, ?_⟩
    · calc N + ({C} + I) = ({C} + N) + I := by ac_rfl
        _ = N' + E := hbal
    · simp only [d_all, Derivation.stepSize_cast, stepSize]
      omega
    · simp only [multisetSize_add, multisetSize_singleton, stepSize]
      omega
    · simp only [d_all, Derivation.width_cast, width]
      exact hwid_r.trans (le_max_right _ _)
  | @signElim P N P' N' C K₁ K₂ hP hN rest ih =>
    obtain ⟨I, E, d_r, hbal, hstep_r, hI_r, hwid_r⟩ := ih
    let d_all : Derivation R (P + I) (P' + ({C} + E)) :=
      (d_r.addFrame {C}).cast (by rw [hP]; ac_rfl) (by ac_rfl)
    have hC_w : clauseWidth ts C ≤ multisetWidth ts P := by
      rw [hP, multisetWidth_add, multisetWidth_singleton]; exact le_max_left _ _
    refine ⟨I, {C} + E, d_all, ?_, ?_, ?_, ?_⟩
    · calc N + I = {C} + (K₂ + I) := by rw [hN]; ac_rfl
        _ = {C} + (N' + E) := by rw [hbal]
        _ = N' + ({C} + E) := by ac_rfl
    · simp only [d_all, Derivation.stepSize_cast, Derivation.stepSize_addFrame, stepSize]
      omega
    · simp only [stepSize]
      omega
    · simp only [d_all, Derivation.width_cast, Derivation.width_addFrame, multisetWidth_singleton,
        width]
      omega

end WeightedDerivation

/-! ### Unary weighted refutations (Definition 32) and Lemma 34 -/

/-- A **unary weighted refutation** in `u-wP` (Definition 32): starts with positive clauses `init`
from `φ` and no negative clauses, and ends with a purely positive state containing `⊥`. -/
structure WeightedRefutation {T : Type*} (R : RuleSet T) (φ : Formula T) where
  /-- Initial positive clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Extra positive clauses in the final state besides `⊥`. -/
  extra : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Underlying signed derivation from `(init, 0)` to `({⊥} + extra, 0)`. -/
  deriv : WeightedDerivation R init 0 ({0} + extra) 0

/-- Size of a unary weighted refutation. -/
def WeightedRefutation.size {V T : Type*} (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : WeightedRefutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a unary weighted refutation. -/
def WeightedRefutation.width {V T : Type*} (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : WeightedRefutation R φ) : ℕ :=
  π.deriv.width ts

/-- Soundness of `u-wP` over any strongly sound rule set `R`. -/
theorem WeightedRefutation.unsatisfiable {V T : Type*} {ts : TermSystem V T} {R : RuleSet T}
    (hR : ∀ r ∈ R, IsStronglySoundRule ts r) {φ : Formula T} (π : WeightedRefutation R φ) :
    ¬ FormulaSatisfiable ts φ := by
  intro hsat
  obtain ⟨σ, hσ⟩ := (formulaSatisfiable_iff ts φ).mp hsat
  have hinv := π.deriv.falsifiedCount_invariant hR σ
  have hinit : falsifiedCount ts σ π.init = 0 :=
    (falsifiedCount_eq_zero_iff ts σ π.init).mpr fun C hC => hσ C (π.init_mem C hC)
  simp only [hinit, falsifiedCount_zero, falsifiedCount_add, falsifiedCount_singleton_zero] at hinv
  omega

/-- A **unary weighted refutation with terminals** in `u-wP^T`: ends with `({⊥} + terminals, 0)`
where every clause in `terminals` is a weakening of a clause of `φ`. -/
structure WeightedTermRefutation {T : Type*} (R : RuleSet T) (φ : Formula T) where
  /-- Initial positive clauses from `φ`. -/
  init : Multiset (TClause T)
  /-- Terminal positive clauses in the final state besides `⊥`. -/
  terminals : Multiset (TClause T)
  /-- Every initial clause belongs to `φ`. -/
  init_mem : ∀ C ∈ init, C ∈ φ
  /-- Every terminal clause is a weakening of a clause of `φ`. -/
  terminals_weak : ∀ C ∈ terminals, IsWeakeningOfFormula R φ C
  /-- Underlying signed derivation from `(init, 0)` to `({⊥} + terminals, 0)`. -/
  deriv : WeightedDerivation R init 0 ({0} + terminals) 0

/-- Size of a unary weighted refutation with terminals. -/
def WeightedTermRefutation.size {V T : Type*} (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : WeightedTermRefutation R φ) : ℕ :=
  π.deriv.size ts

/-- Width of a unary weighted refutation with terminals. -/
def WeightedTermRefutation.width {V T : Type*} (ts : TermSystem V T) {R : RuleSet T} {φ : Formula T}
    (π : WeightedTermRefutation R φ) : ℕ :=
  π.deriv.width ts

section Lemma34

variable {V T : Type*}

/-- **Lemma 34 (`2 ⇒ 1`, without terminals)**: every `CatP` refutation of size `S` and width `w`
yields a `u-wP` refutation of size at most `7 * S` and width at most `w`. -/
theorem lemma34_cat_to_weighted {ts : TermSystem V T} {R : RuleSet T} {φ : Formula T}
    (π : CatRefutation R φ) :
    ∃ π' : WeightedRefutation R φ,
      π'.size ts ≤ 7 * π.size ts ∧ π'.width ts ≤ π.width ts := by
  obtain ⟨d_in, hin_step, hin_wid⟩ :=
    WeightedDerivation.introMultiset (R := R) ts π.catalyst π.init 0
  let d_mid : WeightedDerivation R (π.catalyst + π.init) (π.catalyst + 0)
      (π.catalyst + {0} + π.extra) (π.catalyst + 0) :=
    WeightedDerivation.ofPos (π.catalyst + 0) π.deriv
  obtain ⟨d_out, hout_step, hout_wid⟩ :=
    WeightedDerivation.elimMultiset (R := R) ts π.catalyst ({0} + π.extra) 0
  let d_all : WeightedDerivation R π.init 0 ({0} + π.extra) 0 :=
    (d_in.append d_mid).append (d_out.cast (by ac_rfl) rfl rfl rfl)
  have hD_sz : multisetSize ts π.catalyst ≤ π.size ts := by
    rw [CatRefutation.size_eq]
    have := π.deriv.multisetSize_init_le_size ts
    rw [multisetSize_add] at this
    exact (Nat.le_add_right _ _).trans this
  have hΦ_sz : multisetSize ts π.init ≤ π.size ts := by
    rw [CatRefutation.size_eq]
    have := π.deriv.multisetSize_init_le_size ts
    rw [multisetSize_add] at this
    exact (Nat.le_add_left _ _).trans this
  have hstep_mid : π.deriv.stepSize ts ≤ π.size ts := by
    rw [CatRefutation.size_eq]
    exact π.deriv.stepSize_le_size ts
  have hD_w : multisetWidth ts π.catalyst ≤ π.width ts := by
    rw [CatRefutation.width_eq]
    have := π.deriv.multisetWidth_init_le_width ts
    rw [multisetWidth_add] at this
    exact (le_max_left _ _).trans this
  have hΦ_w : multisetWidth ts π.init ≤ π.width ts := by
    rw [CatRefutation.width_eq]
    have := π.deriv.multisetWidth_init_le_width ts
    rw [multisetWidth_add] at this
    exact (le_max_right _ _).trans this
  have hextra_w : multisetWidth ts ({0} + π.extra) ≤ π.width ts := by
    rw [CatRefutation.width_eq]
    have := π.deriv.multisetWidth_final_le_width ts
    simp only [multisetWidth_add, multisetWidth_singleton, clauseWidth_zero] at this ⊢
    omega
  refine ⟨{ init := π.init
            extra := π.extra
            init_mem := π.init_mem
            deriv := d_all }, ?_, ?_⟩
  · simp only [WeightedRefutation.size, WeightedDerivation.size, d_all, d_mid,
      WeightedDerivation.stepSize_append, WeightedDerivation.stepSize_cast,
      WeightedDerivation.stepSize_ofPos, multisetSize_zero]
    have hsum : multisetSize ts π.catalyst + multisetSize ts π.init + π.deriv.stepSize ts =
        π.size ts := by
      rw [CatRefutation.size_eq, π.deriv.size_eq, multisetSize_add]
    omega
  · simp only [WeightedRefutation.width, CatRefutation.width_eq, d_all, d_mid,
      WeightedDerivation.width_append, WeightedDerivation.width_cast,
      WeightedDerivation.width_ofPos, multisetWidth_zero, add_zero] at hin_wid hout_wid ⊢
    rw [CatRefutation.width_eq] at hD_w hΦ_w hextra_w
    omega

/-- **Lemma 34 (`1 ⇒ 2`, without terminals)**: for a reversible rule set `R`, every `u-wP`
refutation of size `S` and width `w` yields a `CatP` refutation of size at most `2 * S` and width
at most `w`. -/
theorem lemma34_weighted_to_cat {ts : TermSystem V T} {R : RuleSet T}
    (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R) {φ : Formula T}
    (π : WeightedRefutation R φ) :
    ∃ π' : CatRefutation R φ,
      π'.size ts ≤ 2 * π.size ts ∧ π'.width ts ≤ π.width ts := by
  obtain ⟨I, E, d_c, hbal, hstep, hI, hwid⟩ := WeightedDerivation.toCatDerivation ts hrev π.deriv
  have hIE : I = E := by simpa using hbal
  subst hIE
  let d_cat : Derivation R (I + π.init) (I + {0} + π.extra) :=
    d_c.cast (by ac_rfl) (by ac_rfl)
  refine ⟨{ catalyst := I
            init := π.init
            extra := π.extra
            init_mem := π.init_mem
            deriv := d_cat }, ?_, ?_⟩
  · rw [CatRefutation.size_eq, Derivation.size_cast, d_c.size_eq]
    simp only [multisetSize_add, WeightedRefutation.size, WeightedDerivation.size,
      multisetSize_zero, add_zero]
    omega
  · rw [CatRefutation.width_eq, show d_cat = d_c.cast (by ac_rfl) (by ac_rfl) from rfl,
      Derivation.width_cast]
    exact hwid

/-- **Lemma 34 (`2 ⇒ 1`, with terminals)**: every `CatP^T` refutation of size `S` and width `w`
yields a `u-wP^T` refutation of size at most `7 * S` and width at most `w`. -/
theorem lemma34_cat_to_weighted_terminals {ts : TermSystem V T} {R : RuleSet T} {φ : Formula T}
    (π : CatTermRefutation R φ) :
    ∃ π' : WeightedTermRefutation R φ,
      π'.size ts ≤ 7 * π.size ts ∧ π'.width ts ≤ π.width ts := by
  obtain ⟨d_in, hin_step, hin_wid⟩ :=
    WeightedDerivation.introMultiset (R := R) ts π.catalyst π.init 0
  let d_mid := WeightedDerivation.ofPos (π.catalyst + 0) π.deriv
  obtain ⟨d_out, hout_step, hout_wid⟩ :=
    WeightedDerivation.elimMultiset (R := R) ts π.catalyst ({0} + π.terminals) 0
  let d_all : WeightedDerivation R π.init 0 ({0} + π.terminals) 0 :=
    (d_in.append d_mid).append (d_out.cast (by ac_rfl) rfl rfl rfl)
  have hD_sz : multisetSize ts π.catalyst ≤ π.size ts := by
    rw [CatTermRefutation.size_eq]
    have := π.deriv.multisetSize_init_le_size ts
    rw [multisetSize_add] at this
    exact (Nat.le_add_right _ _).trans this
  have hΦ_sz : multisetSize ts π.init ≤ π.size ts := by
    rw [CatTermRefutation.size_eq]
    have := π.deriv.multisetSize_init_le_size ts
    rw [multisetSize_add] at this
    exact (Nat.le_add_left _ _).trans this
  have hstep_mid : π.deriv.stepSize ts ≤ π.size ts := by
    rw [CatTermRefutation.size_eq]
    exact π.deriv.stepSize_le_size ts
  have hD_w : multisetWidth ts π.catalyst ≤ π.width ts := by
    rw [CatTermRefutation.width_eq]
    have := π.deriv.multisetWidth_init_le_width ts
    rw [multisetWidth_add] at this
    exact (le_max_left _ _).trans this
  have hΦ_w : multisetWidth ts π.init ≤ π.width ts := by
    rw [CatTermRefutation.width_eq]
    have := π.deriv.multisetWidth_init_le_width ts
    rw [multisetWidth_add] at this
    exact (le_max_right _ _).trans this
  have hterm_w : multisetWidth ts ({0} + π.terminals) ≤ π.width ts := by
    rw [CatTermRefutation.width_eq]
    have := π.deriv.multisetWidth_final_le_width ts
    simp only [multisetWidth_add, multisetWidth_singleton, clauseWidth_zero] at this ⊢
    omega
  refine ⟨{ init := π.init
            terminals := π.terminals
            init_mem := π.init_mem
            terminals_weak := π.terminals_weak
            deriv := d_all }, ?_, ?_⟩
  · simp only [WeightedTermRefutation.size, WeightedDerivation.size, d_all, d_mid,
      WeightedDerivation.stepSize_append, WeightedDerivation.stepSize_cast,
      WeightedDerivation.stepSize_ofPos, multisetSize_zero]
    have hsum : multisetSize ts π.catalyst + multisetSize ts π.init + π.deriv.stepSize ts =
        π.size ts := by
      rw [CatTermRefutation.size_eq, π.deriv.size_eq, multisetSize_add]
    omega
  · simp only [WeightedTermRefutation.width, CatTermRefutation.width_eq, d_all, d_mid,
      WeightedDerivation.width_append, WeightedDerivation.width_cast,
      WeightedDerivation.width_ofPos, multisetWidth_zero, add_zero] at hin_wid hout_wid ⊢
    rw [CatTermRefutation.width_eq] at hD_w hΦ_w hterm_w
    omega

/-- **Lemma 34 (`1 ⇒ 2`, with terminals)**: for a reversible rule set `R`, every `u-wP^T`
refutation of size `S` and width `w` yields a `CatP^T` refutation of size at most `2 * S` and
width at most `w`. -/
theorem lemma34_weighted_to_cat_terminals {ts : TermSystem V T} {R : RuleSet T}
    (hrev : ∀ F G, (F, G) ∈ R → (G, F) ∈ R) {φ : Formula T}
    (π : WeightedTermRefutation R φ) :
    ∃ π' : CatTermRefutation R φ,
      π'.size ts ≤ 2 * π.size ts ∧ π'.width ts ≤ π.width ts := by
  obtain ⟨I, E, d_c, hbal, hstep, hI, hwid⟩ := WeightedDerivation.toCatDerivation ts hrev π.deriv
  have hIE : I = E := by simpa using hbal
  subst hIE
  let d_cat : Derivation R (I + π.init) (I + {0} + π.terminals) :=
    d_c.cast (by ac_rfl) (by ac_rfl)
  refine ⟨{ catalyst := I
            init := π.init
            terminals := π.terminals
            init_mem := π.init_mem
            terminals_weak := π.terminals_weak
            deriv := d_cat }, ?_, ?_⟩
  · rw [CatTermRefutation.size_eq, Derivation.size_cast, d_c.size_eq]
    simp only [multisetSize_add, WeightedTermRefutation.size, WeightedDerivation.size,
      multisetSize_zero, add_zero]
    omega
  · rw [CatTermRefutation.width_eq, show d_cat = d_c.cast (by ac_rfl) (by ac_rfl) from rfl,
      Derivation.width_cast]
    exact hwid

end Lemma34

end Papers.lipics_itcs_2026_8
