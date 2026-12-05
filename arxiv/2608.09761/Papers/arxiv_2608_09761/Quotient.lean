module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Nidhögg, "Certified Split Windows
   for Parallel Lexing: Recovering Boundaries Where No Byte Certifies", arXiv:2608.09761,
   https://arxiv.org/abs/2608.09761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09761.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Single Occupancy, the Finite Quotient, and Congruence

This module formalizes the first part of Section 5 of Nicklas Nidhögg, *Certified Split Windows
for Parallel Lexing: Recovering Boundaries Where No Byte Certifies* (`arXiv:2608.09761`):
Invariant 1 (Single occupancy), the finite quotient key $\kappa(C) = (B, m)$, and Lemma 2
(depth-aligned congruence).

## Main definitions

- `SingleOccupancy`, `BoundedOrigins`, `AllLive`, `NoInWindowAtStart`: structural invariants of
  reachable clouds.
- `CloudKey`: the finite quotient key $\kappa(C) = (B, m)$ pairing the `before`-support Boolean
  map $B$ with the saturated in-window origin count $m : Q^+ \to \{0, 1, 2\}$.
- `cloudKey`, `initKey`, `keyStep`, `runKey`, `keyIsEmpty`, `keyIsCertified`: quotient map,
  transition system, and key predicates.

## Main results

- `singleOccupancy_runCloud` (Invariant 1, `inv:single`): every surviving in-window origin in a
  reachable cloud occupies at most one state.
- `card_cloudKey`: exact key-space cardinality $|\mathrm{CloudKey}(M)| = 6^{|Q^+|}$.
- `cloudKey_cloudStep`, `congruence_of_fresh`, `congruence_depth_aligned` (Lemma 2,
  `lem:congruence`): key congruence under fresh offsets and depth-aligned search steps, including
  emptiness and certification-verdict agreement.
- `congruence_suffix`: suffix-level congruence for arbitrary continuations.
-/

public section

namespace Papers.arxiv_2608_09761

universe u v

/-! ### Reachable-cloud invariants and Invariant 1 (Single occupancy) -/

section Invariants

variable {α : Type u} {σ : Type v}

/-- Every state appearing in `C` is live. -/
def AllLive (M : DFA α σ) (C : Cloud σ) : Prop :=
  ∀ p ∈ C, IsLive M p.1

/-- **Invariant 1 (`inv:single`, Single occupancy)**: each surviving in-window origin occupies at
most one state. -/
def SingleOccupancy (C : Cloud σ) : Prop :=
  ∀ (q₁ q₂ : σ) (o : ℕ), (q₁, Origin.offset o) ∈ C → (q₂, Origin.offset o) ∈ C → q₁ = q₂

/-- Every in-window origin in `C` is strictly less than `j` (freshness of offset `j`). -/
def BoundedOrigins (C : Cloud σ) (j : ℕ) : Prop :=
  ∀ (q : σ) (o : ℕ), (q, Origin.offset o) ∈ C → o < j

/-- When `M.start` is not re-entrant, `M.start` carries no in-window origin in `C`. -/
def NoInWindowAtStart (M : DFA α σ) (C : Cloud σ) : Prop :=
  ¬ IsReentrant M → ∀ o : ℕ, (M.start, Origin.offset o) ∉ C

/-- Characterization of `AllLive`. -/
theorem allLive_iff {M : DFA α σ} {C : Cloud σ} :
    AllLive M C ↔ ∀ p ∈ C, IsLive M p.1 := by
  rfl

/-- Characterization of `SingleOccupancy`. -/
theorem singleOccupancy_iff {C : Cloud σ} :
    SingleOccupancy C ↔
      ∀ (q₁ q₂ : σ) (o : ℕ), (q₁, Origin.offset o) ∈ C → (q₂, Origin.offset o) ∈ C → q₁ = q₂ := by
  rfl

/-- Characterization of `BoundedOrigins`. -/
theorem boundedOrigins_iff {C : Cloud σ} {j : ℕ} :
    BoundedOrigins C j ↔ ∀ (q : σ) (o : ℕ), (q, Origin.offset o) ∈ C → o < j := by
  rfl

/-- Characterization of `NoInWindowAtStart`. -/
theorem noInWindowAtStart_iff {M : DFA α σ} {C : Cloud σ} :
    NoInWindowAtStart M C ↔ ¬ IsReentrant M → ∀ o : ℕ, (M.start, Origin.offset o) ∉ C := by
  rfl

/-- `cloudStep` preserves `AllLive`. -/
theorem allLive_cloudStep (M : DFA α σ) (C : Cloud σ) (b : α) (j : ℕ) :
    AllLive M (cloudStep M C b j) :=
  fun _ hp ↦ isLive_of_mem_cloudStep hp

/-- `cloudStep` preserves `NoInWindowAtStart`. -/
theorem noInWindowAtStart_cloudStep (M : DFA α σ) (C : Cloud σ) (b : α) (j : ℕ) :
    NoInWindowAtStart M (cloudStep M C b j) :=
  fun hnr o ↦ not_mem_cloudStep_start_of_not_isReentrant hnr (Origin.offset o)

/-- `cloudStep` advances `BoundedOrigins` from `j` to `j + 1`. -/
theorem boundedOrigins_cloudStep {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ}
    (hb : BoundedOrigins C j) : BoundedOrigins (cloudStep M C b j) (j + 1) := by
  intro q o hp
  rw [mem_cloudStep_iff] at hp
  rcases hp with ⟨q₀, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩
  · have hω : Origin.offset o = directOrigin M q₀ ω₀ j := congrArg Prod.snd heq
    by_cases hren : ¬ IsReentrant M ∧ q₀ = M.start
    · rw [hren.2, directOrigin_start_of_not_isReentrant hren.1] at hω
      injection hω with ho
      omega
    · have hkeep : IsReentrant M ∨ q₀ ≠ M.start := by tauto
      rw [directOrigin_eq_self hkeep] at hω
      subst hω
      exact Nat.lt_succ_of_lt (hb q₀ o hmem)
  · have hω : Origin.offset o = Origin.offset j := congrArg Prod.snd heq
    injection hω with ho
    omega

/-- `cloudStep` preserves `SingleOccupancy` when `j` is fresh for `C`. -/
theorem singleOccupancy_cloudStep {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ}
    (hso : SingleOccupancy C) (hb : BoundedOrigins C j) :
    SingleOccupancy (cloudStep M C b j) := by
  have hsrc : ∀ {q : σ} {o : ℕ}, (q, Origin.offset o) ∈ cloudStep M C b j →
      (o = j ∧ q = M.step M.start b) ∨
      (o < j ∧ ∃ q₀ : σ, (q₀, Origin.offset o) ∈ C ∧ q = M.step q₀ b) := by
    intro q o hp
    rw [mem_cloudStep_iff] at hp
    rcases hp with ⟨q₀, ω₀, hmem, _, _, heq⟩ | ⟨_, _, heq⟩
    · have hq : q = M.step q₀ b := congrArg Prod.fst heq
      have hω : Origin.offset o = directOrigin M q₀ ω₀ j := congrArg Prod.snd heq
      by_cases hren : ¬ IsReentrant M ∧ q₀ = M.start
      · rw [hren.2, directOrigin_start_of_not_isReentrant hren.1] at hω
        injection hω with ho
        exact Or.inl ⟨ho, hren.2 ▸ hq⟩
      · have hkeep : IsReentrant M ∨ q₀ ≠ M.start := by tauto
        rw [directOrigin_eq_self hkeep] at hω
        subst hω
        exact Or.inr ⟨hb q₀ o hmem, q₀, hmem, hq⟩
    · have hq : q = M.step M.start b := congrArg Prod.fst heq
      have hω : Origin.offset o = Origin.offset j := congrArg Prod.snd heq
      injection hω with ho
      exact Or.inl ⟨ho, hq⟩
  intro q₁ q₂ o h₁ h₂
  rcases hsrc h₁ with ⟨rfl, rfl⟩ | ⟨hlt₁, p₁, hp₁, rfl⟩
  · rcases hsrc h₂ with ⟨_, rfl⟩ | ⟨hlt₂, _⟩
    · rfl
    · omega
  · rcases hsrc h₂ with ⟨rfl, _⟩ | ⟨_, p₂, hp₂, rfl⟩
    · omega
    · rw [hso p₁ p₂ o hp₁ hp₂]

/-- **Invariant 1 (`inv:single`, Single occupancy)**: in every reachable cloud `runCloud M w`,
each surviving in-window origin occupies at most one state. -/
theorem singleOccupancy_runCloud (M : DFA α σ) (w : List α) :
    SingleOccupancy (runCloud M w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q₁ q₂ o h₁
    simp [runCloud_nil] at h₁
  | append_singleton u b ih =>
    rw [runCloud_append_singleton]
    exact singleOccupancy_cloudStep ih (fun q o h ↦ origin_lt_length_of_mem_runCloud h)

/-- Every reachable cloud `runCloud M w` satisfies `AllLive`. -/
theorem allLive_runCloud' (M : DFA α σ) (w : List α) : AllLive M (runCloud M w) :=
  allLive_runCloud M w

/-- Every reachable cloud `runCloud M w` satisfies `BoundedOrigins (runCloud M w) w.length`. -/
theorem boundedOrigins_runCloud (M : DFA α σ) (w : List α) :
    BoundedOrigins (runCloud M w) w.length :=
  fun _ _ h ↦ origin_lt_length_of_mem_runCloud h

/-- Every reachable cloud `runCloud M w` satisfies `NoInWindowAtStart`. -/
theorem noInWindowAtStart_runCloud (M : DFA α σ) (w : List α) :
    NoInWindowAtStart M (runCloud M w) :=
  fun hnr o ↦ not_mem_runCloud_start_offset_of_not_isReentrant hnr w o

end Invariants

/-! ### The finite quotient `CloudKey` and Lemma 2 (Congruence) -/

section QuotientKey

variable {α : Type u} {σ : Type v}

/-- Quotient key $\kappa(C) = (B, m)$ of a cloud over live states $Q^+$:
- `before q` records whether `(q, Origin.before) ∈ C`,
- `inWindow q` records the number of distinct in-window origins at `q`, saturated at `2`. -/
@[ext]
structure CloudKey (M : DFA α σ) : Type v where
  /-- Whether state `q` carries the pre-window origin `Origin.before`. -/
  before : LiveState M → Bool
  /-- Saturated count $\min(2, |\{o \mid (q, o) \in C\}|)$ of in-window origins at `q`. -/
  inWindow : LiveState M → Fin 3

/-- Canonical equivalence `CloudKey M ≃ (LiveState M → Bool × Fin 3)`. -/
def cloudKeyEquiv (M : DFA α σ) : CloudKey M ≃ (LiveState M → Bool × Fin 3) where
  toFun k q := (k.before q, k.inWindow q)
  invFun f := ⟨fun q ↦ (f q).1, fun q ↦ (f q).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCloudKey {M : DFA α σ} [Fintype (LiveState M)] [DecidableEq σ] :
    Fintype (CloudKey M) :=
  Fintype.ofEquiv (LiveState M → Bool × Fin 3) (cloudKeyEquiv M).symm

instance instDecidableEqCloudKey {M : DFA α σ} [Fintype (LiveState M)] :
    DecidableEq (CloudKey M) :=
  (cloudKeyEquiv M).decidableEq

/-- Exact cardinality of the quotient key space: $|\mathrm{CloudKey}(M)| = 6^{|Q^+|}$. -/
theorem card_cloudKey (M : DFA α σ) [Fintype (LiveState M)] [DecidableEq σ] :
    Fintype.card (CloudKey M) = 6 ^ Fintype.card (LiveState M) := by
  rw [Fintype.card_congr (cloudKeyEquiv M), Fintype.card_fun, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]

/-- Saturated cardinality $\min(2, |S|)$ as an element of `Fin 3`. -/
private noncomputable def satTwo (S : Set ℕ) : Fin 3 := by
  classical
  exact if ¬ S.Nonempty then 0 else if S.Subsingleton then 1 else 2

private theorem satTwo_eq_zero_iff (S : Set ℕ) : satTwo S = 0 ↔ S = ∅ := by
  classical
  unfold satTwo
  by_cases hne : S.Nonempty
  · by_cases hsub : S.Subsingleton
    · simp [hne, hsub, hne.ne_empty]
    · simp [hne, hsub, hne.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private theorem satTwo_eq_one_iff (S : Set ℕ) : satTwo S = 1 ↔ S.Nonempty ∧ S.Subsingleton := by
  classical
  unfold satTwo
  by_cases hne : S.Nonempty
  · by_cases hsub : S.Subsingleton
    · simp [hne, hsub]
    · simp [hne, hsub]
  · simp [hne]

private theorem satTwo_eq_two_iff (S : Set ℕ) :
    satTwo S = 2 ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  classical
  unfold satTwo
  by_cases hne : S.Nonempty
  · by_cases hsub : S.Subsingleton
    · constructor
      · simp [hne, hsub]
      · rintro ⟨a, ha, b, hb, hab⟩
        exact absurd (hsub ha hb) hab
    · simp only [hne, not_true_eq_false, ↓reduceIte, hsub, true_iff]
      rw [Set.not_subsingleton_iff] at hsub
      exact hsub
  · constructor
    · simp [hne]
    · rintro ⟨a, ha, _⟩
      exact absurd ⟨a, ha⟩ hne

private theorem satTwo_val_eq_min_ncard {S : Set ℕ} (hfin : S.Finite) :
    (satTwo S).val = min 2 S.ncard := by
  by_cases h0 : satTwo S = 0
  · rw [h0]
    have hempty := (satTwo_eq_zero_iff S).mp h0
    simp [hempty]
  · by_cases h1 : satTwo S = 1
    · rw [h1]
      obtain ⟨⟨a, ha⟩, hsub⟩ := (satTwo_eq_one_iff S).mp h1
      have hS : S = {a} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx ha) (Set.singleton_subset_iff.mpr ha)
      simp [hS]
    · have h2 : satTwo S = 2 := by
        have hlt := (satTwo S).isLt
        have hv0 : (satTwo S).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hv1 : (satTwo S).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        exact Fin.ext (by omega)
      rw [h2]
      obtain ⟨a, ha, b, hb, hab⟩ := (satTwo_eq_two_iff S).mp h2
      have hsub : ({a, b} : Set ℕ) ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ S.ncard := by
        calc
          2 = ({a, b} : Set ℕ).ncard := (Set.ncard_pair hab).symm
          _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin
      simp [Nat.min_eq_left hcard]

/-- Quotient map $\kappa(C) = (B, m)$ sending a cloud `C` to its `CloudKey M`. -/
noncomputable def cloudKey (M : DFA α σ) (C : Cloud σ) : CloudKey M := by
  classical
  exact
    { before := fun q ↦ decide ((q.1, Origin.before) ∈ C)
      inWindow := fun q ↦ satTwo { o : ℕ | (q.1, Origin.offset o) ∈ C } }

theorem cloudKey_before_eq_true_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).before q = true ↔ (q.1, Origin.before) ∈ C := by
  classical
  simp [cloudKey]

theorem cloudKey_before_eq_false_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).before q = false ↔ (q.1, Origin.before) ∉ C := by
  classical
  simp [cloudKey]

theorem cloudKey_inWindow_eq_zero_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).inWindow q = 0 ↔ ∀ o : ℕ, (q.1, Origin.offset o) ∉ C := by
  classical
  change satTwo { o : ℕ | (q.1, Origin.offset o) ∈ C } = 0 ↔ _
  rw [satTwo_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  rfl

theorem cloudKey_inWindow_ne_zero_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).inWindow q ≠ 0 ↔ ∃ o : ℕ, (q.1, Origin.offset o) ∈ C := by
  rw [ne_eq, cloudKey_inWindow_eq_zero_iff]
  push Not
  rfl

theorem cloudKey_inWindow_eq_one_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).inWindow q = 1 ↔
      (∃ o : ℕ, (q.1, Origin.offset o) ∈ C) ∧
      ∀ o₁ o₂ : ℕ, (q.1, Origin.offset o₁) ∈ C → (q.1, Origin.offset o₂) ∈ C → o₁ = o₂ := by
  classical
  change satTwo { o : ℕ | (q.1, Origin.offset o) ∈ C } = 1 ↔ _
  rw [satTwo_eq_one_iff]
  constructor
  · rintro ⟨⟨o, ho⟩, hsub⟩
    exact ⟨⟨o, ho⟩, fun o₁ o₂ h₁ h₂ ↦ hsub h₁ h₂⟩
  · rintro ⟨⟨o, ho⟩, hsub⟩
    exact ⟨⟨o, ho⟩, fun o₁ h₁ o₂ h₂ ↦ hsub o₁ o₂ h₁ h₂⟩

theorem cloudKey_inWindow_eq_two_iff {M : DFA α σ} {C : Cloud σ} {q : LiveState M} :
    (cloudKey M C).inWindow q = 2 ↔
      ∃ o₁ o₂ : ℕ, (q.1, Origin.offset o₁) ∈ C ∧ (q.1, Origin.offset o₂) ∈ C ∧ o₁ ≠ o₂ := by
  classical
  change satTwo { o : ℕ | (q.1, Origin.offset o) ∈ C } = 2 ↔ _
  rw [satTwo_eq_two_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨a, b, ha, hb, hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩; exact ⟨a, ha, b, hb, hab⟩

/-- On any cloud with bounded (hence finite) in-window origins, `(cloudKey M C).inWindow q` equals
$\min(2, |\{o \mid (q, o) \in C\}|)$. -/
theorem cloudKey_inWindow_val_eq_min_ncard {M : DFA α σ} {C : Cloud σ} {j : ℕ}
    (hb : BoundedOrigins C j) (q : LiveState M) :
    ((cloudKey M C).inWindow q).val = min 2 { o : ℕ | (q.1, Origin.offset o) ∈ C }.ncard := by
  have hfin : { o : ℕ | (q.1, Origin.offset o) ∈ C }.Finite :=
    (Set.finite_lt_nat j).subset (fun o ho ↦ hb q.1 o ho)
  simpa [cloudKey] using satTwo_val_eq_min_ncard hfin

/-- Key-level emptiness predicate: no state carries `before` or any in-window origin. -/
def keyIsEmpty (M : DFA α σ) (k : CloudKey M) : Prop :=
  ∀ q : LiveState M, k.before q = false ∧ k.inWindow q = 0

/-- Key-level certification predicate: $B = \varnothing$ and total in-window count is `1`. -/
def keyIsCertified (M : DFA α σ) (k : CloudKey M) : Prop :=
  (∀ q : LiveState M, k.before q = false) ∧
    ∃ q : LiveState M, k.inWindow q = 1 ∧ ∀ q' : LiveState M, q' ≠ q → k.inWindow q' = 0

/-- Key-level acceptance gate: some occupied live state is accepting. -/
def keyGateOpen (M : DFA α σ) (k : CloudKey M) : Prop :=
  ∃ q : LiveState M, (k.before q = true ∨ k.inWindow q ≠ 0) ∧ q.1 ∈ M.accept

/-- Key-level non-re-entrant `M.start` rename trigger. -/
def keyRenameFires (M : DFA α σ) (k : CloudKey M) : Prop :=
  ¬ IsReentrant M ∧ ∃ h : IsLive M M.start, k.before ⟨M.start, h⟩ = true

/-- Key-level fresh-origin arrival at target `q'` on byte `b`. -/
def keyFreshAt (M : DFA α σ) (k : CloudKey M) (b : α) (q' : LiveState M) : Prop :=
  M.step M.start b = q'.1 ∧ (keyGateOpen M k ∨ keyRenameFires M k)

/-- Characterization of `keyIsEmpty`. -/
theorem keyIsEmpty_iff {M : DFA α σ} {k : CloudKey M} :
    keyIsEmpty M k ↔ ∀ q : LiveState M, k.before q = false ∧ k.inWindow q = 0 := by
  rfl

/-- Characterization of `keyIsCertified`. -/
theorem keyIsCertified_iff {M : DFA α σ} {k : CloudKey M} :
    keyIsCertified M k ↔
      (∀ q : LiveState M, k.before q = false) ∧
      ∃ q : LiveState M, k.inWindow q = 1 ∧ ∀ q' : LiveState M, q' ≠ q → k.inWindow q' = 0 := by
  rfl

/-- Characterization of `keyGateOpen`. -/
theorem keyGateOpen_iff {M : DFA α σ} {k : CloudKey M} :
    keyGateOpen M k ↔
      ∃ q : LiveState M, (k.before q = true ∨ k.inWindow q ≠ 0) ∧ q.1 ∈ M.accept := by
  rfl

/-- Characterization of `keyRenameFires`. -/
theorem keyRenameFires_iff {M : DFA α σ} {k : CloudKey M} :
    keyRenameFires M k ↔
      ¬ IsReentrant M ∧ ∃ h : IsLive M M.start, k.before ⟨M.start, h⟩ = true := by
  rfl

/-- Characterization of `keyFreshAt`. -/
theorem keyFreshAt_iff {M : DFA α σ} {k : CloudKey M} {b : α} {q' : LiveState M} :
    keyFreshAt M k b q' ↔ M.step M.start b = q'.1 ∧ (keyGateOpen M k ∨ keyRenameFires M k) := by
  rfl

/-- Abstract key transition function $\mathrm{keyStep}(k, b)$ agreeing with $\kappa \circ
\mathrm{cloudStep}$ on all clouds satisfying the reachability invariants. -/
noncomputable def keyStep (M : DFA α σ) (k : CloudKey M) (b : α) : CloudKey M := by
  classical
  exact
    { before := fun q' ↦
        decide (∃ q : LiveState M, k.before q = true ∧
          (IsReentrant M ∨ q.1 ≠ M.start) ∧ M.step q.1 b = q'.1)
      inWindow := fun q' ↦
        if (∀ q : LiveState M, M.step q.1 b = q'.1 → k.inWindow q = 0) ∧ ¬ keyFreshAt M k b q' then
          0
        else if
          ((∀ q : LiveState M, M.step q.1 b = q'.1 → k.inWindow q = 0) ∧ keyFreshAt M k b q') ∨
          ((∃ q : LiveState M, M.step q.1 b = q'.1 ∧ k.inWindow q = 1 ∧
              ∀ q₂ : LiveState M, M.step q₂.1 b = q'.1 → q₂ ≠ q → k.inWindow q₂ = 0) ∧
            ¬ keyFreshAt M k b q') then
          1
        else 2 }

/-- Initial key `cloudKey M (initCloud M)`. -/
def initKey (M : DFA α σ) : CloudKey M :=
  { before := fun _ ↦ true
    inWindow := fun _ ↦ 0 }

/-- Iterated key transition along a word `w`. -/
noncomputable def runKey (M : DFA α σ) : CloudKey M → List α → CloudKey M
  | k, [] => k
  | k, b :: w => runKey M (keyStep M k b) w

theorem keyStep_before_eq_true_iff {M : DFA α σ} {k : CloudKey M} {b : α} {q' : LiveState M} :
    (keyStep M k b).before q' = true ↔
      ∃ q : LiveState M, k.before q = true ∧
        (IsReentrant M ∨ q.1 ≠ M.start) ∧ M.step q.1 b = q'.1 := by
  classical
  simp [keyStep]

theorem keyStep_inWindow_eq_zero_iff {M : DFA α σ} {k : CloudKey M} {b : α} {q' : LiveState M} :
    (keyStep M k b).inWindow q' = 0 ↔
      (∀ q : LiveState M, M.step q.1 b = q'.1 → k.inWindow q = 0) ∧ ¬ keyFreshAt M k b q' := by
  classical
  simp only [keyStep]
  split_ifs with h0 h1
  · exact iff_of_true rfl h0
  · exact iff_of_false (by decide) h0
  · exact iff_of_false (by decide) h0

theorem keyStep_inWindow_eq_one_iff {M : DFA α σ} {k : CloudKey M} {b : α} {q' : LiveState M} :
    (keyStep M k b).inWindow q' = 1 ↔
      ((∀ q : LiveState M, M.step q.1 b = q'.1 → k.inWindow q = 0) ∧ keyFreshAt M k b q') ∨
      ((∃ q : LiveState M, M.step q.1 b = q'.1 ∧ k.inWindow q = 1 ∧
          ∀ q₂ : LiveState M, M.step q₂.1 b = q'.1 → q₂ ≠ q → k.inWindow q₂ = 0) ∧
        ¬ keyFreshAt M k b q') := by
  classical
  simp only [keyStep]
  split_ifs with h0 h1
  · constructor
    · intro h; simp at h
    · rintro (⟨_, hfr⟩ | ⟨⟨q, hst, hq1, _⟩, _⟩)
      · exact absurd hfr h0.2
      · have hq0 := h0.1 q hst
        rw [hq0] at hq1
        simp at hq1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1

@[simp]
theorem initKey_before (M : DFA α σ) (q : LiveState M) : (initKey M).before q = true := by
  rfl

@[simp]
theorem initKey_inWindow (M : DFA α σ) (q : LiveState M) : (initKey M).inWindow q = 0 := by
  rfl

theorem cloudKey_initCloud (M : DFA α σ) : cloudKey M (initCloud M) = initKey M := by
  ext q
  · simp only [initKey_before]
    exact cloudKey_before_eq_true_iff.mpr (mem_initCloud.mpr ⟨q.2, rfl⟩)
  · simp only [initKey_inWindow]
    have h0 : (cloudKey M (initCloud M)).inWindow q = 0 := by
      rw [cloudKey_inWindow_eq_zero_iff]
      intro o ho
      simp [mem_initCloud] at ho
    exact congrArg Fin.val h0

theorem keyIsEmpty_cloudKey_iff {M : DFA α σ} {C : Cloud σ} (hlive : AllLive M C) :
    keyIsEmpty M (cloudKey M C) ↔ C = ∅ := by
  constructor
  · intro hemp
    ext ⟨q, ω⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    have hq : IsLive M q := hlive _ hmem
    obtain ⟨hb, hi⟩ := hemp ⟨q, hq⟩
    cases ω with
    | before => exact (cloudKey_before_eq_false_iff.mp hb) hmem
    | offset o => exact (cloudKey_inWindow_eq_zero_iff.mp hi) o hmem
  · rintro rfl q
    refine ⟨cloudKey_before_eq_false_iff.mpr (by simp),
      cloudKey_inWindow_eq_zero_iff.mpr (fun _ ↦ by simp)⟩

theorem keyIsEmpty_initKey_iff (M : DFA α σ) :
    keyIsEmpty M (initKey M) ↔ IsEmpty (LiveState M) := by
  constructor
  · intro h
    refine ⟨fun q ↦ ?_⟩
    have := (h q).1
    simp [initKey] at this
  · intro h q
    exact (h.false q).elim

theorem not_keyIsCertified_initKey (M : DFA α σ) :
    ¬ keyIsCertified M (initKey M) := by
  rintro ⟨_, q, h1, _⟩
  simp [initKey] at h1

theorem keyIsEmpty_keyStep_of_keyIsEmpty {M : DFA α σ} {k : CloudKey M} (h : keyIsEmpty M k)
    (b : α) : keyIsEmpty M (keyStep M k b) := by
  have hngate : ¬ keyGateOpen M k := by
    rintro ⟨q, hocc, _⟩
    obtain ⟨hb, hi⟩ := h q
    rcases hocc with hb' | hi'
    · rw [hb] at hb'; simp at hb'
    · exact hi' hi
  have hnren : ¬ keyRenameFires M k := by
    rintro ⟨_, hst, hb'⟩
    have := (h ⟨M.start, hst⟩).1
    rw [this] at hb'; simp at hb'
  have hnfresh : ∀ q', ¬ keyFreshAt M k b q' := by
    rintro q' ⟨_, hg | hr⟩
    · exact hngate hg
    · exact hnren hr
  intro q'
  constructor
  · rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨q, hb', _⟩ := keyStep_before_eq_true_iff.mp ht
    have := (h q).1
    rw [this] at hb'; simp at hb'
  · rw [keyStep_inWindow_eq_zero_iff]
    exact ⟨fun q _ ↦ (h q).2, hnfresh q'⟩

theorem not_keyIsCertified_of_keyIsEmpty {M : DFA α σ} {k : CloudKey M} (h : keyIsEmpty M k) :
    ¬ keyIsCertified M k := by
  rintro ⟨_, q, h1, _⟩
  have h0 := (h q).2
  rw [h0] at h1
  simp at h1

/-- Key certification agrees with cloud unanimity on any cloud satisfying `AllLive` and
`SingleOccupancy`. -/
theorem keyIsCertified_cloudKey_iff {M : DFA α σ} {C : Cloud σ}
    (hlive : AllLive M C) (hso : SingleOccupancy C) :
    keyIsCertified M (cloudKey M C) ↔
      ∃ o : ℕ, C.Nonempty ∧ ∀ p ∈ C, p.2 = Origin.offset o := by
  constructor
  · rintro ⟨hnb, q₀, hq1, hqother⟩
    obtain ⟨⟨o, ho⟩, huniq⟩ := cloudKey_inWindow_eq_one_iff.mp hq1
    refine ⟨o, ⟨(q₀.1, Origin.offset o), ho⟩, ?_⟩
    rintro ⟨q, ω⟩ hmem
    have hq : IsLive M q := hlive _ hmem
    cases ω with
    | before =>
      exact absurd hmem (cloudKey_before_eq_false_iff.mp (hnb ⟨q, hq⟩))
    | offset o' =>
      by_cases hqq : (⟨q, hq⟩ : LiveState M) = q₀
      · have hqeq : q = q₀.1 := congrArg Subtype.val hqq
        subst hqeq
        exact congrArg Origin.offset (huniq o' o hmem ho)
      · exact absurd hmem (cloudKey_inWindow_eq_zero_iff.mp (hqother ⟨q, hq⟩ hqq) o')
  · rintro ⟨o, ⟨⟨q₀, ω₀⟩, hmem₀⟩, huniv⟩
    have hω₀ : ω₀ = Origin.offset o := huniv _ hmem₀
    subst hω₀
    have hq₀ : IsLive M q₀ := hlive _ hmem₀
    refine ⟨?_, ⟨q₀, hq₀⟩, ?_, ?_⟩
    · intro q
      rw [cloudKey_before_eq_false_iff]
      intro hmem
      have := huniv _ hmem
      simp at this
    · rw [cloudKey_inWindow_eq_one_iff]
      refine ⟨⟨o, hmem₀⟩, fun o₁ o₂ h₁ h₂ ↦ ?_⟩
      have ho₁ := huniv _ h₁
      have ho₂ := huniv _ h₂
      injection ho₁ with e₁
      injection ho₂ with e₂
      exact e₁.trans e₂.symm
    · intro q' hne
      rw [cloudKey_inWindow_eq_zero_iff]
      intro o' hmem'
      have ho' := huniv _ hmem'
      injection ho' with e'
      subst e'
      have hqeq : q'.1 = q₀ := hso q'.1 q₀ o' hmem' hmem₀
      exact hne (Subtype.ext hqeq)

/-- On any reachable cloud `runCloud M w`, `keyIsCertified` characterizes `∃ o, ModelCertifies M w
o`. -/
theorem keyIsCertified_runCloud_iff (M : DFA α σ) (w : List α) :
    keyIsCertified M (cloudKey M (runCloud M w)) ↔ ∃ o : ℕ, ModelCertifies M w o := by
  rw [keyIsCertified_cloudKey_iff (allLive_runCloud' M w) (singleOccupancy_runCloud M w)]
  constructor
  · rintro ⟨o, hne, huniv⟩
    obtain ⟨⟨q, ω⟩, hp⟩ := hne
    have hω : ω = Origin.offset o := huniv _ hp
    subst hω
    have ho_lt : o < w.length := origin_lt_length_of_mem_runCloud hp
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    exact ⟨o, modelCertifies_iff.mpr ⟨hw_ne, ho_lt, ⟨(q, Origin.offset o), hp⟩, huniv⟩⟩
  · rintro ⟨o, hcert⟩
    rw [modelCertifies_iff] at hcert
    exact ⟨o, hcert.2.2.1, hcert.2.2.2⟩

/-- Core quotient commutation lemma: on any cloud `C` satisfying `SingleOccupancy`,
`NoInWindowAtStart`, and `BoundedOrigins C j`, stepping `C` on byte `b` at fresh offset `j`
commutes with `cloudKey` and `keyStep`. -/
theorem cloudKey_cloudStep {M : DFA α σ} {C : Cloud σ} {b : α} {j : ℕ}
    (hso : SingleOccupancy C) (hns : NoInWindowAtStart M C)
    (hb : BoundedOrigins C j) :
    cloudKey M (cloudStep M C b j) = keyStep M (cloudKey M C) b := by
  classical
  -- Step 1: Identify acceptance gate and rename trigger on C with keyGateOpen and keyRenameFires.
  have hgate : (∃ q ω, (q, ω) ∈ C ∧ IsLive M q ∧ q ∈ M.accept) ↔
      keyGateOpen M (cloudKey M C) := by
    constructor
    · rintro ⟨q, ω, hmem, hq, hacc⟩
      refine ⟨⟨q, hq⟩, ?_, hacc⟩
      cases ω with
      | before => exact Or.inl (cloudKey_before_eq_true_iff.mpr hmem)
      | offset o => exact Or.inr (cloudKey_inWindow_ne_zero_iff.mpr ⟨o, hmem⟩)
    · rintro ⟨q, hocc, hacc⟩
      rcases hocc with hbef | hoff
      · exact ⟨q.1, Origin.before, cloudKey_before_eq_true_iff.mp hbef, q.2, hacc⟩
      · obtain ⟨o, ho⟩ := cloudKey_inWindow_ne_zero_iff.mp hoff
        exact ⟨q.1, Origin.offset o, ho, q.2, hacc⟩
  have hren : (¬ IsReentrant M ∧ ∃ ω, (M.start, ω) ∈ C ∧ IsLive M M.start) ↔
      keyRenameFires M (cloudKey M C) := by
    constructor
    · rintro ⟨hnr, ω, hmem, hst⟩
      cases ω with
      | before => exact ⟨hnr, hst, cloudKey_before_eq_true_iff.mpr hmem⟩
      | offset o => exact absurd hmem (hns hnr o)
    · rintro ⟨hnr, hst, hbef⟩
      exact ⟨hnr, Origin.before, cloudKey_before_eq_true_iff.mp hbef, hst⟩
  -- Step 2: Characterize in-window membership in cloudStep M C b j at live state q'.
  have hmem_off : ∀ (q' : LiveState M) (o : ℕ),
      (q'.1, Origin.offset o) ∈ cloudStep M C b j ↔
        (o < j ∧ ∃ q : LiveState M, M.step q.1 b = q'.1 ∧ (q.1, Origin.offset o) ∈ C) ∨
        (o = j ∧ keyFreshAt M (cloudKey M C) b q') := by
    intro q' o
    rw [mem_cloudStep_iff]
    constructor
    · rintro (⟨q, ω, hmem, hq, _, heq⟩ | ⟨hacc, _, heq⟩)
      · have hstep : M.step q b = q'.1 := (congrArg Prod.fst heq).symm
        have hω : Origin.offset o = directOrigin M q ω j := congrArg Prod.snd heq
        by_cases hr : ¬ IsReentrant M ∧ q = M.start
        · rw [hr.2, directOrigin_start_of_not_isReentrant hr.1] at hω
          injection hω with ho
          refine Or.inr ⟨ho, hr.2 ▸ hstep, Or.inr (hren.mp ⟨hr.1, ω, hr.2 ▸ hmem, hr.2 ▸ hq⟩)⟩
        · have hkeep : IsReentrant M ∨ q ≠ M.start := by tauto
          rw [directOrigin_eq_self hkeep] at hω
          subst hω
          exact Or.inl ⟨hb q o hmem, ⟨q, hq⟩, hstep, hmem⟩
      · have hstep : M.step M.start b = q'.1 := (congrArg Prod.fst heq).symm
        have hω : Origin.offset o = Origin.offset j := congrArg Prod.snd heq
        injection hω with ho
        exact Or.inr ⟨ho, hstep, Or.inl (hgate.mp hacc)⟩
    · rintro (⟨_, q, hstep, hmem⟩ | ⟨rfl, hstep, hg | hr⟩)
      · have hkeep : IsReentrant M ∨ q.1 ≠ M.start := by
          by_cases hst : q.1 = M.start
          · by_cases hre : IsReentrant M
            · exact Or.inl hre
            · exact absurd (hst ▸ hmem) (hns hre o)
          · exact Or.inr hst
        left
        refine ⟨q.1, Origin.offset o, hmem, q.2, hstep.symm ▸ q'.2, ?_⟩
        rw [hstep, directOrigin_eq_self hkeep]
      · right
        exact ⟨hgate.mpr hg, hstep.symm ▸ q'.2, by rw [hstep]⟩
      · obtain ⟨hnr, ω, hmem, hst⟩ := hren.mpr hr
        left
        refine ⟨M.start, ω, hmem, hst, hstep.symm ▸ q'.2, ?_⟩
        rw [hstep, directOrigin_start_of_not_isReentrant hnr]
  -- Step 3: Prove equality on both fields of CloudKey M.
  ext q'
  · -- Field `before`
    apply Bool.eq_iff_iff.mpr
    rw [cloudKey_before_eq_true_iff, mem_cloudStep_iff, keyStep_before_eq_true_iff]
    constructor
    · rintro (⟨q, ω, hmem, hq, _, heq⟩ | ⟨_, _, heq⟩)
      · have hstep : M.step q b = q'.1 := (congrArg Prod.fst heq).symm
        have hω : Origin.before = directOrigin M q ω j := congrArg Prod.snd heq
        by_cases hr : ¬ IsReentrant M ∧ q = M.start
        · rw [hr.2, directOrigin_start_of_not_isReentrant hr.1] at hω
          simp at hω
        · have hkeep : IsReentrant M ∨ q ≠ M.start := by tauto
          rw [directOrigin_eq_self hkeep] at hω
          subst hω
          exact ⟨⟨q, hq⟩, cloudKey_before_eq_true_iff.mpr hmem, hkeep, hstep⟩
      · have hω : Origin.before = Origin.offset j := congrArg Prod.snd heq
        simp at hω
    · rintro ⟨q, hbef, hkeep, hstep⟩
      left
      refine ⟨q.1, Origin.before, cloudKey_before_eq_true_iff.mp hbef, q.2,
        hstep.symm ▸ q'.2, ?_⟩
      rw [hstep, directOrigin_eq_self hkeep]
  · -- Field `inWindow`
    have hzero : (cloudKey M (cloudStep M C b j)).inWindow q' = 0 ↔
        (∀ q : LiveState M, M.step q.1 b = q'.1 → (cloudKey M C).inWindow q = 0) ∧
        ¬ keyFreshAt M (cloudKey M C) b q' := by
      rw [cloudKey_inWindow_eq_zero_iff]
      constructor
      · intro h0
        refine ⟨fun q hstep ↦ ?_, fun hfr ↦ h0 j ((hmem_off q' j).mpr (Or.inr ⟨rfl, hfr⟩))⟩
        rw [cloudKey_inWindow_eq_zero_iff]
        intro o hmem
        exact h0 o ((hmem_off q' o).mpr (Or.inl ⟨hb q.1 o hmem, q, hstep, hmem⟩))
      · rintro ⟨hall0, hnfresh⟩ o hmem
        rcases (hmem_off q' o).mp hmem with ⟨_, q, hstep, hqmem⟩ | ⟨_, hfr⟩
        · exact (cloudKey_inWindow_eq_zero_iff.mp (hall0 q hstep)) o hqmem
        · exact hnfresh hfr
    have hone : (cloudKey M (cloudStep M C b j)).inWindow q' = 1 ↔
        ((∀ q : LiveState M, M.step q.1 b = q'.1 → (cloudKey M C).inWindow q = 0) ∧
          keyFreshAt M (cloudKey M C) b q') ∨
        ((∃ q : LiveState M, M.step q.1 b = q'.1 ∧ (cloudKey M C).inWindow q = 1 ∧
            ∀ q₂ : LiveState M, M.step q₂.1 b = q'.1 → q₂ ≠ q → (cloudKey M C).inWindow q₂ = 0) ∧
          ¬ keyFreshAt M (cloudKey M C) b q') := by
      rw [cloudKey_inWindow_eq_one_iff]
      constructor
      · rintro ⟨⟨o₀, ho₀⟩, huniq⟩
        by_cases hfr : keyFreshAt M (cloudKey M C) b q'
        · left
          refine ⟨fun q hstep ↦ ?_, hfr⟩
          rw [cloudKey_inWindow_eq_zero_iff]
          intro o hmem
          have hmem' := (hmem_off q' o).mpr (Or.inl ⟨hb q.1 o hmem, q, hstep, hmem⟩)
          have hj' := (hmem_off q' j).mpr (Or.inr ⟨rfl, hfr⟩)
          have heq := huniq o j hmem' hj'
          have := hb q.1 o hmem
          omega
        · right
          refine ⟨?_, hfr⟩
          rcases (hmem_off q' o₀).mp ho₀ with ⟨_, q, hstep, hqmem⟩ | ⟨_, hfr'⟩
          · refine ⟨q, hstep, ?_, ?_⟩
            · rw [cloudKey_inWindow_eq_one_iff]
              refine ⟨⟨o₀, hqmem⟩, fun o₁ o₂ h₁ h₂ ↦ ?_⟩
              exact huniq o₁ o₂
                ((hmem_off q' o₁).mpr (Or.inl ⟨hb q.1 o₁ h₁, q, hstep, h₁⟩))
                ((hmem_off q' o₂).mpr (Or.inl ⟨hb q.1 o₂ h₂, q, hstep, h₂⟩))
            · intro q₂ hstep₂ hne
              rw [cloudKey_inWindow_eq_zero_iff]
              intro o₂ hmem₂
              have h₂' := (hmem_off q' o₂).mpr (Or.inl ⟨hb q₂.1 o₂ hmem₂, q₂, hstep₂, hmem₂⟩)
              have ho₂eq : o₂ = o₀ := huniq o₂ o₀ h₂' ho₀
              subst ho₂eq
              exact hne (Subtype.ext (hso q₂.1 q.1 o₂ hmem₂ hqmem))
          · exact absurd hfr' hfr
      · rintro (⟨hall0, hfr⟩ | ⟨⟨q, hstep, hq1, hqother⟩, hnfresh⟩)
        · refine ⟨⟨j, (hmem_off q' j).mpr (Or.inr ⟨rfl, hfr⟩)⟩, fun o₁ o₂ h₁ h₂ ↦ ?_⟩
          have hmust : ∀ o, (q'.1, Origin.offset o) ∈ cloudStep M C b j → o = j := by
            intro o ho
            rcases (hmem_off q' o).mp ho with ⟨_, q, hst, hqmem⟩ | ⟨rfl, _⟩
            · exact absurd hqmem (cloudKey_inWindow_eq_zero_iff.mp (hall0 q hst) o)
            · rfl
          rw [hmust o₁ h₁, hmust o₂ h₂]
        · obtain ⟨⟨o₀, ho₀⟩, hquniq⟩ := cloudKey_inWindow_eq_one_iff.mp hq1
          refine ⟨⟨o₀, (hmem_off q' o₀).mpr (Or.inl ⟨hb q.1 o₀ ho₀, q, hstep, ho₀⟩)⟩,
            fun o₁ o₂ h₁ h₂ ↦ ?_⟩
          have hmust : ∀ o, (q'.1, Origin.offset o) ∈ cloudStep M C b j →
              (q.1, Origin.offset o) ∈ C := by
            intro o ho
            rcases (hmem_off q' o).mp ho with ⟨_, q₂, hst₂, hmem₂⟩ | ⟨_, hfr⟩
            · by_cases heq : q₂ = q
              · exact heq ▸ hmem₂
              · exact absurd hmem₂ (cloudKey_inWindow_eq_zero_iff.mp (hqother q₂ hst₂ heq) o)
            · exact absurd hfr hnfresh
          exact hquniq o₁ o₂ (hmust o₁ h₁) (hmust o₂ h₂)
    have hval_eq : (cloudKey M (cloudStep M C b j)).inWindow q' =
        (keyStep M (cloudKey M C) b).inWindow q' := by
      simp only [keyStep]
      split_ifs with h0 h1
      · exact hzero.mpr h0
      · exact hone.mpr h1
      · have hne0 : (cloudKey M (cloudStep M C b j)).inWindow q' ≠ 0 := mt hzero.mp h0
        have hne1 : (cloudKey M (cloudStep M C b j)).inWindow q' ≠ 1 := mt hone.mp h1
        have hlt := ((cloudKey M (cloudStep M C b j)).inWindow q').isLt
        ext
        change ((cloudKey M (cloudStep M C b j)).inWindow q').val = 2
        have hv0 : ((cloudKey M (cloudStep M C b j)).inWindow q').val ≠ 0 :=
          fun h ↦ hne0 (Fin.ext h)
        have hv1 : ((cloudKey M (cloudStep M C b j)).inWindow q').val ≠ 1 :=
          fun h ↦ hne1 (Fin.ext h)
        omega
    exact congrArg Fin.val hval_eq

/-- Iterated key commutation: `cloudKey M (runCloud M (u ++ w)) = runKey M (cloudKey M (runCloud M
u)) w`. -/
theorem cloudKey_runCloud_append (M : DFA α σ) (u w : List α) :
    cloudKey M (runCloud M (u ++ w)) = runKey M (cloudKey M (runCloud M u)) w := by
  induction w generalizing u with
  | nil => simp [runKey]
  | cons b w ih =>
    have hassoc : u ++ b :: w = (u ++ [b]) ++ w := by simp
    rw [hassoc, ih (u ++ [b]), runCloud_append_singleton,
      cloudKey_cloudStep (singleOccupancy_runCloud M u)
        (noInWindowAtStart_runCloud M u) (boundedOrigins_runCloud M u)]
    rfl

/-- Fresh-offset congruence part of Lemma 2: equal keys under fresh offsets yield equal successor
keys and matching emptiness. -/
theorem congruence_of_fresh {M : DFA α σ} {C₁ C₂ : Cloud σ} {j₁ j₂ : ℕ}
    (hso₁ : SingleOccupancy C₁) (hns₁ : NoInWindowAtStart M C₁) (hb₁ : BoundedOrigins C₁ j₁)
    (hso₂ : SingleOccupancy C₂) (hns₂ : NoInWindowAtStart M C₂) (hb₂ : BoundedOrigins C₂ j₂)
    (hkey : cloudKey M C₁ = cloudKey M C₂) (b : α) :
    ((cloudStep M C₁ b j₁).Nonempty ↔ (cloudStep M C₂ b j₂).Nonempty) ∧
    cloudKey M (cloudStep M C₁ b j₁) = cloudKey M (cloudStep M C₂ b j₂) := by
  have hk' : cloudKey M (cloudStep M C₁ b j₁) = cloudKey M (cloudStep M C₂ b j₂) := by
    rw [cloudKey_cloudStep hso₁ hns₁ hb₁, cloudKey_cloudStep hso₂ hns₂ hb₂, hkey]
  refine ⟨?_, hk'⟩
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not,
    ← keyIsEmpty_cloudKey_iff (allLive_cloudStep M C₁ b j₁),
    ← keyIsEmpty_cloudKey_iff (allLive_cloudStep M C₂ b j₂), hk']

/-- **Lemma 2 (`lem:congruence`, Congruence, depth-aligned)**: if clouds `C_u = runCloud M u` and
`C_v = runCloud M v` have equal keys $\kappa(C_u) = \kappa(C_v)$, then for every byte `b` the
depth-aligned successors `cloudStep M C_u b u.length` and `cloudStep M C_v b v.length` agree on
emptiness, have equal keys, and agree on the certification verdict. -/
theorem congruence_depth_aligned {M : DFA α σ} {u v : List α}
    (hkey : cloudKey M (runCloud M u) = cloudKey M (runCloud M v)) (b : α) :
    ((cloudStep M (runCloud M u) b u.length).Nonempty ↔
      (cloudStep M (runCloud M v) b v.length).Nonempty) ∧
    cloudKey M (cloudStep M (runCloud M u) b u.length) =
      cloudKey M (cloudStep M (runCloud M v) b v.length) ∧
    ((∃ o : ℕ, ModelCertifies M (u ++ [b]) o) ↔
      (∃ o : ℕ, ModelCertifies M (v ++ [b]) o)) := by
  have hfresh := congruence_of_fresh
    (singleOccupancy_runCloud M u) (noInWindowAtStart_runCloud M u) (boundedOrigins_runCloud M u)
    (singleOccupancy_runCloud M v) (noInWindowAtStart_runCloud M v) (boundedOrigins_runCloud M v)
    hkey b
  refine ⟨hfresh.1, hfresh.2, ?_⟩
  rw [← keyIsCertified_runCloud_iff, ← keyIsCertified_runCloud_iff,
    runCloud_append_singleton, runCloud_append_singleton, hfresh.2]

/-- Suffix-level corollary of Lemma 2: equal keys after `u` and `v` agree on certification after
every common suffix `w`. -/
theorem congruence_suffix {M : DFA α σ} {u v : List α}
    (hkey : cloudKey M (runCloud M u) = cloudKey M (runCloud M v)) (w : List α) :
    (∃ o : ℕ, ModelCertifies M (u ++ w) o) ↔ (∃ o : ℕ, ModelCertifies M (v ++ w) o) := by
  rw [← keyIsCertified_runCloud_iff, ← keyIsCertified_runCloud_iff,
    cloudKey_runCloud_append, cloudKey_runCloud_append, hkey]

end QuotientKey

end Papers.arxiv_2608_09761

end
