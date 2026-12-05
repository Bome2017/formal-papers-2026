module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Deterministic Stack Execution, Abelian Least-Action Principle, and Lyapunov Potential

Pathwise toppling dynamics on a fixed instruction stack `ω : (IntervalSite a b × ℕ) → TopplingDir`,
boundary exit counters, mass conservation, the Diaconis–Fulton Abelian Least-Action and
order-independence theorems, and the `ℕ`-valued Lyapunov potential for deterministic stabilization.

## Main declarations

* `StackSpace`, `toppleOne`, `runFrom`, `IsLegalFrom`, `IsStabilizingFrom`, `leftExits`,
  `rightExits`: stack-driven toppling execution and boundary exit counters.
* `sum_runFrom_add_exits`, `min_zero_le_runFrom`: global particle-mass balance and lower-bound
  invariants.
* `wordOdom_le_of_isLegalFrom_of_isStabilizingFrom`, `wordOdom_eq_of_isStabilizingFrom`,
  `runFrom_eq_of_isStabilizingFrom`, `exits_eq_of_isStabilizingFrom`: Diaconis–Fulton Abelian
  Least-Action and order-independence theorems for fixed instruction stacks.
* `lyapunovPot`, `lyapunovPot_lt_of_right`, `detStep`, `detRun`: `ℕ`-valued Lyapunov potential
  for rightward topplings and deterministic smallest-unstable-vertex stabilization.

## Source correspondence

* `paper.tex`:
  * Section 2 ("Abelian Property of Topplings"): pathwise commutation and order-independence
    `wordOdom_eq_of_isStabilizingFrom`, `runFrom_eq_of_isStabilizingFrom`.
  * Section 3.1: cumulative boundary exit counters `leftExits`,
    `rightExits`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2603_16304

/-! ### 1. Deterministic Stack Execution and Abelian Least-Action Principle -/

section StackExecution

/-- Instruction stack space `(IntervalSite a b × ℕ) → TopplingDir`. -/
abbrev StackSpace (a b : ℤ) : Type := (IntervalSite a b × ℕ) → TopplingDir

/-- Execute one toppling at site `v` from state `(η, u)` using stack `ω`. -/
def toppleOne (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) : Config a b × Odom a b :=
  (st.1 + (ω (v, st.2 v)).vec a b v, st.2 + Pi.single v 1)

theorem toppleOne_def (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) :
    toppleOne a b ω st v = (st.1 + (ω (v, st.2 v)).vec a b v, st.2 + Pi.single v 1) := rfl

@[simp] theorem toppleOne_fst (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) :
    (toppleOne a b ω st v).1 = st.1 + (ω (v, st.2 v)).vec a b v := rfl

@[simp] theorem toppleOne_snd (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) :
    (toppleOne a b ω st v).2 = st.2 + Pi.single v 1 := rfl

/-- Execute a finite word `α : List (IntervalSite a b)` of topplings from state `st`. -/
def runFrom (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (α : List (IntervalSite a b)) : Config a b × Odom a b :=
  α.foldl (toppleOne a b ω) st

@[simp] theorem runFrom_nil (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b) :
    runFrom a b ω st [] = st := rfl

@[simp] theorem runFrom_cons (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) (α : List (IntervalSite a b)) :
    runFrom a b ω st (v :: α) = runFrom a b ω (toppleOne a b ω st v) α := rfl

theorem runFrom_append (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (α β : List (IntervalSite a b)) :
    runFrom a b ω st (α ++ β) = runFrom a b ω (runFrom a b ω st α) β :=
  List.foldl_append

/-- The odometer after running `α` from `(η, u)` is `u + wordOdom α`. -/
theorem runFrom_snd (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (α : List (IntervalSite a b)) (x : IntervalSite a b) :
    (runFrom a b ω st α).2 x = st.2 x + α.count x := by
  induction α generalizing st with
  | nil => simp
  | cons v α ih =>
    rw [runFrom_cons, ih, toppleOne_snd, Pi.add_apply, List.count_cons]
    by_cases hxv : x = v
    · subst hxv; simp [Nat.add_assoc, Nat.add_comm]
    · simp [Ne.symm hxv]

/-- A word `α` is legal from `(η, u)` on stack `ω` if every toppled vertex is unstable at the
moment it is toppled. -/
def IsLegalFrom (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b) :
    List (IntervalSite a b) → Prop
  | [] => True
  | v :: α => IsUnstableAt st.1 v ∧ IsLegalFrom a b ω (toppleOne a b ω st v) α

@[simp] theorem isLegalFrom_nil (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b) :
    IsLegalFrom a b ω st [] ↔ True := Iff.rfl

@[simp] theorem isLegalFrom_cons (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (v : IntervalSite a b) (α : List (IntervalSite a b)) :
    IsLegalFrom a b ω st (v :: α) ↔
      IsUnstableAt st.1 v ∧ IsLegalFrom a b ω (toppleOne a b ω st v) α := Iff.rfl

theorem isLegalFrom_append (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (α β : List (IntervalSite a b)) :
    IsLegalFrom a b ω st (α ++ β) ↔
      IsLegalFrom a b ω st α ∧ IsLegalFrom a b ω (runFrom a b ω st α) β := by
  induction α generalizing st with
  | nil => simp
  | cons v α ih => simp [ih, and_assoc]

/-- A word `α` is stabilizing from `st` on stack `ω` if it is legal and ends in a stable state. -/
def IsStabilizingFrom (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b)
    (α : List (IntervalSite a b)) : Prop :=
  IsLegalFrom a b ω st α ∧ IsStable (runFrom a b ω st α).1

/-- Total number of particles exiting through the left boundary `a` under odometer `u`. -/
def leftExits {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b) : ℕ :=
  ∑ i ∈ Finset.range (u (leftSite hab)), (ω (leftSite hab, i)).deltaL

theorem leftExits_def {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b) :
    leftExits hab ω u = ∑ i ∈ Finset.range (u (leftSite hab)), (ω (leftSite hab, i)).deltaL := rfl

/-- Total number of particles exiting through the right boundary `b` under odometer `u`. -/
def rightExits {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b) : ℕ :=
  ∑ i ∈ Finset.range (u (rightSite hab)), (ω (rightSite hab, i)).deltaR

theorem rightExits_def {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b) :
    rightExits hab ω u =
      ∑ i ∈ Finset.range (u (rightSite hab)), (ω (rightSite hab, i)).deltaR := rfl

@[simp] theorem leftExits_zero {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) :
    leftExits hab ω 0 = 0 := by
  simp [leftExits]

@[simp] theorem rightExits_zero {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) :
    rightExits hab ω 0 = 0 := by
  simp [rightExits]

theorem leftExits_add_single {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b)
    (v : IntervalSite a b) :
    leftExits hab ω (u + Pi.single v 1) =
      leftExits hab ω u + if v.1 = a then (ω (v, u v)).deltaL else 0 := by
  simp only [leftExits, Pi.add_apply]
  by_cases hv : v = leftSite hab
  · subst hv
    simp [Finset.sum_range_succ]
  · have hne : v.1 ≠ a := fun h ↦ hv (Subtype.ext h)
    have hsing : (Pi.single (M := fun _ ↦ ℕ) v 1) (leftSite hab) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hv) 1
    simp [hsing, hne]

theorem rightExits_add_single {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (u : Odom a b)
    (v : IntervalSite a b) :
    rightExits hab ω (u + Pi.single v 1) =
      rightExits hab ω u + if v.1 = b then (ω (v, u v)).deltaR else 0 := by
  simp only [rightExits, Pi.add_apply]
  by_cases hv : v = rightSite hab
  · subst hv
    simp [Finset.sum_range_succ]
  · have hne : v.1 ≠ b := fun h ↦ hv (Subtype.ext h)
    have hsing : (Pi.single (M := fun _ ↦ ℕ) v 1) (rightSite hab) = 0 :=
      Pi.single_eq_of_ne (Ne.symm hv) 1
    simp [hsing, hne]

/-- Global particle conservation along any toppling word `α`. -/
theorem sum_runFrom_add_exits {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b) (η₀ : Config a b)
    (α : List (IntervalSite a b)) :
    ∑ w : IntervalSite a b, (runFrom a b ω (η₀, 0) α).1 w +
      (leftExits hab ω (runFrom a b ω (η₀, 0) α).2 : ℤ) +
      (rightExits hab ω (runFrom a b ω (η₀, 0) α).2 : ℤ) =
      ∑ w : IntervalSite a b, η₀ w := by
  suffices h : ∀ (st : Config a b × Odom a b) (β : List (IntervalSite a b)),
      ∑ w : IntervalSite a b, (runFrom a b ω st β).1 w +
        (leftExits hab ω (runFrom a b ω st β).2 : ℤ) +
        (rightExits hab ω (runFrom a b ω st β).2 : ℤ) =
        ∑ w : IntervalSite a b, st.1 w +
          (leftExits hab ω st.2 : ℤ) + (rightExits hab ω st.2 : ℤ) by
    simpa using h (η₀, 0) α
  intro st β
  induction β generalizing st with
  | nil => simp
  | cons v β ih =>
    rw [runFrom_cons, ih]
    simp only [toppleOne_fst, toppleOne_snd, Pi.add_apply, Finset.sum_add_distrib,
      TopplingDir.sum_vec hab v, leftExits_add_single hab, rightExits_add_single hab,
      Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    ring

/-- Every site `w` stays bounded below by `min (η₀ w) 0` along any legal word `α`. -/
theorem min_zero_le_runFrom {a b : ℤ} (ω : StackSpace a b) (η₀ : Config a b)
    {α : List (IntervalSite a b)} (hα : IsLegalFrom a b ω (η₀, 0) α) (w : IntervalSite a b) :
    min (η₀ w) 0 ≤ (runFrom a b ω (η₀, 0) α).1 w := by
  suffices h : ∀ (st : Config a b × Odom a b) (β : List (IntervalSite a b)),
      IsLegalFrom a b ω st β → (∀ x, min (η₀ x) 0 ≤ st.1 x) →
        min (η₀ w) 0 ≤ (runFrom a b ω st β).1 w by
    exact h (η₀, 0) α hα (fun x ↦ min_le_left _ _)
  intro st β
  induction β generalizing st with
  | nil => intro _ hst; exact hst w
  | cons v β ih =>
    rintro ⟨hv, hβ⟩ hst
    rw [runFrom_cons]
    refine ih _ hβ fun x ↦ ?_
    simp only [toppleOne_fst, Pi.add_apply]
    by_cases hxv : x = v
    · subst hxv
      have h1 : 2 ≤ st.1 x := hv
      have h2 := TopplingDir.neg_two_le_vec_self x (ω (x, st.2 x))
      exact (min_le_right _ _).trans (by omega)
    · have h1 := hst x
      have h2 := TopplingDir.vec_nonneg_of_ne hxv (ω (v, st.2 v))
      omega

/-- If `v ∉ α`, then `runFrom` only increases particle count at `v` and leaves odometer at `v`
unchanged. -/
private theorem runFrom_not_mem {a b : ℤ} (ω : StackSpace a b) (st : Config a b × Odom a b)
    {v : IntervalSite a b} {α : List (IntervalSite a b)} (hv : v ∉ α) :
    st.1 v ≤ (runFrom a b ω st α).1 v ∧ (runFrom a b ω st α).2 v = st.2 v := by
  induction α generalizing st with
  | nil => simp
  | cons w α ih =>
    rw [List.mem_cons, not_or] at hv
    obtain ⟨hvw, hvα⟩ := hv
    obtain ⟨h1, h2⟩ := ih (toppleOne a b ω st w) hvα
    refine ⟨?_, ?_⟩
    · simp only [runFrom_cons]
      have hstep : st.1 v ≤ (toppleOne a b ω st w).1 v := by
        simp only [toppleOne_fst, Pi.add_apply]
        linarith [TopplingDir.vec_nonneg_of_ne hvw (ω (w, st.2 w))]
      exact hstep.trans h1
    · simp only [runFrom_cons, h2, toppleOne_snd, Pi.add_apply,
        Pi.single_eq_of_ne hvw, add_zero]

/-- Commuting an unstable vertex `v` to the front of a legal prefix `α` not containing `v`
preserves legality, final state, and letter counts. -/
private theorem commute_front_of_not_mem {a b : ℤ} (ω : StackSpace a b)
    (st : Config a b × Odom a b) {v : IntervalSite a b} (hv_unst : IsUnstableAt st.1 v)
    {α : List (IntervalSite a b)} (hv : v ∉ α) (hα : IsLegalFrom a b ω st α) :
    IsLegalFrom a b ω (toppleOne a b ω st v) α ∧
      runFrom a b ω (toppleOne a b ω st v) α = toppleOne a b ω (runFrom a b ω st α) v := by
  induction α generalizing st with
  | nil => simp
  | cons w α ih =>
    rw [List.mem_cons, not_or] at hv
    obtain ⟨hvw, hvα⟩ := hv
    obtain ⟨hw_unst, hα'⟩ := hα
    have hcomm : toppleOne a b ω (toppleOne a b ω st v) w =
        toppleOne a b ω (toppleOne a b ω st w) v := by
      ext x
      · simp only [toppleOne_fst, toppleOne_snd, Pi.add_apply,
          Pi.single_eq_of_ne (Ne.symm hvw), Pi.single_eq_of_ne hvw, add_zero]
        abel
      · simp only [toppleOne_snd, Pi.add_apply]
        abel
    have hv_unst' : IsUnstableAt (toppleOne a b ω st w).1 v := by
      simp only [isUnstableAt_def, toppleOne_fst, Pi.add_apply] at hv_unst ⊢
      linarith [TopplingDir.vec_nonneg_of_ne hvw (ω (w, st.2 w))]
    have hw_unst' : IsUnstableAt (toppleOne a b ω st v).1 w := by
      simp only [isUnstableAt_def, toppleOne_fst, Pi.add_apply] at hw_unst ⊢
      linarith [TopplingDir.vec_nonneg_of_ne (Ne.symm hvw) (ω (v, st.2 v))]
    obtain ⟨hleg, hrun⟩ := ih (toppleOne a b ω st w) hv_unst' hvα hα'
    refine ⟨⟨hw_unst', ?_⟩, ?_⟩
    · rwa [hcomm]
    · simp only [runFrom_cons, hcomm, hrun]

private theorem split_leftmost_mem {α : Type*} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++ x :: l₂ ∧ x ∉ l₁
  | [], hx => nomatch hx
  | y :: l, hx => by
    classical
    by_cases hyx : x = y
    · subst hyx; exact ⟨[], l, rfl, by simp⟩
    · have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left hyx
      obtain ⟨l₁, l₂, rfl, hnot⟩ := split_leftmost_mem hxl
      exact ⟨y :: l₁, l₂, rfl, by simp [hyx, hnot]⟩

/-- **Diaconis–Fulton Abelian Least-Action Principle**: any legal toppling word `α` from `(η, u)`
performs at most as many topplings at each site as any stabilizing word `β` from `(η, u)`. -/
theorem wordOdom_le_of_isLegalFrom_of_isStabilizingFrom {a b : ℤ} (ω : StackSpace a b)
    (st : Config a b × Odom a b) {α β : List (IntervalSite a b)}
    (hα : IsLegalFrom a b ω st α) (hβ : IsStabilizingFrom a b ω st β)
    (x : IntervalSite a b) :
    α.count x ≤ β.count x := by
  induction α generalizing st β with
  | nil => simp
  | cons v α ih =>
    obtain ⟨hv_unst, hα'⟩ := hα
    have hv_mem : v ∈ β := by
      by_contra hnot
      have hge := (runFrom_not_mem ω st hnot).1
      have hst := hβ.2 v
      have : 2 ≤ st.1 v := hv_unst
      omega
    obtain ⟨β₁, β₂, rfl, hv_not_β₁⟩ := split_leftmost_mem hv_mem
    obtain ⟨hβ₁_leg, hβ₂_cons⟩ := (isLegalFrom_append a b ω st β₁ (v :: β₂)).mp hβ.1
    obtain ⟨_, hβ₂_leg⟩ := hβ₂_cons
    obtain ⟨hβ₁_comm, hrun_comm⟩ := commute_front_of_not_mem ω st hv_unst hv_not_β₁ hβ₁_leg
    have hβ'_stab : IsStabilizingFrom a b ω (toppleOne a b ω st v) (β₁ ++ β₂) := by
      refine ⟨(isLegalFrom_append a b ω (toppleOne a b ω st v) β₁ β₂).mpr ⟨hβ₁_comm, ?_⟩, ?_⟩
      · rwa [hrun_comm]
      · have hrun_eq : runFrom a b ω (toppleOne a b ω st v) (β₁ ++ β₂) =
            runFrom a b ω st (β₁ ++ v :: β₂) := by
          rw [runFrom_append, hrun_comm, runFrom_append, runFrom_cons]
        rw [hrun_eq]
        exact hβ.2
    have hle := ih (toppleOne a b ω st v) hα' hβ'_stab
    simp only [List.count_cons, List.count_append] at hle ⊢
    omega

/-- Any two stabilizing words from the same initial state on stack `ω` have identical site-wise
toppling counts. -/
theorem wordOdom_eq_of_isStabilizingFrom {a b : ℤ} (ω : StackSpace a b)
    (st : Config a b × Odom a b) {α β : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω st α) (hβ : IsStabilizingFrom a b ω st β)
    (x : IntervalSite a b) :
    α.count x = β.count x :=
  le_antisymm
    (wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω st hα.1 hβ x)
    (wordOdom_le_of_isLegalFrom_of_isStabilizingFrom ω st hβ.1 hα x)

/-- Any two words with identical site-wise toppling counts yield the exact same final
configuration and odometer on stack `ω`. -/
theorem runFrom_eq_of_count_eq {a b : ℤ} (ω : StackSpace a b)
    (st : Config a b × Odom a b) {α β : List (IntervalSite a b)}
    (hcount : ∀ x, α.count x = β.count x) :
    runFrom a b ω st α = runFrom a b ω st β := by
  have hsnd : (runFrom a b ω st α).2 = (runFrom a b ω st β).2 := by
    funext x
    rw [runFrom_snd, runFrom_snd, hcount x]
  suffices hsum : ∀ (st₀ : Config a b × Odom a b) (γ : List (IntervalSite a b)),
      (runFrom a b ω st₀ γ).1 =
        st₀.1 + ∑ v : IntervalSite a b,
          ∑ i ∈ Finset.range (γ.count v), (ω (v, st₀.2 v + i)).vec a b v by
    ext x
    · rw [hsum, hsum]
      simp only [hcount]
    · exact congrFun hsnd x
  intro st₀ γ
  induction γ generalizing st₀ with
  | nil => simp
  | cons v γ ih =>
    rw [runFrom_cons, ih]
    funext x
    simp only [toppleOne_fst, toppleOne_snd, Pi.add_apply, Finset.sum_apply, List.count_cons,
      beq_iff_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    have hother : ∑ w ∈ Finset.univ.erase v,
        ∑ i ∈ Finset.range (γ.count w),
          (ω (w, st₀.2 w + Pi.single (M := fun _ ↦ ℕ) v 1 w + i)).vec a b w x =
        ∑ w ∈ Finset.univ.erase v,
          ∑ i ∈ Finset.range (γ.count w + if v = w then 1 else 0),
            (ω (w, st₀.2 w + i)).vec a b w x := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      simp [hwv, Ne.symm hwv]
    rw [hother]
    simp only [↓reduceIte, Pi.single_eq_same, Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range (γ.count v), (ω (v, st₀.2 v + 1 + i)).vec a b v x =
        ∑ i ∈ Finset.range (γ.count v), (ω (v, st₀.2 v + (1 + i))).vec a b v x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_assoc]
    rw [hshift]
    abel_nf

/-- Any two stabilizing words from the same initial state on stack `ω` yield the exact same
final configuration and final odometer. -/
theorem runFrom_eq_of_isStabilizingFrom {a b : ℤ} (ω : StackSpace a b)
    (st : Config a b × Odom a b) {α β : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω st α) (hβ : IsStabilizingFrom a b ω st β) :
    runFrom a b ω st α = runFrom a b ω st β :=
  runFrom_eq_of_count_eq ω st (wordOdom_eq_of_isStabilizingFrom ω st hα hβ)

/-- Any two stabilizing words from `(η₀, 0)` on stack `ω` yield the exact same left and right
boundary exit counts. -/
theorem exits_eq_of_isStabilizingFrom {a b : ℤ} (hab : a ≤ b) (ω : StackSpace a b)
    (η₀ : Config a b) {α β : List (IntervalSite a b)}
    (hα : IsStabilizingFrom a b ω (η₀, 0) α) (hβ : IsStabilizingFrom a b ω (η₀, 0) β) :
    leftExits hab ω (runFrom a b ω (η₀, 0) α).2 =
        leftExits hab ω (runFrom a b ω (η₀, 0) β).2 ∧
      rightExits hab ω (runFrom a b ω (η₀, 0) α).2 =
        rightExits hab ω (runFrom a b ω (η₀, 0) β).2 := by
  have heq := congrArg Prod.snd (runFrom_eq_of_isStabilizingFrom ω (η₀, 0) hα hβ)
  exact ⟨by rw [heq], by rw [heq]⟩

end StackExecution

/-! ### 2. Lyapunov Potential and Deterministic Stabilization -/

section LyapunovAndDet

/-- `ℕ`-valued Lyapunov potential `Φ_{η₀}(η)` for rightward topplings on `[[a, b]]`. -/
def lyapunovPot (a b : ℤ) (η₀ η : Config a b) : ℕ :=
  ∑ w : IntervalSite a b,
    (b - a + 1 + (b - w.1)).toNat * (η w - min (η₀ w) 0).toNat

theorem lyapunovPot_def (a b : ℤ) (η₀ η : Config a b) :
    lyapunovPot a b η₀ η =
      ∑ w : IntervalSite a b,
        (b - a + 1 + (b - w.1)).toNat * (η w - min (η₀ w) 0).toNat := rfl

/-- Weight `b - a + 1 + (b - w.1)` is strictly positive for every `w ∈ [[a, b]]`. -/
private theorem weight_pos {a b : ℤ} (w : IntervalSite a b) :
    0 < b - a + 1 + (b - w.1) := by
  have hw := Finset.mem_Icc.mp w.2
  omega

/-- Strict decrease of `lyapunovPot` when toppling an unstable vertex `v` in direction `.right`. -/
theorem lyapunovPot_lt_of_right {a b : ℤ} (hab : a ≤ b) (η₀ η : Config a b)
    (hlow : ∀ w, min (η₀ w) 0 ≤ η w) {v : IntervalSite a b} (hv : IsUnstableAt η v) :
    lyapunovPot a b η₀ (η + TopplingDir.right.vec a b v) < lyapunovPot a b η₀ η := by
  have hv_mem := Finset.mem_Icc.mp v.2
  have hv2 : 2 ≤ η v := hv
  have hlow_v : min (η₀ v) 0 ≤ 0 := min_le_right _ _
  have hwt (w : IntervalSite a b) :
      ((b - a + 1 + (b - w.1)).toNat : ℤ) = b - a + 1 + (b - w.1) :=
    Int.toNat_of_nonneg (le_of_lt (weight_pos w))
  have hterm (w : IntervalSite a b) :
      (((b - a + 1 + (b - w.1)).toNat * (η w - min (η₀ w) 0).toNat : ℕ) : ℤ) =
        (b - a + 1 + (b - w.1)) * (η w - min (η₀ w) 0) := by
    rw [Nat.cast_mul, hwt w, Int.toNat_of_nonneg (sub_nonneg.mpr (hlow w))]
  have hlow' (w : IntervalSite a b) : min (η₀ w) 0 ≤ (η + TopplingDir.right.vec a b v) w := by
    simp only [Pi.add_apply]
    by_cases hwv : w = v
    · subst hwv
      have := TopplingDir.neg_two_le_vec_self w .right
      omega
    · have := TopplingDir.vec_nonneg_of_ne hwv .right
      linarith [hlow w]
  have hterm' (w : IntervalSite a b) :
      (((b - a + 1 + (b - w.1)).toNat *
        ((η + TopplingDir.right.vec a b v) w - min (η₀ w) 0).toNat : ℕ) : ℤ) =
        (b - a + 1 + (b - w.1)) * ((η + TopplingDir.right.vec a b v) w - min (η₀ w) 0) := by
    rw [Nat.cast_mul, hwt w, Int.toNat_of_nonneg (sub_nonneg.mpr (hlow' w))]
  suffices hcast :
      (lyapunovPot a b η₀ (η + TopplingDir.right.vec a b v) : ℤ) < (lyapunovPot a b η₀ η : ℤ) by
    exact Nat.cast_lt.mp hcast
  simp only [lyapunovPot, Nat.cast_sum, hterm, hterm']
  have hdiff : ∑ w : IntervalSite a b,
      (b - a + 1 + (b - w.1)) * ((η + TopplingDir.right.vec a b v) w - min (η₀ w) 0) -
      ∑ w : IntervalSite a b, (b - a + 1 + (b - w.1)) * (η w - min (η₀ w) 0) =
      ∑ w : IntervalSite a b, (b - a + 1 + (b - w.1)) * (TopplingDir.right.vec a b v w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  by_cases hvb : v.1 = b
  · have hsum_v : ∑ w : IntervalSite a b,
        (b - a + 1 + (b - w.1)) * (TopplingDir.right.vec a b v w) = -(b - a + 1) := by
      rw [Finset.sum_eq_single v]
      · simp [hvb]
      · intro w _ hwv
        have hne : w.1 ≠ v.1 := fun h ↦ hwv (Subtype.ext h)
        have hne' : w.1 ≠ v.1 + 1 := by have := (Finset.mem_Icc.mp w.2).2; omega
        simp [hne, hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    linarith [hdiff, hsum_v]
  · have hv1_mem : v.1 + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let v' : IntervalSite a b := ⟨v.1 + 1, hv1_mem⟩
    have hvv' : v' ≠ v := fun h ↦ by have := congrArg Subtype.val h; dsimp [v'] at this; omega
    have hsum_v : ∑ w : IntervalSite a b,
        (b - a + 1 + (b - w.1)) * (TopplingDir.right.vec a b v w) = -1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvv', Finset.mem_univ v'⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase v).erase v',
          (b - a + 1 + (b - w.1)) * (TopplingDir.right.vec a b v w) = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw1 : w.1 ≠ v.1 + 1 := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        have hw2 : w.1 ≠ v.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          (Subtype.ext h)
        simp [hw1, hw2]
      rw [hrest, add_zero]
      have h1 : TopplingDir.right.vec a b v v = -1 := by simp
      have h2 : TopplingDir.right.vec a b v v' = 1 := by
        simp only [v', TopplingDir.vec_right, Pi.sub_apply, deltaConfig_apply, ↓reduceIte]
        have : v.1 + 1 ≠ v.1 := by omega
        simp [this]
      rw [h1, h2]
      dsimp [v']
      ring
    linarith [hdiff, hsum_v]

/-- Deterministic single step: topple the smallest unstable vertex, or stay fixed if stable. -/
def detStep (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b) :
    Config a b × Odom a b :=
  if hU : (unstableSites st.1).Nonempty then
    toppleOne a b ω st ((unstableSites st.1).min' hU)
  else
    st

theorem detStep_def (a b : ℤ) (ω : StackSpace a b) (st : Config a b × Odom a b) :
    detStep a b ω st =
      if hU : (unstableSites st.1).Nonempty then
        toppleOne a b ω st ((unstableSites st.1).min' hU)
      else
        st := rfl

/-- `n` steps of deterministic smallest-unstable-vertex stabilization from `(η₀, 0)`. -/
def detRun (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b) (n : ℕ) :
    Config a b × Odom a b :=
  (detStep a b ω)^[n] (η₀, 0)

theorem detRun_def (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b) (n : ℕ) :
    detRun a b ω η₀ n = (detStep a b ω)^[n] (η₀, 0) := rfl

@[simp] theorem detRun_zero (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b) :
    detRun a b ω η₀ 0 = (η₀, 0) := rfl

theorem detRun_succ (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b) (n : ℕ) :
    detRun a b ω η₀ (n + 1) = detStep a b ω (detRun a b ω η₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- Every deterministic run corresponds to a legal word from `(η₀, 0)`. -/
theorem exists_isLegalFrom_detRun (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b) (n : ℕ) :
    ∃ α : List (IntervalSite a b),
      IsLegalFrom a b ω (η₀, 0) α ∧ detRun a b ω η₀ n = runFrom a b ω (η₀, 0) α := by
  induction n with
  | zero => exact ⟨[], trivial, rfl⟩
  | succ n ih =>
    obtain ⟨α, hα, heq⟩ := ih
    rw [detRun_succ, heq, detStep]
    split_ifs with hU
    · set v := (unstableSites (runFrom a b ω (η₀, 0) α).1).min' hU
      have hv : IsUnstableAt (runFrom a b ω (η₀, 0) α).1 v :=
        mem_unstableSites_iff.mp (Finset.min'_mem _ hU)
      refine ⟨α ++ [v], (isLegalFrom_append a b ω (η₀, 0) α [v]).mpr ⟨hα, ⟨hv, trivial⟩⟩, ?_⟩
      rw [runFrom_append]
      rfl
    · exact ⟨α, hα, rfl⟩

/-- Once `detRun` reaches a stable state, it remains constant thereafter. -/
theorem detRun_eq_of_isStable_of_le (a b : ℤ) (ω : StackSpace a b) (η₀ : Config a b)
    {m n : ℕ} (hm : IsStable (detRun a b ω η₀ m).1) (hmn : m ≤ n) :
    detRun a b ω η₀ n = detRun a b ω η₀ m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [detRun_succ, ih, detStep]
    have hnot : ¬ (unstableSites (detRun a b ω η₀ m).1).Nonempty := by
      rw [← not_isStable_iff_unstableSites_nonempty, not_not]
      exact hm
    simp [hnot]

end LyapunovAndDet

end Papers.arxiv_2603_16304
