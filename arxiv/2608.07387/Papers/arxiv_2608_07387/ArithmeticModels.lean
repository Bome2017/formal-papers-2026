module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.ArithmeticEncoding
public import Mathlib.Data.Nat.Find

/-!
# Concrete Arithmetic Selection Models

This module formalizes the concrete arithmetic selection frames and models in Section 3
(`\label{sec:proof}`, lines 804–830) of Kocurek, Walsh, and Weiss, *Stalnaker's logical problem
of conditionals is unsolvable* (`arXiv:2608.07387v1`), under standard Lean axioms:

- **Standard Weakly Stalnakerian Arithmetic Model (`stdArithFrame` / `stdArithModel`)**:
  $W = D = \omega$, universal accessibility, constant domain, truncated-minimum selection
  `stdArithSel`, and standard interpretations of $F, A, M$, together with `axConj` satisfaction at
  world `0` and explicit canonical quotient isomorphism `stdNwQuotOrderIso` and section
  `stdNwSection`.
- **Stalnakerian Counter-Models (`geqAccArithModel` and `wrapAroundArithModel`)**:
  refutation of `IsStalnakerian` for `stdArithFrame`, the restricted-accessibility Stalnakerian
  model ($R(n) = \{k \mid k \ge n\}$), and the universal-accessibility Stalnakerian wrap-around
  model (`wrapAroundSel`).
- **Extended-Domain Stalnakerian Model (`extWrapAroundArithModel`)**:
  constant-domain, universal-accessibility Stalnakerian model on `Domain = Option ℕ` satisfying
  `axConj` at world `0` while `none ∉ NwSet extWrapAroundArithModel 0`.
-/

public section

namespace Papers.arxiv_2608_07387

open ConditionalLogic

/-! ### 1. Truncated-Minimum and Wrap-Around Selection Functions on `ℕ` -/

/-- Truncated-minimum selection function on `ℕ`: selects
`{\min_<(X \cap \{m \mid n \le m\})}` when `X` contains an element `≥ n`, and `∅` otherwise. -/
noncomputable def stdArithSel (X : Set ℕ) (n : ℕ) : Set ℕ := by
  classical exact if h : ∃ m, m ∈ X ∧ n ≤ m then {Nat.find h} else ∅
/-- Membership characterization of `stdArithSel`: `k ∈ stdArithSel X n` iff `k` is the least
element of `X` satisfying `n ≤ k`. -/
@[simp] theorem mem_stdArithSel_iff {X : Set ℕ} {n k : ℕ} :
    k ∈ stdArithSel X n ↔ k ∈ X ∧ n ≤ k ∧ ∀ m ∈ X, n ≤ m → k ≤ m := by
  classical
  unfold stdArithSel; split_ifs with h
  · rw [Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun ⟨hkX, hnk, hmin⟩ ↦ le_antisymm
      (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2) (Nat.find_min' h ⟨hkX, hnk⟩)⟩
    subst hk
    exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun m hmX hnm ↦ Nat.find_min' h ⟨hmX, hnm⟩⟩
  · simp only [Set.mem_empty_iff_false, false_iff]
    exact fun ⟨hkX, hnk, _⟩ ↦ h ⟨k, hkX, hnk⟩
theorem exists_mem_stdArithSel_of_exists {X : Set ℕ} {n : ℕ} (h : ∃ m, m ∈ X ∧ n ≤ m) :
    ∃ k, k ∈ stdArithSel X n := by
  classical exact ⟨Nat.find h, mem_stdArithSel_iff.mpr
    ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun _ hmX hnm ↦ Nat.find_min' h ⟨hmX, hnm⟩⟩⟩
theorem stdArithSel_eq_empty_iff {X : Set ℕ} {n : ℕ} :
    stdArithSel X n = ∅ ↔ ∀ m ∈ X, m < n := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hemp m hmX ↦ ?_, fun hlt k hk ↦ ?_⟩
  · by_contra hnotlt
    rcases exists_mem_stdArithSel_of_exists ⟨m, hmX, Nat.le_of_not_lt hnotlt⟩ with ⟨k, hk⟩
    exact hemp k hk
  · rcases mem_stdArithSel_iff.mp hk with ⟨hkX, hnk, _⟩
    exact Nat.not_lt_of_ge hnk (hlt k hkX)

@[simp] theorem stdArithSel_empty (n : ℕ) : stdArithSel ∅ n = ∅ :=
  stdArithSel_eq_empty_iff.mpr fun _ hm ↦ False.elim hm
@[simp] theorem stdArithSel_singleton_of_le {n a : ℕ} (h : n ≤ a) : stdArithSel {a} n = {a} := by
  ext k; simp only [mem_stdArithSel_iff, Set.mem_singleton_iff, forall_eq]; omega
theorem stdArithSel_singleton_zero (a : ℕ) : stdArithSel {a} 0 = {a} :=
  stdArithSel_singleton_of_le (Nat.zero_le a)
theorem stdArithSel_pair_zero (a b : ℕ) : stdArithSel ({a} ∪ {b}) 0 = {min a b} := by
  ext k; rw [mem_stdArithSel_iff, Set.mem_singleton_iff, min_def]
  refine ⟨fun ⟨hk, _, hmin⟩ ↦ ?_, ?_⟩
  · have := hmin a (Or.inl rfl) (Nat.zero_le a); have := hmin b (Or.inr rfl) (Nat.zero_le b)
    rcases hk with rfl | rfl <;> split_ifs <;> omega
  · rintro rfl
    refine ⟨by split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl], Nat.zero_le _, ?_⟩
    rintro m (rfl | rfl) _ <;> split_ifs <;> omega
theorem stdArithSel_le {X : Set ℕ} {n k : ℕ} (hk : k ∈ stdArithSel X n) : n ≤ k :=
  (mem_stdArithSel_iff.mp hk).2.1

private theorem stdArithSel_subset (X : Set ℕ) (n : ℕ) : stdArithSel X n ⊆ X :=
  fun _ hk ↦ (mem_stdArithSel_iff.mp hk).1
private theorem mem_stdArithSel_self {X : Set ℕ} {n : ℕ} (hn : n ∈ X) : n ∈ stdArithSel X n :=
  mem_stdArithSel_iff.mpr ⟨hn, le_rfl, fun _ _ hnm ↦ hnm⟩
private theorem stdArithSel_unique {X : Set ℕ} {n u v : ℕ}
    (hu : u ∈ stdArithSel X n) (hv : v ∈ stdArithSel X n) : u = v := by
  rcases mem_stdArithSel_iff.mp hu with ⟨huX, hnu, hminu⟩
  rcases mem_stdArithSel_iff.mp hv with ⟨hvX, hnv, hminv⟩
  exact le_antisymm (hminu v hvX hnv) (hminv u huX hnu)
private theorem stdArithSel_uniform_sub {X Y : Set ℕ} {n : ℕ}
    (hXY : stdArithSel X n ⊆ Y) (hYX : stdArithSel Y n ⊆ X) :
    stdArithSel X n ⊆ stdArithSel Y n := by
  intro k hk; rcases mem_stdArithSel_iff.mp hk with ⟨_, hnk, hminX⟩
  refine mem_stdArithSel_iff.mpr ⟨hXY hk, hnk, fun m hmY hnm ↦ ?_⟩
  rcases exists_mem_stdArithSel_of_exists ⟨m, hmY, hnm⟩ with ⟨r, hr⟩
  rcases mem_stdArithSel_iff.mp hr with ⟨_, hnr, hminY⟩
  exact le_trans (hminX r (hYX hr) hnr) (hminY m hmY hnm)
private theorem stdArithSel_uniform {X Y : Set ℕ} {n : ℕ}
    (hXY : stdArithSel X n ⊆ Y) (hYX : stdArithSel Y n ⊆ X) :
    stdArithSel X n = stdArithSel Y n :=
  Set.Subset.antisymm (stdArithSel_uniform_sub hXY hYX) (stdArithSel_uniform_sub hYX hXY)

/-- Wrap-around selection function on `ℕ`: selects `{\min_<(X \cap \{m \mid n \le m\})}` if `X`
contains an element `≥ n`, else `{\min_<(X)}` if `X` is nonempty, and `∅` otherwise. -/
noncomputable def wrapAroundSel (X : Set ℕ) (n : ℕ) : Set ℕ := by
  classical exact
    if h₁ : ∃ m, m ∈ X ∧ n ≤ m then {Nat.find h₁}
    else if h₂ : ∃ m, m ∈ X then {Nat.find h₂}
    else ∅
theorem wrapAroundSel_eq_stdArithSel_of_exists {X : Set ℕ} {n : ℕ}
    (h₁ : ∃ m, m ∈ X ∧ n ≤ m) : wrapAroundSel X n = stdArithSel X n := by
  classical
  ext k; unfold wrapAroundSel; split_ifs
  rw [Set.mem_singleton_iff, mem_stdArithSel_iff]
  refine ⟨fun hk ↦ ?_, fun ⟨hkX, hnk, hmin⟩ ↦ le_antisymm
    (hmin _ (Nat.find_spec h₁).1 (Nat.find_spec h₁).2) (Nat.find_min' h₁ ⟨hkX, hnk⟩)⟩
  subst hk
  exact ⟨(Nat.find_spec h₁).1, (Nat.find_spec h₁).2, fun _ hmX hnm ↦ Nat.find_min' h₁ ⟨hmX, hnm⟩⟩
theorem wrapAroundSel_eq_stdArithSel_zero_of_not_exists {X : Set ℕ} {n : ℕ}
    (h₁ : ¬ ∃ m, m ∈ X ∧ n ≤ m) : wrapAroundSel X n = stdArithSel X 0 := by
  classical
  ext k; unfold wrapAroundSel; split_ifs with h₂
  · rw [Set.mem_singleton_iff, mem_stdArithSel_iff]
    refine ⟨fun hk ↦ ?_, fun ⟨hkX, _, hmin⟩ ↦ le_antisymm
      (hmin _ (Nat.find_spec h₂) (Nat.zero_le _)) (Nat.find_min' h₂ hkX)⟩
    subst hk; exact ⟨Nat.find_spec h₂, Nat.zero_le _, fun _ hmX _ ↦ Nat.find_min' h₂ hmX⟩
  · rw [stdArithSel_eq_empty_iff.mpr fun m hm ↦ False.elim (h₂ ⟨m, hm⟩)]
@[simp] theorem wrapAroundSel_zero (X : Set ℕ) : wrapAroundSel X 0 = stdArithSel X 0 := by
  by_cases h : ∃ m, m ∈ X ∧ 0 ≤ m
  · exact wrapAroundSel_eq_stdArithSel_of_exists h
  · exact wrapAroundSel_eq_stdArithSel_zero_of_not_exists h
@[simp] theorem wrapAroundSel_empty (n : ℕ) : wrapAroundSel ∅ n = ∅ := by
  rw [wrapAroundSel_eq_stdArithSel_zero_of_not_exists fun ⟨_, hm, _⟩ ↦ hm, stdArithSel_empty]

private def rotLe (n k m : ℕ) : Prop :=
  (n ≤ k ∧ (n ≤ m → k ≤ m)) ∨ (k < n ∧ m < n ∧ k ≤ m)

private theorem mem_wrapAroundSel_iff {X : Set ℕ} {n k : ℕ} :
    k ∈ wrapAroundSel X n ↔ k ∈ X ∧ ∀ m ∈ X, rotLe n k m := by
  by_cases h₁ : ∃ m, m ∈ X ∧ n ≤ m
  · rw [wrapAroundSel_eq_stdArithSel_of_exists h₁, mem_stdArithSel_iff]
    refine ⟨fun ⟨hkX, hnk, hmin⟩ ↦ ⟨hkX, fun m hmX ↦ Or.inl ⟨hnk, hmin m hmX⟩⟩,
      fun ⟨hkX, hrot⟩ ↦ ?_⟩
    rcases h₁ with ⟨m₀, hm₀X, hnm₀⟩
    have hnk : n ≤ k := by rcases hrot m₀ hm₀X with ⟨hnk, _⟩ | ⟨_, hm₀lt, _⟩ <;> omega
    exact ⟨hkX, hnk, fun m hmX hnm ↦ by rcases hrot m hmX with ⟨_, hm'⟩ | ⟨hlt, _, _⟩ <;> omega⟩
  · rw [wrapAroundSel_eq_stdArithSel_zero_of_not_exists h₁, mem_stdArithSel_iff]
    have hall_lt : ∀ m ∈ X, m < n := fun m hmX ↦ Nat.lt_of_not_ge fun hnm ↦ h₁ ⟨m, hmX, hnm⟩
    refine ⟨fun ⟨hkX, _, hmin⟩ ↦ ⟨hkX, fun m hmX ↦
        Or.inr ⟨hall_lt k hkX, hall_lt m hmX, hmin m hmX (Nat.zero_le m)⟩⟩,
      fun ⟨hkX, hrot⟩ ↦ ⟨hkX, Nat.zero_le k, fun m hmX _ ↦ ?_⟩⟩
    have hkl := hall_lt k hkX
    rcases hrot m hmX with ⟨hnk, _⟩ | ⟨_, _, hkm⟩ <;> omega

private theorem exists_mem_wrapAroundSel_of_nonempty {X : Set ℕ} (hX : X.Nonempty) (n : ℕ) :
    ∃ k, k ∈ wrapAroundSel X n := by
  by_cases h₁ : ∃ m, m ∈ X ∧ n ≤ m
  · rw [wrapAroundSel_eq_stdArithSel_of_exists h₁]; exact exists_mem_stdArithSel_of_exists h₁
  · rw [wrapAroundSel_eq_stdArithSel_zero_of_not_exists h₁]
    rcases hX with ⟨m, hm⟩; exact exists_mem_stdArithSel_of_exists ⟨m, hm, Nat.zero_le m⟩

private theorem wrapAroundSel_eq_empty_iff {X : Set ℕ} {n : ℕ} :
    wrapAroundSel X n = ∅ ↔ X = ∅ := by
  refine ⟨fun hemp ↦ ?_, fun hX ↦ hX ▸ wrapAroundSel_empty n⟩
  by_contra hne
  rcases exists_mem_wrapAroundSel_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) n with ⟨k, hk⟩
  exact Set.eq_empty_iff_forall_notMem.mp hemp k hk

private theorem wrapAroundSel_subset (X : Set ℕ) (n : ℕ) : wrapAroundSel X n ⊆ X :=
  fun _ hk ↦ (mem_wrapAroundSel_iff.mp hk).1
private theorem mem_wrapAroundSel_self {X : Set ℕ} {n : ℕ} (hn : n ∈ X) :
    n ∈ wrapAroundSel X n := mem_wrapAroundSel_iff.mpr ⟨hn, fun _ _ ↦ Or.inl ⟨le_rfl, id⟩⟩
private theorem wrapAroundSel_unique {X : Set ℕ} {n u v : ℕ}
    (hu : u ∈ wrapAroundSel X n) (hv : v ∈ wrapAroundSel X n) : u = v := by
  rcases mem_wrapAroundSel_iff.mp hu with ⟨huX, hrotu⟩
  rcases mem_wrapAroundSel_iff.mp hv with ⟨hvX, hrotv⟩
  have h1 := hrotu v hvX; have h2 := hrotv u huX; unfold rotLe at h1 h2; omega
private theorem wrapAroundSel_uniform_sub {X Y : Set ℕ} {n : ℕ}
    (hXY : wrapAroundSel X n ⊆ Y) (hYX : wrapAroundSel Y n ⊆ X) :
    wrapAroundSel X n ⊆ wrapAroundSel Y n := by
  intro k hk; rcases mem_wrapAroundSel_iff.mp hk with ⟨_, hrotX⟩
  refine mem_wrapAroundSel_iff.mpr ⟨hXY hk, fun m hmY ↦ ?_⟩
  rcases exists_mem_wrapAroundSel_of_nonempty ⟨m, hmY⟩ n with ⟨r, hr⟩
  rcases mem_wrapAroundSel_iff.mp hr with ⟨_, hrotY⟩
  have hkr := hrotX r (hYX hr); have hrm := hrotY m hmY; unfold rotLe at hkr hrm ⊢; omega
private theorem wrapAroundSel_uniform {X Y : Set ℕ} {n : ℕ}
    (hXY : wrapAroundSel X n ⊆ Y) (hYX : wrapAroundSel Y n ⊆ X) :
    wrapAroundSel X n = wrapAroundSel Y n :=
  Set.Subset.antisymm (wrapAroundSel_uniform_sub hXY hYX) (wrapAroundSel_uniform_sub hYX hXY)

/-! ### 2. Standard Weakly Stalnakerian Arithmetic Model (`stdArithFrame` / `stdArithModel`) -/

/-- Standard arithmetic predicate interpretation on `World = ℕ`, `Domain = ℕ`:
`I(1, 0, n) = {fun _ ↦ n}`, `I(3, 0, n)` is addition, `I(3, 1, n)` is multiplication, and `∅`
elsewhere. -/
def stdArithInterp : (k : ℕ) → ℕ → ℕ → Set (Fin k → ℕ)
  | 1, 0, n => {fun _ ↦ n}
  | 3, 0, _ => {v | v 0 + v 1 = v 2}
  | 3, 1, _ => {v | v 0 * v 1 = v 2}
  | _, _, _ => ∅

@[simp] theorem stdArithInterp_one_zero (n : ℕ) : stdArithInterp 1 0 n = {fun _ ↦ n} := by rfl
@[simp] theorem stdArithInterp_three_zero (n : ℕ) :
    stdArithInterp 3 0 n = {v | v 0 + v 1 = v 2} := by rfl
@[simp] theorem stdArithInterp_three_one (n : ℕ) :
    stdArithInterp 3 1 n = {v | v 0 * v 1 = v 2} := by rfl

/-- Standard weakly Stalnakerian selection frame on `W = D = ℕ` with universal accessibility,
constant local domains, and selection function `stdArithSel`. -/
noncomputable abbrev stdArithFrame : SelectionFrame.{0, 0} where
  World := ℕ
  Domain := ℕ
  nonemptyWorld := ⟨0⟩
  nonemptyDomain := ⟨0⟩
  acc _ _ := True
  sel := stdArithSel
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ _ := trivial

theorem stdArithFrame_def : stdArithFrame =
    { World := ℕ, Domain := ℕ, nonemptyWorld := ⟨0⟩, nonemptyDomain := ⟨0⟩,
      acc := fun _ _ ↦ True, sel := stdArithSel, localDomain := fun _ ↦ Set.univ,
      sel_subset_acc := fun _ _ _ _ ↦ trivial } := by rfl

/-- Standard weakly Stalnakerian arithmetic selection model on `stdArithFrame`. -/
noncomputable abbrev stdArithModel : SelectionStructure.{0, 0} where
  frame := stdArithFrame
  interp := stdArithInterp

theorem stdArithModel_def :
    stdArithModel = { frame := stdArithFrame, interp := stdArithInterp } := by rfl

theorem isWeaklyStalnakerian_stdArithFrame : stdArithFrame.IsWeaklyStalnakerian := by
  rw [stdArithFrame.isWeaklyStalnakerian_iff, stdArithFrame.hasSuccess_iff,
    stdArithFrame.hasWeakCentering_iff, stdArithFrame.hasUniformity_iff,
    stdArithFrame.hasUniqueness_iff]
  exact ⟨stdArithSel_subset, fun _ _ ↦ mem_stdArithSel_self,
    fun _ _ _ ↦ stdArithSel_uniform, fun _ _ _ _ ↦ stdArithSel_unique⟩
theorem isConstantDomain_stdArithFrame : stdArithFrame.IsConstantDomain :=
  stdArithFrame.isConstantDomain_iff.mpr fun _ ↦ rfl
theorem isUniversalAcc_stdArithFrame : stdArithFrame.IsUniversalAcc :=
  stdArithFrame.isUniversalAcc_iff.mpr fun _ _ ↦ trivial

section SharedNatModelZero

private abbrev mkNatArithModel (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) : SelectionStructure.{0, 0} where
  frame :=
    { World := ℕ, Domain := ℕ, nonemptyWorld := ⟨0⟩, nonemptyDomain := ⟨0⟩,
      acc := acc, sel := sel, localDomain := fun _ ↦ Set.univ, sel_subset_acc := hacc }
  interp := stdArithInterp

private theorem fProp_mkNatArithModel (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (a : ℕ) :
    FProp (mkNatArithModel acc sel hacc) a = {a} := by
  ext v; rw [mem_FProp_iff]
  change (fun _ : Fin 1 ↦ a) ∈ ({fun _ : Fin 1 ↦ v} : Set (Fin 1 → ℕ)) ↔ v = a
  rw [Set.mem_singleton_iff]
  exact ⟨fun h ↦ (congrFun h 0).symm, fun h ↦ funext fun _ ↦ h.symm⟩

private theorem nwSet_mkNatArithModel_zero (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (hsel0 : ∀ X, sel X 0 = stdArithSel X 0) :
    NwSet (mkNatArithModel acc sel hacc) 0 = Set.univ := by
  ext a; rw [mem_NwSet_iff, fProp_mkNatArithModel]
  change a ∈ (Set.univ : Set ℕ) ∧ (sel {a} 0).Nonempty ↔ a ∈ Set.univ
  rw [hsel0, stdArithSel_singleton_zero]
  exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, a, Set.mem_singleton a⟩⟩

private theorem domLt_mkNatArithModel_zero_iff (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (hsel0 : ∀ X, sel X 0 = stdArithSel X 0)
    (a b : ℕ) : domLt (mkNatArithModel acc sel hacc) 0 a b ↔ a < b := by
  rw [domLt_iff, nwSet_mkNatArithModel_zero acc sel hacc hsel0, fProp_mkNatArithModel,
    fProp_mkNatArithModel]
  change a ∈ Set.univ ∧ b ∈ Set.univ ∧ sel ({a} ∪ {b}) 0 ⊆ ({b} : Set ℕ)ᶜ ↔ a < b
  rw [hsel0, stdArithSel_pair_zero]
  simp only [Set.mem_univ, true_and, Set.singleton_subset_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]; omega

private theorem domEquiv_mkNatArithModel_zero_iff (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (hsel0 : ∀ X, sel X 0 = stdArithSel X 0)
    (a b : ℕ) : domEquiv (mkNatArithModel acc sel hacc) 0 a b ↔ a = b := by
  rw [domEquiv_iff, nwSet_mkNatArithModel_zero acc sel hacc hsel0, fProp_mkNatArithModel,
    fProp_mkNatArithModel]
  change a ∈ Set.univ ∧ b ∈ Set.univ ∧ sel ({a} ∪ {b}) 0 ⊆ ({a} : Set ℕ) ∩ {b} ↔ a = b
  rw [hsel0, stdArithSel_pair_zero]
  simp only [Set.mem_univ, true_and, Set.singleton_subset_iff, Set.mem_inter_iff,
    Set.mem_singleton_iff]; omega

private theorem zwSet_mkNatArithModel_zero (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (hsel0 : ∀ X, sel X 0 = stdArithSel X 0) :
    ZwSet (mkNatArithModel acc sel hacc) 0 = {0} := by
  ext a; rw [mem_ZwSet_iff, nwSet_mkNatArithModel_zero acc sel hacc hsel0]
  simp only [domLt_mkNatArithModel_zero_iff acc sel hacc hsel0, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hno⟩ ↦ Nat.eq_zero_of_not_pos (hno 0 trivial),
    fun ha ↦ ⟨trivial, trivial, fun b _ hba ↦ by omega⟩⟩

private theorem swRel_mkNatArithModel_zero_iff (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (hsel0 : ∀ X, sel X 0 = stdArithSel X 0)
    (a b : ℕ) : SwRel (mkNatArithModel acc sel hacc) 0 a b ↔ b = a + 1 := by
  rw [swRel_iff]; simp only [domLt_mkNatArithModel_zero_iff acc sel hacc hsel0]
  refine ⟨fun ⟨_, _, hab, hno⟩ ↦ ?_, fun hb ↦ ⟨trivial, trivial, by omega, fun c _ ↦ by omega⟩⟩
  by_contra hne; exact hno (a + 1) trivial ⟨by omega, by omega⟩

private theorem awRel_mkNatArithModel_zero_iff (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (a b c : ℕ) :
    AwRel (mkNatArithModel acc sel hacc) 0 a b c ↔ a + b = c := by
  rw [awRel_iff]; exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨trivial, trivial, trivial, h⟩⟩

private theorem mwRel_mkNatArithModel_zero_iff (acc : ℕ → ℕ → Prop) (sel : Set ℕ → ℕ → Set ℕ)
    (hacc : ∀ P w, sel P w ⊆ {v | acc w v}) (a b c : ℕ) :
    MwRel (mkNatArithModel acc sel hacc) 0 a b c ↔ a * b = c := by
  rw [mwRel_iff]; exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨trivial, trivial, trivial, h⟩⟩

private theorem worldSatisfies_mkNatArithModel_zero_axConj (acc : ℕ → ℕ → Prop)
    (sel : Set ℕ → ℕ → Set ℕ) (hacc : ∀ P w, sel P w ⊆ {v | acc w v})
    (hsel0 : ∀ X, sel X 0 = stdArithSel X 0) :
    axConj.WorldSatisfies (mkNatArithModel acc sel hacc) 0 := by
  rw [worldSatisfies_axConj_iff, worldSatisfies_ax1Zero_iff, worldSatisfies_ax2Succ_iff,
    worldSatisfies_ax3Pred_iff, worldSatisfies_ax4Cong_iff, worldSatisfies_ax5Func_iff,
    worldSatisfies_ax6Unit_iff, worldSatisfies_ax7Add_iff, worldSatisfies_ax8Prod_iff]
  simp only [nwSet_mkNatArithModel_zero acc sel hacc hsel0,
    zwSet_mkNatArithModel_zero acc sel hacc hsel0,
    domEquiv_mkNatArithModel_zero_iff acc sel hacc hsel0,
    swRel_mkNatArithModel_zero_iff acc sel hacc hsel0,
    awRel_mkNatArithModel_zero_iff acc sel hacc,
    mwRel_mkNatArithModel_zero_iff acc sel hacc, Set.mem_singleton_iff]
  refine ⟨⟨0, trivial⟩, fun a _ ↦ ⟨a + 1, trivial, rfl⟩,
    fun a _ ha0 ↦ ⟨a - 1, trivial, by omega⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x₁ x₂ x₃ _ _ _ rfl rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩
  · rintro x y z z' rfl rfl; rfl
  · rintro x y z z' rfl rfl; rfl
  · rintro x _ _ rfl; exact ⟨Nat.add_zero x, Nat.mul_zero x⟩
  · intro x y y' z z' hy hz hxyz; omega
  · rintro x y y' z u rfl hzxu rfl; rw [Nat.mul_add_one, hzxu]

end SharedNatModelZero

@[simp] theorem FProp_stdArithModel (a : ℕ) : FProp stdArithModel a = {a} :=
  fProp_mkNatArithModel _ _ _ a
@[simp] theorem NwSet_stdArithModel_zero : NwSet stdArithModel 0 = Set.univ :=
  nwSet_mkNatArithModel_zero _ _ _ fun _ ↦ rfl
theorem mem_NwSet_stdArithModel_zero (n : ℕ) : n ∈ NwSet stdArithModel 0 := by simp
theorem domLt_stdArithModel_zero_iff {a b : ℕ} : domLt stdArithModel 0 a b ↔ a < b :=
  domLt_mkNatArithModel_zero_iff _ _ _ (fun _ ↦ rfl) a b
theorem domEquiv_stdArithModel_zero_iff {a b : ℕ} :
    domEquiv stdArithModel 0 a b ↔ a = b :=
  domEquiv_mkNatArithModel_zero_iff _ _ _ (fun _ ↦ rfl) a b
@[simp] theorem ZwSet_stdArithModel_zero : ZwSet stdArithModel 0 = {0} :=
  zwSet_mkNatArithModel_zero _ _ _ fun _ ↦ rfl
theorem SwRel_stdArithModel_zero_iff {a b : ℕ} :
    SwRel stdArithModel 0 a b ↔ b = a + 1 :=
  swRel_mkNatArithModel_zero_iff _ _ _ (fun _ ↦ rfl) a b
theorem AwRel_stdArithModel_zero_iff {a b c : ℕ} :
    AwRel stdArithModel 0 a b c ↔ a + b = c := awRel_mkNatArithModel_zero_iff _ _ _ a b c
theorem MwRel_stdArithModel_zero_iff {a b c : ℕ} :
    MwRel stdArithModel 0 a b c ↔ a * b = c := mwRel_mkNatArithModel_zero_iff _ _ _ a b c

/-- The arithmetic axiom conjunction `axConj` holds at world `0` in `stdArithModel`. -/
theorem worldSatisfies_stdArithModel_zero_axConj : axConj.WorldSatisfies stdArithModel 0 :=
  worldSatisfies_mkNatArithModel_zero_axConj _ _ _ fun _ ↦ rfl
/-- Explicit canonical order isomorphism `NwQuot isWeaklyStalnakerian_stdArithFrame 0 ≃o ℕ`
sending each equivalence class `[n]` at world `0` in `stdArithModel` to `n : ℕ`. -/
noncomputable def stdNwQuotOrderIso :
    NwQuot (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0 ≃o ℕ :=
  nwQuotOrderIsoNat (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame
    (worldSatisfies_axZeroSuccPred_of_axConj worldSatisfies_stdArithModel_zero_axConj)
private theorem stdNwQuotOrderIso_mk_nat : ∀ n : ℕ,
    stdNwQuotOrderIso (nwQuotMk (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0
      ⟨n, mem_NwSet_stdArithModel_zero n⟩) = n
  | 0 => (mem_ZwSet_iff_apply_eq_zero (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame
      stdNwQuotOrderIso ⟨0, mem_NwSet_stdArithModel_zero 0⟩).mp
      (by rw [ZwSet_stdArithModel_zero]; exact Set.mem_singleton 0)
  | n + 1 => by
    have hsucc := (swRel_iff_succ (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame
      stdNwQuotOrderIso ⟨n, mem_NwSet_stdArithModel_zero n⟩
      ⟨n + 1, mem_NwSet_stdArithModel_zero (n + 1)⟩).mp (SwRel_stdArithModel_zero_iff.mpr rfl)
    rw [stdNwQuotOrderIso_mk_nat n] at hsucc; exact hsucc
@[simp] theorem stdNwQuotOrderIso_mk (a : NwSet stdArithModel 0) :
    stdNwQuotOrderIso (nwQuotMk (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0 a) =
      a.1 := stdNwQuotOrderIso_mk_nat a.1
theorem stdNwQuotOrderIso_symm_apply (n : ℕ) :
    stdNwQuotOrderIso.symm n = nwQuotMk (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0
      ⟨n, mem_NwSet_stdArithModel_zero n⟩ :=
  stdNwQuotOrderIso.injective (by rw [stdNwQuotOrderIso.apply_symm_apply, stdNwQuotOrderIso_mk])
/-- Canonical section of `nwQuotMk` at world `0` in `stdArithModel`. -/
noncomputable def stdNwSection
    (q : NwQuot (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0) :
    NwSet stdArithModel 0 :=
  ⟨stdNwQuotOrderIso q, mem_NwSet_stdArithModel_zero (stdNwQuotOrderIso q)⟩
@[simp] theorem nwQuotMk_stdNwSection
    (q : NwQuot (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0) :
    nwQuotMk (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0 (stdNwSection q) = q :=
  stdNwQuotOrderIso.injective (stdNwQuotOrderIso_mk (stdNwSection q))
theorem stdNwSection_val
    (q : NwQuot (M := stdArithModel) isWeaklyStalnakerian_stdArithFrame 0) :
    (stdNwSection q).1 = stdNwQuotOrderIso q := by rfl
@[simp] theorem stdNwSection_symm_val (n : ℕ) :
    (stdNwSection (stdNwQuotOrderIso.symm n)).1 = n := stdNwQuotOrderIso.apply_symm_apply n
theorem stdNwSection_symm_comp (g : ℕ → ℕ) :
    (fun x ↦ (stdNwSection (stdNwQuotOrderIso.symm (g x))).1) = g :=
  funext fun x ↦ stdNwSection_symm_val (g x)

/-! ### 3. Stalnakerian Variants (`geqAccArithModel` and `wrapAroundArithModel`) -/

/-- `stdArithFrame` fails the Limit Assumption (witnessed by `P = {0}` at world `1`). -/
theorem not_hasLimitAssumption_stdArithFrame : ¬ stdArithFrame.HasLimitAssumption := by
  intro hla
  have hemp : stdArithFrame.sel ({0} : Set ℕ) 1 = ∅ :=
    stdArithSel_eq_empty_iff.mpr fun (m : ℕ) hm ↦ by rw [Set.mem_singleton_iff] at hm; omega
  have hinter := stdArithFrame.hasLimitAssumption_iff.mp hla ({0} : Set ℕ) 1 hemp
  exact Set.eq_empty_iff_forall_notMem.mp hinter 0
    ⟨Set.mem_singleton 0, (stdArithFrame.mem_accSet_iff 1 0).mpr trivial⟩
/-- `stdArithFrame` is weakly Stalnakerian but not Stalnakerian. -/
theorem not_isStalnakerian_stdArithFrame : ¬ stdArithFrame.IsStalnakerian :=
  fun hS ↦ not_hasLimitAssumption_stdArithFrame (stdArithFrame.isStalnakerian_iff.mp hS).2.2.1

/-- Stalnakerian arithmetic selection frame obtained by restricting accessibility to
$R(n) = \{k \mid n \le k\}$. -/
noncomputable abbrev geqAccArithFrame : SelectionFrame.{0, 0} where
  World := ℕ
  Domain := ℕ
  nonemptyWorld := ⟨0⟩
  nonemptyDomain := ⟨0⟩
  acc n k := n ≤ k
  sel := stdArithSel
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ hk := stdArithSel_le hk
theorem geqAccArithFrame_def : geqAccArithFrame =
    { World := ℕ, Domain := ℕ, nonemptyWorld := ⟨0⟩, nonemptyDomain := ⟨0⟩,
      acc := (· ≤ ·), sel := stdArithSel, localDomain := fun _ ↦ Set.univ,
      sel_subset_acc := fun _ _ _ hk ↦ stdArithSel_le hk } := by rfl
/-- Stalnakerian arithmetic selection model on `geqAccArithFrame`. -/
noncomputable abbrev geqAccArithModel : SelectionStructure.{0, 0} where
  frame := geqAccArithFrame
  interp := stdArithInterp
theorem geqAccArithModel_def :
    geqAccArithModel = { frame := geqAccArithFrame, interp := stdArithInterp } := by rfl

theorem isStalnakerian_geqAccArithFrame : geqAccArithFrame.IsStalnakerian := by
  rw [geqAccArithFrame.isStalnakerian_iff, geqAccArithFrame.hasSuccess_iff,
    geqAccArithFrame.hasWeakCentering_iff, geqAccArithFrame.hasLimitAssumption_iff,
    geqAccArithFrame.hasUniformity_iff, geqAccArithFrame.hasUniqueness_iff]
  refine ⟨stdArithSel_subset, fun _ _ ↦ mem_stdArithSel_self, fun P n hemp ↦ ?_,
    fun _ _ _ ↦ stdArithSel_uniform, fun _ _ _ _ ↦ stdArithSel_unique⟩
  ext k
  simp only [Set.mem_inter_iff, geqAccArithFrame.mem_accSet_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  exact fun hkP ↦ Nat.not_le_of_lt ((stdArithSel_eq_empty_iff.mp hemp) k hkP)

theorem isWeaklyStalnakerian_geqAccArithFrame : geqAccArithFrame.IsWeaklyStalnakerian :=
  isWeaklyStalnakerian_of_isStalnakerian isStalnakerian_geqAccArithFrame
theorem isConstantDomain_geqAccArithFrame : geqAccArithFrame.IsConstantDomain :=
  geqAccArithFrame.isConstantDomain_iff.mpr fun _ ↦ rfl
theorem worldSatisfies_geqAccArithModel_zero_axConj :
    axConj.WorldSatisfies geqAccArithModel 0 :=
  worldSatisfies_mkNatArithModel_zero_axConj _ _ _ fun _ ↦ rfl

/-- Universal-accessibility, constant-domain Stalnakerian arithmetic selection frame using
`wrapAroundSel`. -/
noncomputable abbrev wrapAroundArithFrame : SelectionFrame.{0, 0} where
  World := ℕ
  Domain := ℕ
  nonemptyWorld := ⟨0⟩
  nonemptyDomain := ⟨0⟩
  acc _ _ := True
  sel := wrapAroundSel
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ _ := trivial

theorem wrapAroundArithFrame_def : wrapAroundArithFrame =
    { World := ℕ, Domain := ℕ, nonemptyWorld := ⟨0⟩, nonemptyDomain := ⟨0⟩,
      acc := fun _ _ ↦ True, sel := wrapAroundSel, localDomain := fun _ ↦ Set.univ,
      sel_subset_acc := fun _ _ _ _ ↦ trivial } := by rfl

/-- Universal-accessibility, constant-domain Stalnakerian arithmetic selection model on
`wrapAroundArithFrame`. -/
noncomputable abbrev wrapAroundArithModel : SelectionStructure.{0, 0} where
  frame := wrapAroundArithFrame
  interp := stdArithInterp
theorem wrapAroundArithModel_def :
    wrapAroundArithModel = { frame := wrapAroundArithFrame, interp := stdArithInterp } := by rfl

theorem isStalnakerian_wrapAroundArithFrame : wrapAroundArithFrame.IsStalnakerian := by
  rw [wrapAroundArithFrame.isStalnakerian_iff, wrapAroundArithFrame.hasSuccess_iff,
    wrapAroundArithFrame.hasWeakCentering_iff, wrapAroundArithFrame.hasLimitAssumption_iff,
    wrapAroundArithFrame.hasUniformity_iff, wrapAroundArithFrame.hasUniqueness_iff]
  refine ⟨wrapAroundSel_subset, fun _ _ ↦ mem_wrapAroundSel_self, fun P n hemp ↦ ?_,
    fun _ _ _ ↦ wrapAroundSel_uniform, fun _ _ _ _ ↦ wrapAroundSel_unique⟩
  rw [wrapAroundSel_eq_empty_iff.mp hemp, Set.empty_inter]

theorem isWeaklyStalnakerian_wrapAroundArithFrame : wrapAroundArithFrame.IsWeaklyStalnakerian :=
  isWeaklyStalnakerian_of_isStalnakerian isStalnakerian_wrapAroundArithFrame
theorem isUniversalAcc_wrapAroundArithFrame : wrapAroundArithFrame.IsUniversalAcc :=
  wrapAroundArithFrame.isUniversalAcc_iff.mpr fun _ _ ↦ trivial
theorem isConstantDomain_wrapAroundArithFrame : wrapAroundArithFrame.IsConstantDomain :=
  wrapAroundArithFrame.isConstantDomain_iff.mpr fun _ ↦ rfl
theorem worldSatisfies_wrapAroundArithModel_zero_axConj :
    axConj.WorldSatisfies wrapAroundArithModel 0 :=
  worldSatisfies_mkNatArithModel_zero_axConj _ _ _ wrapAroundSel_zero

/-! ### 4. Extended-Domain Stalnakerian Model (`extWrapAroundArithModel`) -/

/-- Extended arithmetic predicate interpretation on `World = ℕ`, `Domain = Option ℕ`, interpreting
`F, A, M` on `some '' Set.univ` and leaving `none` outside every predicate extension. -/
def extArithInterp : (k : ℕ) → ℕ → ℕ → Set (Fin k → Option ℕ)
  | 1, 0, n => {fun _ ↦ some n}
  | 3, 0, _ => {v | ∃ a b c : ℕ, v 0 = some a ∧ v 1 = some b ∧ v 2 = some c ∧ a + b = c}
  | 3, 1, _ => {v | ∃ a b c : ℕ, v 0 = some a ∧ v 1 = some b ∧ v 2 = some c ∧ a * b = c}
  | _, _, _ => ∅

@[simp] theorem extArithInterp_one_zero (n : ℕ) :
    extArithInterp 1 0 n = {fun _ ↦ some n} := by rfl
@[simp] theorem extArithInterp_three_zero (n : ℕ) : extArithInterp 3 0 n =
    {v | ∃ a b c : ℕ, v 0 = some a ∧ v 1 = some b ∧ v 2 = some c ∧ a + b = c} := by rfl
@[simp] theorem extArithInterp_three_one (n : ℕ) : extArithInterp 3 1 n =
    {v | ∃ a b c : ℕ, v 0 = some a ∧ v 1 = some b ∧ v 2 = some c ∧ a * b = c} := by rfl

/-- Constant-domain, universal-accessibility Stalnakerian selection frame on `World = ℕ` and
`Domain = Option ℕ` using `wrapAroundSel`. -/
noncomputable abbrev extWrapAroundArithFrame : SelectionFrame.{0, 0} where
  World := ℕ
  Domain := Option ℕ
  nonemptyWorld := ⟨0⟩
  nonemptyDomain := ⟨none⟩
  acc _ _ := True
  sel := wrapAroundSel
  localDomain _ := Set.univ
  sel_subset_acc _ _ _ _ := trivial

theorem extWrapAroundArithFrame_def : extWrapAroundArithFrame =
    { World := ℕ, Domain := Option ℕ, nonemptyWorld := ⟨0⟩, nonemptyDomain := ⟨none⟩,
      acc := fun _ _ ↦ True, sel := wrapAroundSel, localDomain := fun _ ↦ Set.univ,
      sel_subset_acc := fun _ _ _ _ ↦ trivial } := by rfl

/-- Extended-domain Stalnakerian arithmetic selection model on `extWrapAroundArithFrame`. -/
noncomputable abbrev extWrapAroundArithModel : SelectionStructure.{0, 0} where
  frame := extWrapAroundArithFrame
  interp := extArithInterp
theorem extWrapAroundArithModel_def :
    extWrapAroundArithModel =
      { frame := extWrapAroundArithFrame, interp := extArithInterp } := by rfl

theorem isStalnakerian_extWrapAroundArithFrame : extWrapAroundArithFrame.IsStalnakerian := by
  rw [extWrapAroundArithFrame.isStalnakerian_iff, extWrapAroundArithFrame.hasSuccess_iff,
    extWrapAroundArithFrame.hasWeakCentering_iff,
    extWrapAroundArithFrame.hasLimitAssumption_iff, extWrapAroundArithFrame.hasUniformity_iff,
    extWrapAroundArithFrame.hasUniqueness_iff]
  refine ⟨wrapAroundSel_subset, fun _ _ ↦ mem_wrapAroundSel_self, fun P n hemp ↦ ?_,
    fun _ _ _ ↦ wrapAroundSel_uniform, fun _ _ _ _ ↦ wrapAroundSel_unique⟩
  rw [wrapAroundSel_eq_empty_iff.mp hemp, Set.empty_inter]

theorem isWeaklyStalnakerian_extWrapAroundArithFrame :
    extWrapAroundArithFrame.IsWeaklyStalnakerian :=
  isWeaklyStalnakerian_of_isStalnakerian isStalnakerian_extWrapAroundArithFrame
theorem isConstantDomain_extWrapAroundArithFrame : extWrapAroundArithFrame.IsConstantDomain :=
  extWrapAroundArithFrame.isConstantDomain_iff.mpr fun _ ↦ rfl
theorem isUniversalAcc_extWrapAroundArithFrame : extWrapAroundArithFrame.IsUniversalAcc :=
  extWrapAroundArithFrame.isUniversalAcc_iff.mpr fun _ _ ↦ trivial

@[simp] theorem FProp_extWrapAroundArithModel_some (a : ℕ) :
    FProp extWrapAroundArithModel (some a) = {a} := by
  ext v; rw [mem_FProp_iff]
  change (fun _ : Fin 1 ↦ some a) ∈ ({fun _ : Fin 1 ↦ some v} : Set (Fin 1 → Option ℕ)) ↔ v = a
  rw [Set.mem_singleton_iff]
  exact ⟨fun h ↦ Option.some.inj (congrFun h 0).symm, fun h ↦ funext fun _ ↦ congrArg some h.symm⟩
@[simp] theorem FProp_extWrapAroundArithModel_none :
    FProp extWrapAroundArithModel (none : Option ℕ) = ∅ := by
  ext v; rw [mem_FProp_iff]
  change (fun _ : Fin 1 ↦ (none : Option ℕ)) ∈ ({fun _ : Fin 1 ↦ some v} : Set _) ↔ False
  rw [Set.mem_singleton_iff]
  exact ⟨(fun h ↦ by have h0 := congrFun h 0; cases h0), False.elim⟩
@[simp] theorem mem_NwSet_extWrapAroundArithModel_zero_iff {x : Option ℕ} :
    x ∈ NwSet extWrapAroundArithModel 0 ↔ ∃ a : ℕ, x = some a := by
  cases x with
  | none =>
    rw [mem_NwSet_iff]
    change none ∈ Set.univ ∧ (wrapAroundSel (FProp extWrapAroundArithModel none) 0).Nonempty ↔ _
    rw [FProp_extWrapAroundArithModel_none, wrapAroundSel_empty]; simp
  | some a =>
    rw [mem_NwSet_iff]
    change some a ∈ Set.univ ∧
      (wrapAroundSel (FProp extWrapAroundArithModel (some a)) 0).Nonempty ↔ _
    rw [FProp_extWrapAroundArithModel_some, wrapAroundSel_zero, stdArithSel_singleton_zero]
    exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ⟨trivial, Set.singleton_nonempty a⟩⟩

theorem none_notMem_NwSet_extWrapAroundArithModel_zero :
    (none : Option ℕ) ∉ NwSet extWrapAroundArithModel 0 := by
  rw [mem_NwSet_extWrapAroundArithModel_zero_iff]; rintro ⟨_, h⟩; cases h
/-- The non-standard element `none : Option ℕ` refutes `NForm 0` at world `0` in
`extWrapAroundArithModel`. -/
theorem not_satisfies_NForm_none :
    ¬ (NForm 0).Satisfies extWrapAroundArithModel 0 (fun _ ↦ none) := by
  rw [satisfies_NForm_iff_mem_NwSet (Set.mem_univ _)]
  exact none_notMem_NwSet_extWrapAroundArithModel_zero
theorem not_satisfies_NForm_of_eq_none {x : ℕ} {g : ℕ → Option ℕ} (hg : g x = none) :
    ¬ (NForm x).Satisfies extWrapAroundArithModel 0 g := by
  rw [satisfies_NForm_iff_mem_NwSet (Set.mem_univ _), hg]
  exact none_notMem_NwSet_extWrapAroundArithModel_zero

private theorem domLt_extWrapAroundArithModel_zero_iff {x y : Option ℕ} :
    domLt extWrapAroundArithModel 0 x y ↔ ∃ a b : ℕ, x = some a ∧ y = some b ∧ a < b := by
  rw [domLt_iff, mem_NwSet_extWrapAroundArithModel_zero_iff,
    mem_NwSet_extWrapAroundArithModel_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hsub⟩
    change wrapAroundSel (FProp extWrapAroundArithModel (some a) ∪
      FProp extWrapAroundArithModel (some b)) 0 ⊆
        (FProp extWrapAroundArithModel (some b))ᶜ at hsub
    rw [FProp_extWrapAroundArithModel_some, FProp_extWrapAroundArithModel_some,
      wrapAroundSel_zero, stdArithSel_pair_zero] at hsub
    simp only [Set.singleton_subset_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at hsub
    exact ⟨a, b, rfl, rfl, by omega⟩
  · rintro ⟨a, b, rfl, rfl, hab⟩; refine ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩
    change wrapAroundSel (FProp extWrapAroundArithModel (some a) ∪
      FProp extWrapAroundArithModel (some b)) 0 ⊆ (FProp extWrapAroundArithModel (some b))ᶜ
    rw [FProp_extWrapAroundArithModel_some, FProp_extWrapAroundArithModel_some,
      wrapAroundSel_zero, stdArithSel_pair_zero]
    simp only [Set.singleton_subset_iff, Set.mem_compl_iff, Set.mem_singleton_iff]; omega
private theorem domEquiv_extWrapAroundArithModel_zero_iff {x y : Option ℕ} :
    domEquiv extWrapAroundArithModel 0 x y ↔ ∃ a : ℕ, x = some a ∧ y = some a := by
  rw [domEquiv_iff, mem_NwSet_extWrapAroundArithModel_zero_iff,
    mem_NwSet_extWrapAroundArithModel_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hsub⟩
    change wrapAroundSel (FProp extWrapAroundArithModel (some a) ∪
      FProp extWrapAroundArithModel (some b)) 0 ⊆
        FProp extWrapAroundArithModel (some a) ∩ FProp extWrapAroundArithModel (some b) at hsub
    rw [FProp_extWrapAroundArithModel_some, FProp_extWrapAroundArithModel_some,
      wrapAroundSel_zero, stdArithSel_pair_zero] at hsub
    simp only [Set.singleton_subset_iff, Set.mem_inter_iff, Set.mem_singleton_iff] at hsub
    exact ⟨a, rfl, congrArg some (by omega)⟩
  · rintro ⟨a, rfl, rfl⟩; refine ⟨⟨a, rfl⟩, ⟨a, rfl⟩, ?_⟩
    change wrapAroundSel (FProp extWrapAroundArithModel (some a) ∪
      FProp extWrapAroundArithModel (some a)) 0 ⊆
        FProp extWrapAroundArithModel (some a) ∩ FProp extWrapAroundArithModel (some a)
    rw [FProp_extWrapAroundArithModel_some, wrapAroundSel_zero, stdArithSel_pair_zero]; simp
private theorem mem_ZwSet_extWrapAroundArithModel_zero_iff {x : Option ℕ} :
    x ∈ ZwSet extWrapAroundArithModel 0 ↔ x = some 0 := by
  rw [mem_ZwSet_iff, mem_NwSet_extWrapAroundArithModel_zero_iff]
  simp only [domLt_extWrapAroundArithModel_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, hno⟩
    exact congrArg some
      (Nat.eq_zero_of_not_pos fun hpos ↦ hno (some 0) trivial ⟨0, a, rfl, rfl, hpos⟩)
  · rintro rfl; exact ⟨trivial, ⟨0, rfl⟩, fun _ _ ⟨_, b, _, hb, hlt⟩ ↦ by cases hb; omega⟩
private theorem swRel_extWrapAroundArithModel_zero_iff {x y : Option ℕ} :
    SwRel extWrapAroundArithModel 0 x y ↔ ∃ a : ℕ, x = some a ∧ y = some (a + 1) := by
  rw [swRel_iff]; simp only [domLt_extWrapAroundArithModel_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨a, b, rfl, rfl, hab⟩, hno⟩
    refine ⟨a, rfl, congrArg some ?_⟩; by_contra hne
    exact hno (some (a + 1)) trivial
      ⟨⟨a, a + 1, rfl, rfl, by omega⟩, ⟨a + 1, b, rfl, rfl, by omega⟩⟩
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨trivial, trivial, ⟨a, a + 1, rfl, rfl, by omega⟩, fun z _ ⟨h₁, h₂⟩ ↦ ?_⟩
    rcases h₁ with ⟨a₁, c₁, ha₁, hc₁, hlt₁⟩; rcases h₂ with ⟨c₂, b₂, hc₂, hb₂, hlt₂⟩
    cases ha₁; cases hb₂; have hcc : c₁ = c₂ := Option.some.inj (hc₁.symm.trans hc₂); omega

/-- The arithmetic axiom conjunction `axConj` holds at world `0` in `extWrapAroundArithModel`. -/
theorem worldSatisfies_extWrapAroundArithModel_zero_axConj :
    axConj.WorldSatisfies extWrapAroundArithModel 0 := by
  rw [worldSatisfies_axConj_iff, worldSatisfies_ax1Zero_iff, worldSatisfies_ax2Succ_iff,
    worldSatisfies_ax3Pred_iff, worldSatisfies_ax4Cong_iff, worldSatisfies_ax5Func_iff,
    worldSatisfies_ax6Unit_iff, worldSatisfies_ax7Add_iff, worldSatisfies_ax8Prod_iff]
  refine ⟨⟨some 0, mem_NwSet_extWrapAroundArithModel_zero_iff.mpr ⟨0, rfl⟩⟩, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx; rcases mem_NwSet_extWrapAroundArithModel_zero_iff.mp hx with ⟨a, rfl⟩
    exact ⟨some (a + 1), trivial, swRel_extWrapAroundArithModel_zero_iff.mpr ⟨a, rfl, rfl⟩⟩
  · intro x hx hxZ; rcases mem_NwSet_extWrapAroundArithModel_zero_iff.mp hx with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hxZ (mem_ZwSet_extWrapAroundArithModel_zero_iff.mpr (h ▸ rfl))
    exact ⟨some (a - 1), trivial,
      swRel_extWrapAroundArithModel_zero_iff.mpr ⟨a - 1, rfl, congrArg some (by omega)⟩⟩
  · intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
    rcases domEquiv_extWrapAroundArithModel_zero_iff.mp h₁ with ⟨_, rfl, rfl⟩
    rcases domEquiv_extWrapAroundArithModel_zero_iff.mp h₂ with ⟨_, rfl, rfl⟩
    rcases domEquiv_extWrapAroundArithModel_zero_iff.mp h₃ with ⟨_, rfl, rfl⟩
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x y z z' h₁ h₂
    rcases (awRel_iff.mp h₁).2.2.2 with ⟨a, b, c, hx, hy, hz, hsum⟩
    rcases (awRel_iff.mp h₂).2.2.2 with ⟨a', b', c', hx', hy', hz', hsum'⟩
    have := Option.some.inj (hx.symm.trans hx'); have := Option.some.inj (hy.symm.trans hy')
    exact domEquiv_extWrapAroundArithModel_zero_iff.mpr ⟨c, hz, (show c = c' by omega) ▸ hz'⟩
  · intro x y z z' h₁ h₂
    rcases (mwRel_iff.mp h₁).2.2.2 with ⟨a, b, c, hx, hy, hz, hprod⟩
    rcases (mwRel_iff.mp h₂).2.2.2 with ⟨a', b', c', hx', hy', hz', hprod'⟩
    have ha := Option.some.inj (hx.symm.trans hx'); have hb := Option.some.inj (hy.symm.trans hy')
    have hc : c = c' := by subst ha; subst hb; omega
    exact domEquiv_extWrapAroundArithModel_zero_iff.mpr ⟨c, hz, hc ▸ hz'⟩
  · intro x y hx hy
    rcases mem_NwSet_extWrapAroundArithModel_zero_iff.mp hx with ⟨a, rfl⟩
    rcases mem_ZwSet_extWrapAroundArithModel_zero_iff.mp hy with rfl
    exact ⟨awRel_iff.mpr ⟨trivial, trivial, trivial, a, 0, a, rfl, rfl, rfl, Nat.add_zero a⟩,
      mwRel_iff.mpr ⟨trivial, trivial, trivial, a, 0, 0, rfl, rfl, rfl, Nat.mul_zero a⟩⟩
  · intro x y y' z z' hSy hSz hA
    rcases swRel_extWrapAroundArithModel_zero_iff.mp hSy with ⟨b, rfl, rfl⟩
    rcases swRel_extWrapAroundArithModel_zero_iff.mp hSz with ⟨c, rfl, rfl⟩
    rcases (awRel_iff.mp hA).2.2.2 with ⟨a, b', c', rfl, hb, hc, hsum⟩; cases hb; cases hc
    exact awRel_iff.mpr ⟨trivial, trivial, trivial, a, b + 1, c + 1, rfl, rfl, rfl, by omega⟩
  · intro x y y' z u hSy hA hM
    rcases swRel_extWrapAroundArithModel_zero_iff.mp hSy with ⟨b, rfl, rfl⟩
    rcases (awRel_iff.mp hA).2.2.2 with ⟨c, a, d, rfl, rfl, rfl, hsum⟩
    rcases (mwRel_iff.mp hM).2.2.2 with ⟨a', b', c', ha, hb, hc, hprod⟩
    cases ha; cases hb; cases hc
    exact mwRel_iff.mpr ⟨trivial, trivial, trivial, a, b + 1, d, rfl, rfl, rfl, by
      rw [Nat.mul_add_one, hprod, hsum]⟩
end Papers.arxiv_2608_07387
