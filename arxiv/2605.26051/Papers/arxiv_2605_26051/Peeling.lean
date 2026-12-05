module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2605_26051.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Papers.arxiv_2605_26051.Estimates

/-!
# Peeling of $t$-Intersecting Families and Rough Layer Bounds

Formalizes Section 4 of
`permutations_paper_57.tex` (`arXiv:2605.26051v1`), including
repaired statements and counterexamples for compiled-source discrepancies in
`\label{subsec:peeling}`, and `\label{prop:bound_W_k}`:

1. **Simplification**: `simplifyFamily` iteratively removes proper
   supersets `T₂ ⊃ T₁` and shrinks sets `S` to proper subsets `X ⊂ S` while preserving
   `t`-intersection. Includes `simplify_remove_subset_counterexample`.
2. **Peeling layers**: downward-peeled families `peelT` and
   uniform layers `peelW`, size bounds, `peelW_zero`, repaired inclusion
   `starUnion_peelT_subset_union` (`starUnion_subset_biUnion_peelW`) with
   `peeling_starUnion_eq_counterexample`, and repaired base-`(k + 1)` spread and link bounds
   (`not_isRSpread_linkAt_peelT`, `card_linkAt_peelW_le`) with
   `peeling_spread_base_k_counterexample`.
3. **Rough layer bound**: `card_peelW_le_sum` with repaired base `k + 1` (and
   `prop_bound_W_k_base_k_counterexample`), `peelTerm` ratio monotonicity, maximizer bounds
   (`peelTerm_argmax_eq_k`, `tendsto_peelTerm_argmax_eq_k`, `peelTerm_argmax_ge_half`,
   `peelTerm_argmax_ge_cbrt`), and `card_peelW_le_two_hundred_pow` /
   `eventually_card_peelW_le_two_hundred_pow`.

## Formalization Notes

- **`\label{subsec:peeling}` (`arXiv:2605.26051v1`)**: Removing a smaller set `T₁ ⊂ T₂` violates
  `𝒰[𝒮] ⊆ 𝒰[𝒮']` and the antichain property (`simplify_remove_subset_counterexample`).
  `simplifyFamily` removes the proper superset `T₂` instead.
- **`\label{prop:peeling_properties}` (b) (`arXiv:2605.26051v1`)**: Removing `𝒲_k` can allow a
  smaller member of `𝒯_k \ 𝒲_k` to shrink in `𝒯_{k-1}`, so equality fails
  (`peeling_starUnion_eq_counterexample`); the repaired inclusion is
  `ℱ[𝒯_k] ⊆ ℱ[𝒯_{k-1}] ∪ ℱ[𝒲_k]`.
- **`\label{prop:peeling_properties}` (c)–(d) and `\label{prop:bound_W_k}`
  (`arXiv:2605.26051v1`)**: `|T \ X| ≤ t + k - |X ∩ T|` gives base `k + 1` instead of `k`.
  Base `k` fails sharply at `k = 1` (`peeling_spread_base_k_counterexample`,
  `prop_bound_W_k_base_k_counterexample`), while base `k + 1` restores (c), (d), and
  `\label{cor:bound_W_k}` (constant `200`).
-/

public section

namespace Papers.arxiv_2605_26051

open Finset Filter

/-! ### 1. Simplification of $t$-Intersecting Families -/

section Simplify

private def familyWeight {α : Type*} (𝒮 : Finset (Finset α)) : ℕ :=
  ∑ S ∈ 𝒮, (#S + 1)

private noncomputable def simplifyStep {α : Type*} [DecidableEq α] (t : ℕ)
    (𝒮 : Finset (Finset α)) : Option (Finset (Finset α)) := by
  classical
  exact
    if h1 : ∃ T₁ ∈ 𝒮, ∃ T₂ ∈ 𝒮, T₁ ⊂ T₂ then
      some (𝒮.erase h1.choose_spec.2.choose)
    else if h2 : ∃ S ∈ 𝒮, ∃ X ⊂ S,
        ((insert X (𝒮.erase S) : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t then
      some (insert h2.choose_spec.2.choose (𝒮.erase h2.choose))
    else none

private lemma familyWeight_erase_lt {α : Type*} [DecidableEq α] {𝒮 : Finset (Finset α)}
    {T : Finset α} (hT : T ∈ 𝒮) : familyWeight (𝒮.erase T) < familyWeight 𝒮 := by
  have hEq : familyWeight 𝒮 = (#T + 1) + familyWeight (𝒮.erase T) := by
    simpa [familyWeight] using (add_sum_erase 𝒮 (fun S ↦ #S + 1) hT).symm
  omega

private lemma familyWeight_insert_erase_lt {α : Type*} [DecidableEq α] {𝒮 : Finset (Finset α)}
    {S X : Finset α} (hS : S ∈ 𝒮) (hXS : X ⊂ S) :
    familyWeight (insert X (𝒮.erase S)) < familyWeight 𝒮 := by
  have hEq : familyWeight 𝒮 = (#S + 1) + familyWeight (𝒮.erase S) := by
    simpa [familyWeight] using (add_sum_erase 𝒮 (fun T ↦ #T + 1) hS).symm
  by_cases hXin : X ∈ 𝒮.erase S
  · rw [insert_eq_of_mem hXin]; omega
  · have hIns : familyWeight (insert X (𝒮.erase S)) = (#X + 1) + familyWeight (𝒮.erase S) := by
      simpa [familyWeight] using sum_insert hXin
    have hcard := card_lt_card hXS; omega

private lemma familyWeight_lt_of_simplifyStep {α : Type*} [DecidableEq α] {t : ℕ}
    {𝒮 𝒮' : Finset (Finset α)} (h : simplifyStep t 𝒮 = some 𝒮') :
    familyWeight 𝒮' < familyWeight 𝒮 := by
  classical
  dsimp [simplifyStep] at h
  split_ifs at h with h1 h2
  · cases h; exact familyWeight_erase_lt h1.choose_spec.2.choose_spec.1
  · cases h; exact familyWeight_insert_erase_lt h2.choose_spec.1 h2.choose_spec.2.choose_spec.1

/-- Iteratively simplifies a finite set family `𝒮` with respect to `t`-intersection by removing
proper supersets `T₂ ⊃ T₁` and replacing members `S` by proper subsets `X ⊂ S` whenever doing
so preserves `t`-intersection. -/
noncomputable def simplifyFamily {α : Type*} [DecidableEq α] (t : ℕ)
    (𝒮 : Finset (Finset α)) : Finset (Finset α) :=
  match _ : simplifyStep t 𝒮 with
  | none => 𝒮
  | some 𝒮' => simplifyFamily t 𝒮'
termination_by familyWeight 𝒮
decreasing_by exact familyWeight_lt_of_simplifyStep ‹_›

private lemma simplifyFamily_induction {α : Type*} [DecidableEq α] (t : ℕ)
    {P : Finset (Finset α) → Prop}
    (h1 : ∀ 𝒮 T₁ T₂, T₁ ∈ 𝒮 → T₂ ∈ 𝒮 → T₁ ⊂ T₂ → P 𝒮 → P (𝒮.erase T₂))
    (h2 : ∀ 𝒮 S X, S ∈ 𝒮 → X ⊂ S →
      ((insert X (𝒮.erase S) : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t →
      P 𝒮 → P (insert X (𝒮.erase S)))
    {𝒮 : Finset (Finset α)} (hP : P 𝒮) : P (simplifyFamily t 𝒮) := by
  classical
  induction hn : familyWeight 𝒮 using Nat.strong_induction_on generalizing 𝒮 with
  | ind n ih =>
    rw [simplifyFamily]
    cases hst : simplifyStep t 𝒮 with
    | none => exact hP
    | some 𝒮' =>
      refine ih (familyWeight 𝒮') (hn ▸ familyWeight_lt_of_simplifyStep hst) ?_ rfl
      dsimp [simplifyStep] at hst
      split_ifs at hst with hc1 hc2 <;> cases hst
      · exact h1 𝒮 hc1.choose hc1.choose_spec.2.choose hc1.choose_spec.1
          hc1.choose_spec.2.choose_spec.1 hc1.choose_spec.2.choose_spec.2 hP
      · exact h2 𝒮 hc2.choose hc2.choose_spec.2.choose hc2.choose_spec.1
          hc2.choose_spec.2.choose_spec.1 hc2.choose_spec.2.choose_spec.2 hP

private lemma simplifyStep_none_simplifyFamily {α : Type*} [DecidableEq α] (t : ℕ)
    (𝒮 : Finset (Finset α)) : simplifyStep t (simplifyFamily t 𝒮) = none := by
  induction hn : familyWeight 𝒮 using Nat.strong_induction_on generalizing 𝒮 with
  | ind n ih =>
    rw [simplifyFamily]
    cases hst : simplifyStep t 𝒮 with
    | none => exact hst
    | some 𝒮' => exact ih (familyWeight 𝒮') (hn ▸ familyWeight_lt_of_simplifyStep hst) 𝒮' rfl

/-- If `𝒮` is already an antichain and no member admits a proper subset preserving
`t`-intersection, then `simplifyFamily t 𝒮 = 𝒮`. -/
theorem simplifyFamily_eq_self {α : Type*} [DecidableEq α] {t : ℕ} {𝒮 : Finset (Finset α)}
    (hanti : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset α)))
    (hmin : ∀ S ∈ 𝒮, ∀ X ⊂ S,
      ¬ ((insert X (𝒮.erase S) : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t) :
    simplifyFamily t 𝒮 = 𝒮 := by
  classical
  have hnone : simplifyStep t 𝒮 = none := by
    dsimp [simplifyStep]
    split_ifs with h1 h2
    · obtain ⟨T₁, hT₁, T₂, hT₂, hs⟩ := h1; exact absurd hs.subset (hanti hT₁ hT₂ hs.ne)
    · obtain ⟨S, hS, X, hXS, hi⟩ := h2; exact absurd hi (hmin S hS X hXS)
    · rfl
  rw [simplifyFamily, hnone]

@[simp]
theorem simplifyFamily_empty {α : Type*} [DecidableEq α] (t : ℕ) :
    simplifyFamily t (∅ : Finset (Finset α)) = ∅ :=
  simplifyFamily_eq_self (by simp) (by simp)

/-- Simplifying a `t`-intersecting family yields a `t`-intersecting family. -/
theorem isTIntersecting_simplifyFamily {α : Type*} [DecidableEq α] {t : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) :
    ((simplifyFamily t 𝒮 : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t :=
  simplifyFamily_induction t
    (P := fun ℱ ↦ ((ℱ : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t)
    (fun _ _ T₂ _ _ _ h ↦ h.mono_right (Finset.coe_subset.mpr (erase_subset T₂ _)))
    (fun _ _ _ _ _ hint _ ↦ hint) h𝒮

/-- Property (a) of simplification: `𝒰.starUnion 𝒮 ⊆ 𝒰.starUnion (simplifyFamily t 𝒮)` for every
ambient family `𝒰`. -/
theorem starUnion_subset_starUnion_simplifyFamily {α : Type*} [DecidableEq α] {t : ℕ}
    (𝒰 𝒮 : Finset (Finset α)) :
    𝒰.starUnion 𝒮 ⊆ 𝒰.starUnion (simplifyFamily t 𝒮) := by
  refine simplifyFamily_induction t (P := fun ℱ ↦ 𝒰.starUnion 𝒮 ⊆ 𝒰.starUnion ℱ) ?_ ?_
    Subset.rfl
  · intro ℱ T₁ T₂ hT₁ _ hsub hℱ A hA
    obtain ⟨hA𝒰, S, hSℱ, hSA⟩ := mem_starUnion.mp (hℱ hA)
    refine mem_starUnion.mpr ⟨hA𝒰, ?_⟩
    by_cases hST₂ : S = T₂
    · exact ⟨T₁, mem_erase.mpr ⟨hsub.ne, hT₁⟩, hsub.subset.trans (hST₂ ▸ hSA)⟩
    · exact ⟨S, mem_erase.mpr ⟨hST₂, hSℱ⟩, hSA⟩
  · intro ℱ S X _ hXS _ hℱ A hA
    obtain ⟨hA𝒰, T, hTℱ, hTA⟩ := mem_starUnion.mp (hℱ hA)
    refine mem_starUnion.mpr ⟨hA𝒰, ?_⟩
    by_cases hTS : T = S
    · exact ⟨X, mem_insert_self _ _, hXS.subset.trans (hTS ▸ hTA)⟩
    · exact ⟨T, mem_insert_of_mem (mem_erase.mpr ⟨hTS, hTℱ⟩), hTA⟩

/-- Property (b) of simplification: `simplifyFamily t 𝒮` is an antichain under `⊆`. -/
theorem isAntichain_simplifyFamily {α : Type*} [DecidableEq α] (t : ℕ)
    (𝒮 : Finset (Finset α)) :
    IsAntichain (· ⊆ ·) ((simplifyFamily t 𝒮 : Finset (Finset α)) : Set (Finset α)) := by
  classical
  have hnone := simplifyStep_none_simplifyFamily t 𝒮
  dsimp [simplifyStep] at hnone; split_ifs at hnone with h1 h2
  exact fun T₁ hT₁ T₂ hT₂ hne hsub ↦
    h1 ⟨T₁, hT₁, T₂, hT₂, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩

/-- Property (c) of simplification: if `(𝒮 : Set (Finset α)).IsTIntersecting t`, then no proper
subset `X ⊂ S` of any `S ∈ simplifyFamily t 𝒮` has intersection at least `t` with all members
of `simplifyFamily t 𝒮`. -/
theorem exists_card_inter_lt_of_ssubset_simplifyFamily {α : Type*} [DecidableEq α] {t : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    {S X : Finset α} (hS : S ∈ simplifyFamily t 𝒮) (hXS : X ⊂ S) :
    ∃ T ∈ simplifyFamily t 𝒮, #(X ∩ T) < t := by
  classical
  have hnone := simplifyStep_none_simplifyFamily t 𝒮
  dsimp [simplifyStep] at hnone; split_ifs at hnone with h1 h2
  have hnot : ¬ ((insert X ((simplifyFamily t 𝒮).erase S) : Finset (Finset α)) :
      Set (Finset α)).IsTIntersecting t := fun hint ↦ h2 ⟨S, hS, X, hXS, hint⟩
  rw [Set.isTIntersecting_iff] at hnot; push Not at hnot
  obtain ⟨A, hA, B, hB, hlt⟩ := hnot
  have hint' := isTIntersecting_simplifyFamily h𝒮
  rcases mem_insert.mp hA with rfl | hA'
  · rcases mem_insert.mp hB with rfl | hB'
    · exact ⟨S, hS, by simpa [inter_eq_left.mpr hXS.subset] using hlt⟩
    · exact ⟨B, (mem_erase.mp hB').2, hlt⟩
  · rcases mem_insert.mp hB with rfl | hB'
    · exact ⟨A, (mem_erase.mp hA').2, by simpa [inter_comm] using hlt⟩
    · exact absurd (hint' (mem_erase.mp hA').2 (mem_erase.mp hB').2) hlt.not_ge

/-- Simplification never increases the maximum set cardinality. -/
theorem card_le_of_mem_simplifyFamily {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (hm : ∀ S ∈ 𝒮, #S ≤ m) :
    ∀ S ∈ simplifyFamily t 𝒮, #S ≤ m := by
  refine simplifyFamily_induction t (P := fun ℱ ↦ ∀ S ∈ ℱ, #S ≤ m)
    (fun _ _ _ _ _ _ hℱ S hS ↦ hℱ S (mem_erase.mp hS).2) (fun ℱ S X hSℱ hXS _ hℱ T hT ↦ ?_) hm
  rcases mem_insert.mp hT with rfl | hT'
  · exact (card_lt_card hXS).le.trans (hℱ S hSℱ)
  · exact hℱ T (mem_erase.mp hT').2

/-- Simplification preserves the partial-permutation property. -/
theorem forall_isPartialPerm_simplifyFamily {n t : ℕ}
    {𝒮 : Finset (Finset (Fin n × Fin n))} (hperm : ∀ S ∈ 𝒮, S.IsPartialPerm n) :
    ∀ S ∈ simplifyFamily t 𝒮, S.IsPartialPerm n := by
  refine simplifyFamily_induction t (P := fun ℱ ↦ ∀ S ∈ ℱ, S.IsPartialPerm n)
    (fun _ _ _ _ _ _ hℱ S hS ↦ hℱ S (mem_erase.mp hS).2) (fun ℱ S X hSℱ hXS _ hℱ T hT ↦ ?_) hperm
  rcases mem_insert.mp hT with rfl | hT'
  · exact isPartialPerm_of_subset hXS.subset (hℱ S hSℱ)
  · exact hℱ T (mem_erase.mp hT').2

/-- Any nonempty simplified `t`-intersecting family contains two (not necessarily distinct)
members whose intersection has cardinality exactly `t`. -/
theorem exists_card_inter_eq_of_simplifyFamily_nonempty {α : Type*} [DecidableEq α] {t : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hne : (simplifyFamily t 𝒮).Nonempty) :
    ∃ A ∈ simplifyFamily t 𝒮, ∃ B ∈ simplifyFamily t 𝒮, #(A ∩ B) = t := by
  by_contra hnone; push Not at hnone
  have hint := isTIntersecting_simplifyFamily h𝒮
  have hge : ∀ A ∈ simplifyFamily t 𝒮, ∀ B ∈ simplifyFamily t 𝒮, t + 1 ≤ #(A ∩ B) :=
    fun A hA B hB ↦ Nat.lt_of_le_of_ne (hint hA hB) (Ne.symm (hnone A hA B hB))
  obtain ⟨S, hS⟩ := hne
  have hSpos : 1 ≤ #S := by have := hge S hS S hS; rw [inter_self] at this; omega
  obtain ⟨x, hx⟩ := card_pos.mp hSpos
  obtain ⟨T, hT, hlt⟩ := exists_card_inter_lt_of_ssubset_simplifyFamily h𝒮 hS (erase_ssubset hx)
  have hsub : S ∩ T ⊆ insert x (S.erase x ∩ T) := fun y hy ↦ by
    rcases mem_inter.mp hy with ⟨hyS, hyT⟩
    by_cases hyx : y = x
    · exact mem_insert.mpr (Or.inl hyx)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨hyx, hyS⟩, hyT⟩)
  have hcard : #(S ∩ T) ≤ #(S.erase x ∩ T) + 1 := (card_le_card hsub).trans (card_insert_le _ _)
  have := hge S hS T hT; omega

/-- Erratum witness for `\label{subsec:peeling}`: removing a proper subset `T₁ ⊂ T₂` (instead of
the proper superset `T₂`) fails to preserve `𝒰[𝒮] ⊆ 𝒰[𝒮']` on
`BooleanFunction.perfectMatchingGraphs 3`. -/
theorem simplify_remove_subset_counterexample :
    ∃ 𝒮 : Finset (Finset (Fin 3 × Fin 3)),
      (𝒮 : Set (Finset (Fin 3 × Fin 3))).IsTIntersecting 1 ∧
      (∀ S ∈ 𝒮, S.IsPartialPerm 3) ∧
      ∃ T₁ ∈ 𝒮, ∃ T₂ ∈ 𝒮, T₁ ⊂ T₂ ∧
        ¬ ((BooleanFunction.perfectMatchingGraphs 3).starUnion 𝒮 ⊆
          (BooleanFunction.perfectMatchingGraphs 3).starUnion (𝒮.erase T₁)) := by
  let T₁ : Finset (Fin 3 × Fin 3) := {(0, 0)}
  let T₂ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
  let 𝒮 : Finset (Finset (Fin 3 × Fin 3)) := {T₁, T₂}
  refine ⟨𝒮, ?_, ?_, T₁, mem_insert_self _ _, T₂, mem_insert_of_mem (mem_singleton_self _),
    by decide, ?_⟩
  · intro A hA B hB
    simp only [𝒮, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
  · intro S hS
    refine isPartialPerm_iff.mpr ⟨1, fun x hx ↦ BooleanFunction.mem_permGraph_iff.mpr ?_⟩
    simp only [𝒮, T₁, T₂, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hx <;>
      rcases hx with rfl | rfl <;> rfl
  · intro hsub
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let G := BooleanFunction.permGraph 3 σ
    have hGin : G ∈ (BooleanFunction.perfectMatchingGraphs 3).starUnion 𝒮 := by
      refine mem_starUnion.mpr ⟨BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩,
        T₁, mem_insert_self _ _, fun x hx ↦ ?_⟩
      rw [mem_singleton.mp hx]; exact BooleanFunction.mem_permGraph_iff.mpr (by decide)
    obtain ⟨_, S, hS, hSG⟩ := mem_starUnion.mp (hsub hGin)
    have hST₂ : S = T₂ := by
      have hne : T₁ ≠ T₂ := by decide
      simpa [𝒮, erase_insert (fun h ↦ hne (mem_singleton.mp h))] using hS
    have hp1G : (1, 1) ∈ G := hSG (by rw [hST₂]; exact mem_insert_of_mem (mem_singleton_self _))
    have h1 : σ 1 = 1 := BooleanFunction.mem_permGraph_iff.mp hp1G
    have h2 : σ 1 = 2 := by decide
    omega

end Simplify

/-! ### 2. Peeling Layers and Basic Properties -/

section Peeling

private noncomputable def peelTAux {α : Type*} [DecidableEq α] (t m : ℕ)
    (𝒮 : Finset (Finset α)) : ℕ → Finset (Finset α)
  | 0 => simplifyFamily t 𝒮
  | d + 1 =>
    let prev := peelTAux t m 𝒮 d
    simplifyFamily t (prev.filter fun S ↦ #S ≠ t + (m - d))

/-- Downward-peeled family `𝒯_k` starting from `𝒯_m = simplifyFamily t 𝒮`, where `m` bounds the
excess `|S| - t` of members of `𝒮`. -/
noncomputable def peelT {α : Type*} [DecidableEq α] (t m : ℕ)
    (𝒮 : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  peelTAux t m 𝒮 (m - k)

/-- The `k`-th uniform layer `𝒲_k = {S ∈ 𝒯_k | #S = t + k}` of the peeling process. -/
noncomputable def peelW {α : Type*} [DecidableEq α] (t m : ℕ)
    (𝒮 : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  (peelT t m 𝒮 k).filter fun S ↦ #S = t + k

/-- Definitional unfolding of `peelW`. -/
theorem peelW_def {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α)) (k : ℕ) :
    peelW t m 𝒮 k = (peelT t m 𝒮 k).filter fun S ↦ #S = t + k := by rfl

@[simp, grind =]
theorem mem_peelW_iff {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} {S : Finset α} :
    S ∈ peelW t m 𝒮 k ↔ S ∈ peelT t m 𝒮 k ∧ #S = t + k := by
  rw [peelW_def, mem_filter]

/-- Every member of the uniform layer `peelW t m 𝒮 k` belongs to `peelT t m 𝒮 k`. -/
theorem peelW_subset_peelT {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α))
    (k : ℕ) : peelW t m 𝒮 k ⊆ peelT t m 𝒮 k := by
  rw [peelW_def]; exact filter_subset _ _

/-- Base equation for `peelT` when `m ≤ k`: `peelT t m 𝒮 k = simplifyFamily t 𝒮`. -/
theorem peelT_of_ge {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α))
    {k : ℕ} (hk : m ≤ k) : peelT t m 𝒮 k = simplifyFamily t 𝒮 := by
  rw [peelT, Nat.sub_eq_zero_of_le hk, peelTAux]

/-- Recursive equation for `peelT` when `k < m`:
`peelT t m 𝒮 k = simplifyFamily t (peelT t m 𝒮 (k + 1) \ peelW t m 𝒮 (k + 1))`. -/
theorem peelT_of_lt {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α))
    {k : ℕ} (hk : k < m) :
    peelT t m 𝒮 k = simplifyFamily t (peelT t m 𝒮 (k + 1) \ peelW t m 𝒮 (k + 1)) := by
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  have hmd : m - (m - (k + 1)) = k + 1 := by omega
  have hsdiff :
      (peelT t m 𝒮 (k + 1)).filter (fun S ↦ #S ≠ t + (k + 1)) =
        peelT t m 𝒮 (k + 1) \ peelW t m 𝒮 (k + 1) := by
    ext S; simp only [mem_filter, Finset.mem_sdiff, mem_peelW_iff]; tauto
  rw [peelT, hsub, peelTAux, hmd, ← peelT, hsdiff]

/-- Definitional recurrence for `peelT`. -/
theorem peelT_def {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α)) (k : ℕ) :
    peelT t m 𝒮 k =
      if m ≤ k then simplifyFamily t 𝒮
      else simplifyFamily t (peelT t m 𝒮 (k + 1) \ peelW t m 𝒮 (k + 1)) := by
  by_cases hk : m ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), peelT_of_ge t m 𝒮 hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), peelT_of_lt t m 𝒮 (lt_of_not_ge hk)]

private lemma peelT_induction {α : Type*} [DecidableEq α] (t m : ℕ) (𝒮 : Finset (Finset α))
    {P : ℕ → Finset (Finset α) → Prop}
    (hbase : ∀ k, m ≤ k → P k (simplifyFamily t 𝒮))
    (hstep : ∀ k, k < m → P (k + 1) (peelT t m 𝒮 (k + 1)) →
      P k (simplifyFamily t (peelT t m 𝒮 (k + 1) \ peelW t m 𝒮 (k + 1))))
    (k : ℕ) : P k (peelT t m 𝒮 k) := by
  by_cases hkm : m ≤ k
  · rw [peelT_of_ge t m 𝒮 hkm]; exact hbase k hkm
  · have hlt : k < m := lt_of_not_ge hkm
    obtain ⟨d, hd⟩ : ∃ d, m - k = d := ⟨m - k, rfl⟩
    induction d generalizing k with
    | zero => omega
    | succ d ih =>
      rw [peelT_of_lt t m 𝒮 hlt]; refine hstep k hlt ?_
      by_cases hkm1 : m ≤ k + 1
      · rw [peelT_of_ge t m 𝒮 hkm1]; exact hbase (k + 1) hkm1
      · exact ih (k + 1) hkm1 (lt_of_not_ge hkm1) (by omega)

@[simp]
theorem peelT_empty {α : Type*} [DecidableEq α] (t m k : ℕ) :
    peelT t m (∅ : Finset (Finset α)) k = ∅ :=
  peelT_induction t m ∅ (P := fun _ ℱ ↦ ℱ = ∅) (fun _ _ ↦ simplifyFamily_empty t)
    (fun _ _ ih ↦ by simp [ih, peelW_def]) k

@[simp]
theorem peelW_empty {α : Type*} [DecidableEq α] (t m k : ℕ) :
    peelW t m (∅ : Finset (Finset α)) k = ∅ := by
  rw [peelW_def, peelT_empty, filter_empty]

/-- Every peeled family `peelT t m 𝒮 k` remains `t`-intersecting. -/
theorem isTIntersecting_peelT {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (k : ℕ) :
    ((peelT t m 𝒮 k : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t :=
  peelT_induction t m 𝒮 (P := fun _ ℱ ↦ (ℱ : Set (Finset α)).IsTIntersecting t)
    (fun _ _ ↦ isTIntersecting_simplifyFamily h𝒮)
    (fun _ _ ih ↦
      isTIntersecting_simplifyFamily (ih.mono_right (Finset.coe_subset.mpr sdiff_subset)))
    k

/-- Every layer `peelW t m 𝒮 k` remains `t`-intersecting. -/
theorem isTIntersecting_peelW {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (k : ℕ) :
    ((peelW t m 𝒮 k : Finset (Finset α)) : Set (Finset α)).IsTIntersecting t :=
  (isTIntersecting_peelT h𝒮 k).mono_right (Finset.coe_subset.mpr (peelW_subset_peelT t m 𝒮 k))

/-- Every peeled family `peelT t m 𝒮 k` is an antichain under `⊆`. -/
theorem isAntichain_peelT {α : Type*} [DecidableEq α] (t m : ℕ)
    (𝒮 : Finset (Finset α)) (k : ℕ) :
    IsAntichain (· ⊆ ·) ((peelT t m 𝒮 k : Finset (Finset α)) : Set (Finset α)) :=
  peelT_induction t m 𝒮 (P := fun _ ℱ ↦ IsAntichain (· ⊆ ·) (ℱ : Set (Finset α)))
    (fun _ _ ↦ isAntichain_simplifyFamily t 𝒮) (fun _ _ _ ↦ isAntichain_simplifyFamily t _) k

/-- No member of `peelT t m 𝒮 k` can be shrunk to a proper subset while preserving
`t`-intersection. -/
theorem exists_card_inter_lt_of_ssubset_peelT {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (k : ℕ)
    {S X : Finset α} (hS : S ∈ peelT t m 𝒮 k) (hXS : X ⊂ S) :
    ∃ T ∈ peelT t m 𝒮 k, #(X ∩ T) < t := by
  by_cases hkm : m ≤ k
  · rw [peelT_of_ge t m 𝒮 hkm] at hS ⊢
    exact exists_card_inter_lt_of_ssubset_simplifyFamily h𝒮 hS hXS
  · rw [peelT_of_lt t m 𝒮 (lt_of_not_ge hkm)] at hS ⊢
    exact exists_card_inter_lt_of_ssubset_simplifyFamily
      ((isTIntersecting_peelT h𝒮 (k + 1)).mono_right (Finset.coe_subset.mpr sdiff_subset)) hS hXS

/-- Every nonempty `peelT t m 𝒮 k` contains two members intersecting in exactly `t` elements. -/
theorem exists_card_inter_eq_of_peelT_nonempty {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (k : ℕ)
    (hne : (peelT t m 𝒮 k).Nonempty) :
    ∃ A ∈ peelT t m 𝒮 k, ∃ B ∈ peelT t m 𝒮 k, #(A ∩ B) = t := by
  by_cases hkm : m ≤ k
  · rw [peelT_of_ge t m 𝒮 hkm] at hne ⊢
    exact exists_card_inter_eq_of_simplifyFamily_nonempty h𝒮 hne
  · rw [peelT_of_lt t m 𝒮 (lt_of_not_ge hkm)] at hne ⊢
    exact exists_card_inter_eq_of_simplifyFamily_nonempty
      ((isTIntersecting_peelT h𝒮 (k + 1)).mono_right (Finset.coe_subset.mpr sdiff_subset)) hne

/-- Property (a) of peeling (`𝒯_k` bound): every set in `peelT t m 𝒮 k` has cardinality at most
`t + k` whenever `k ≤ m` and `∀ S ∈ 𝒮, #S ≤ t + m`. -/
theorem card_le_of_mem_peelT {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) :
    ∀ S ∈ peelT t m 𝒮 k, #S ≤ t + k := by
  refine peelT_induction t m 𝒮 (P := fun j' ℱ ↦ j' ≤ m → ∀ T ∈ ℱ, #T ≤ t + j')
    (fun j' hj'1 hj'2 T hT ↦ ?_) (fun j' _ ih hj' T hT ↦ ?_) k hk
  · have : j' = m := le_antisymm hj'2 hj'1; subst this
    exact card_le_of_mem_simplifyFamily hm T hT
  · refine card_le_of_mem_simplifyFamily (fun U hU ↦ ?_) T hT
    obtain ⟨hU1, hU2⟩ := mem_sdiff.mp hU
    have hle := ih (by omega) U hU1
    have hne : #U ≠ t + (j' + 1) := fun heq ↦ hU2 (mem_peelW_iff.mpr ⟨hU1, heq⟩)
    omega

/-- Every member of `peelT t m 𝒮 k` has cardinality at least `t`. -/
theorem le_card_of_mem_peelT {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    {S : Finset α} (hS : S ∈ peelT t m 𝒮 k) : t ≤ #S := by
  simpa using isTIntersecting_peelT h𝒮 k hS hS

/-- Property (a) of peeling (`𝒲_k` size): every set in `peelW t m 𝒮 k` has cardinality `t + k`. -/
theorem card_mem_peelW {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} {S : Finset α} (hS : S ∈ peelW t m 𝒮 k) : #S = t + k :=
  (mem_peelW_iff.mp hS).2

/-- At level `k = 0`, every set in `peelT t m 𝒮 0` has size `t`, so
`peelW t m 𝒮 0 = peelT t m 𝒮 0`. -/
theorem peelW_zero {α : Type*} [DecidableEq α] {t m : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t) (hm : ∀ S ∈ 𝒮, #S ≤ t + m) :
    peelW t m 𝒮 0 = peelT t m 𝒮 0 := by
  ext S; simp only [mem_peelW_iff, add_zero, and_iff_left_iff_imp]; intro hS
  exact le_antisymm (card_le_of_mem_peelT hm (Nat.zero_le m) S hS) (le_card_of_mem_peelT h𝒮 hS)

/-- Every peeled family `peelT t m 𝒮 k` preserves `IsPartialPerm n`. -/
theorem forall_isPartialPerm_peelT {n t m : ℕ} {𝒮 : Finset (Finset (Fin n × Fin n))}
    (hperm : ∀ S ∈ 𝒮, S.IsPartialPerm n) (k : ℕ) :
    ∀ S ∈ peelT t m 𝒮 k, S.IsPartialPerm n :=
  peelT_induction t m 𝒮 (P := fun _ ℱ ↦ ∀ S ∈ ℱ, S.IsPartialPerm n)
    (fun _ _ ↦ forall_isPartialPerm_simplifyFamily hperm)
    (fun _ _ ih ↦ forall_isPartialPerm_simplifyFamily fun S hS ↦ ih S (mem_sdiff.mp hS).1) k

/-- Every peeled layer `peelW t m 𝒮 k` preserves `IsPartialPerm n`. -/
theorem forall_isPartialPerm_peelW {n t m : ℕ} {𝒮 : Finset (Finset (Fin n × Fin n))}
    (hperm : ∀ S ∈ 𝒮, S.IsPartialPerm n) (k : ℕ) :
    ∀ S ∈ peelW t m 𝒮 k, S.IsPartialPerm n :=
  fun S hS ↦ forall_isPartialPerm_peelT hperm k S (peelW_subset_peelT t m 𝒮 k hS)

/-- Property (b) of peeling (repaired inclusion, `k < m` form):
`𝒰.starUnion (peelT t m 𝒮 (k + 1)) ⊆
  𝒰.starUnion (peelT t m 𝒮 k) ∪ 𝒰.starUnion (peelW t m 𝒮 (k + 1))`. -/
theorem starUnion_peelT_subset_union_of_lt {α : Type*} [DecidableEq α] {t m k : ℕ}
    (hk : k < m) (𝒰 𝒮 : Finset (Finset α)) :
    𝒰.starUnion (peelT t m 𝒮 (k + 1)) ⊆
      𝒰.starUnion (peelT t m 𝒮 k) ∪ 𝒰.starUnion (peelW t m 𝒮 (k + 1)) := by
  intro A hA
  obtain ⟨hA𝒰, S, hS, hSA⟩ := mem_starUnion.mp hA
  by_cases hSW : S ∈ peelW t m 𝒮 (k + 1)
  · exact mem_union_right _ (mem_starUnion.mpr ⟨hA𝒰, S, hSW, hSA⟩)
  · refine mem_union_left _ ?_
    rw [peelT_of_lt t m 𝒮 hk]
    exact starUnion_subset_starUnion_simplifyFamily 𝒰 _
      (mem_starUnion.mpr ⟨hA𝒰, S, mem_sdiff.mpr ⟨hS, hSW⟩, hSA⟩)

/-- Property (b) of peeling (repaired inclusion, `1 ≤ k ≤ m` form):
`𝒰.starUnion (peelT t m 𝒮 k) ⊆ 𝒰.starUnion (peelT t m 𝒮 (k - 1)) ∪ 𝒰.starUnion (peelW t m 𝒮 k)`.
-/
theorem starUnion_peelT_subset_union {α : Type*} [DecidableEq α] {t m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (𝒰 𝒮 : Finset (Finset α)) :
    𝒰.starUnion (peelT t m 𝒮 k) ⊆
      𝒰.starUnion (peelT t m 𝒮 (k - 1)) ∪ 𝒰.starUnion (peelW t m 𝒮 k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simpa using starUnion_peelT_subset_union_of_lt (by omega : k' < m) 𝒰 𝒮

/-- Iterated peeling decomposition down to layer `k ≤ m`:
`𝒰.starUnion 𝒮 ⊆
  𝒰.starUnion (peelT t m 𝒮 k) ∪ (Ioc k m).biUnion (fun j ↦ 𝒰.starUnion (peelW t m 𝒮 j))`. -/
theorem starUnion_subset_starUnion_peelT_union_biUnion {α : Type*} [DecidableEq α] {t m k : ℕ}
    (hk : k ≤ m) (𝒰 𝒮 : Finset (Finset α)) :
    𝒰.starUnion 𝒮 ⊆
      𝒰.starUnion (peelT t m 𝒮 k) ∪
        (Finset.Ioc k m).biUnion (fun j ↦ 𝒰.starUnion (peelW t m 𝒮 j)) := by
  obtain ⟨d, hd⟩ : ∃ d, m - k = d := ⟨m - k, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkm : k = m := by omega
    rw [hkm, peelT_of_ge t m 𝒮 le_rfl, Ioc_self, biUnion_empty, union_empty]
    exact starUnion_subset_starUnion_simplifyFamily 𝒰 𝒮
  | succ d ih =>
    have hlt : k < m := by omega
    have h1 := ih (by omega : k + 1 ≤ m) (by omega : m - (k + 1) = d)
    have h2 := starUnion_peelT_subset_union_of_lt (t := t) hlt 𝒰 𝒮
    intro A hA
    rcases mem_union.mp (h1 hA) with hT | hW
    · rcases mem_union.mp (h2 hT) with hTk | hWk1
      · exact mem_union_left _ hTk
      · exact mem_union_right _ (mem_biUnion.mpr ⟨k + 1, mem_Ioc.mpr ⟨by omega, hlt⟩, hWk1⟩)
    · obtain ⟨j, hj, hAj⟩ := mem_biUnion.mp hW
      exact mem_union_right _
        (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hj).1; omega, (mem_Ioc.mp hj).2⟩,
          hAj⟩)

/-- Full peeling decomposition down to layer `0`:
`𝒰.starUnion 𝒮 ⊆ (range (m + 1)).biUnion (fun j ↦ 𝒰.starUnion (peelW t m 𝒮 j))`. -/
theorem starUnion_subset_biUnion_peelW {α : Type*} [DecidableEq α] {t m : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (𝒰 : Finset (Finset α)) :
    𝒰.starUnion 𝒮 ⊆ (Finset.range (m + 1)).biUnion (fun j ↦ 𝒰.starUnion (peelW t m 𝒮 j)) := by
  have hdec := starUnion_subset_starUnion_peelT_union_biUnion (t := t) (Nat.zero_le m) 𝒰 𝒮
  rw [← peelW_zero h𝒮 hm] at hdec
  intro A hA
  rcases mem_union.mp (hdec hA) with h0 | hrest
  · exact mem_biUnion.mpr ⟨0, mem_range.mpr (Nat.succ_pos m), h0⟩
  · obtain ⟨j, hj, hAj⟩ := mem_biUnion.mp hrest
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hj).2), hAj⟩

private lemma ssubset_pair_cases {α : Type*} [DecidableEq α] {a b : α} {Z : Finset α}
    (hZ : Z ⊂ {a, b}) : Z ⊆ {a} ∨ Z = {b} := by
  by_cases hb : b ∈ Z
  · have ha : a ∉ Z := fun haZ ↦ hZ.ne (Subset.antisymm hZ.subset fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx1 <;> [exact haZ; exact mem_singleton.mp hx1 ▸ hb])
    exact Or.inr (Subset.antisymm (fun x hx ↦ by
      rcases mem_insert.mp (hZ.subset hx) with rfl | hx1 <;> [exact absurd hx ha; exact hx1])
      (singleton_subset_iff.mpr hb))
  · exact Or.inl fun x hx ↦ by
      rcases mem_insert.mp (hZ.subset hx) with rfl | hx1
      · exact mem_singleton_self _
      · exact absurd (mem_singleton.mp hx1 ▸ hx) hb

private lemma inter_singleton_empty_of_notMem {α : Type*} [DecidableEq α] {Z T : Finset α}
    {p : α} (hZ : Z ⊆ {p}) (hp : p ∉ T) : Z ∩ T = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by
    rw [mem_singleton.mp (hZ (mem_inter.mp hx).1)] at hx; exact absurd (mem_inter.mp hx).2 hp

private lemma inter_pair_empty_of_notMem {α : Type*} [DecidableEq α] {Z : Finset α}
    {p0 q : α} (hZp0 : p0 ∉ Z) (hq : q ∉ Z) : Z ∩ {p0, q} = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by
    obtain ⟨hxZ, hxB⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxB with h | h
    · exact hZp0 (h ▸ hxZ)
    · exact hq (mem_singleton.mp h ▸ hxZ)

/-- Erratum witness for `\label{prop:peeling_properties}` (b): literal equality
`ℱ[𝒯_k] = ℱ[𝒯_{k-1}] ∪ ℱ[𝒲_k]` fails on `BooleanFunction.perfectMatchingGraphs 4` with
`t = 1`, `m = 2`, `k = 2`. -/
theorem peeling_starUnion_eq_counterexample :
    ∃ 𝒮 : Finset (Finset (Fin 4 × Fin 4)),
      (𝒮 : Set (Finset (Fin 4 × Fin 4))).IsTIntersecting 1 ∧
      (∀ S ∈ 𝒮, S.IsPartialPerm 4 ∧ #S ≤ 1 + 2) ∧
      (BooleanFunction.perfectMatchingGraphs 4).starUnion (peelT 1 2 𝒮 2) ≠
        (BooleanFunction.perfectMatchingGraphs 4).starUnion (peelT 1 2 𝒮 1) ∪
          (BooleanFunction.perfectMatchingGraphs 4).starUnion (peelW 1 2 𝒮 2) := by
  let p0 : Fin 4 × Fin 4 := (0, 0); let p1 : Fin 4 × Fin 4 := (1, 1)
  let p2 : Fin 4 × Fin 4 := (2, 2); let p3 : Fin 4 × Fin 4 := (3, 3)
  let B : Finset (Fin 4 × Fin 4) := {p0, p1}; let X : Finset (Fin 4 × Fin 4) := {p0, p2}
  let Y : Finset (Fin 4 × Fin 4) := {p0, p3}; let A₁ : Finset (Fin 4 × Fin 4) := {p1, p2, p3}
  let 𝒮 : Finset (Finset (Fin 4 × Fin 4)) := {B, X, Y, A₁}
  have h𝒮_int : (𝒮 : Set (Finset (Fin 4 × Fin 4))).IsTIntersecting 1 := by
    intro A hA B' hB'; simp only [𝒮, mem_coe, mem_insert, mem_singleton] at hA hB'
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB' with rfl | rfl | rfl | rfl <;> decide
  have h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm 4 ∧ #S ≤ 1 + 2 := by
    intro S hS; simp only [𝒮, mem_insert, mem_singleton] at hS
    refine ⟨isPartialPerm_iff.mpr ⟨1, fun x hx ↦ BooleanFunction.mem_permGraph_iff.mpr ?_⟩, ?_⟩
    · rcases hS with rfl | rfl | rfl | rfl <;>
        simp only [B, X, Y, A₁, mem_insert, mem_singleton] at hx <;>
        rcases hx with rfl | rfl | rfl <;> rfl
    · rcases hS with rfl | rfl | rfl | rfl <;> decide
  have hNoShrink : ∀ S ∈ 𝒮, ∀ Z ⊂ S,
      ¬ ((insert Z (𝒮.erase S) : Finset (Finset (Fin 4 × Fin 4))) :
        Set (Finset (Fin 4 × Fin 4))).IsTIntersecting 1 := by
    intro S hS Z hZS hint
    have hint1 : ∃ T ∈ 𝒮.erase S, Z ∩ T = ∅ := by
      simp only [𝒮, mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · rcases ssubset_pair_cases hZS with hZ0 | rfl
        · exact ⟨A₁, by decide, inter_singleton_empty_of_notMem hZ0 (by decide)⟩
        · exact ⟨X, by decide, by decide⟩
      · rcases ssubset_pair_cases hZS with hZ0 | rfl
        · exact ⟨A₁, by decide, inter_singleton_empty_of_notMem hZ0 (by decide)⟩
        · exact ⟨B, by decide, by decide⟩
      · rcases ssubset_pair_cases hZS with hZ0 | rfl
        · exact ⟨A₁, by decide, inter_singleton_empty_of_notMem hZ0 (by decide)⟩
        · exact ⟨B, by decide, by decide⟩
      · have hp0Z : p0 ∉ Z := fun h ↦ absurd (hZS.subset h) (by decide)
        by_cases hp1 : p1 ∉ Z; · exact ⟨B, by decide, inter_pair_empty_of_notMem hp0Z hp1⟩
        by_cases hp2 : p2 ∉ Z; · exact ⟨X, by decide, inter_pair_empty_of_notMem hp0Z hp2⟩
        have hp3 : p3 ∉ Z := fun h3 ↦ hZS.ne (Subset.antisymm hZS.subset fun x hx ↦ by
          simp only [A₁, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> tauto)
        exact ⟨Y, by decide, inter_pair_empty_of_notMem hp0Z hp3⟩
    obtain ⟨T, hT, hEmpty⟩ := hint1
    have h1 := hint (mem_insert_self Z _) (mem_insert_of_mem hT)
    rw [hEmpty, card_empty] at h1; omega
  have h𝒮_simp : simplifyFamily 1 𝒮 = 𝒮 := by
    refine simplifyFamily_eq_self (fun U hU V hV hne hsub ↦ ?_) hNoShrink
    simp only [𝒮, mem_coe, mem_insert, mem_singleton] at hU hV
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd hsub (by decide)
  have hT2 : peelT 1 2 𝒮 2 = 𝒮 := by rw [peelT_of_ge 1 2 𝒮 le_rfl, h𝒮_simp]
  have hW2 : peelW 1 2 𝒮 2 = {A₁} := by rw [peelW_def, hT2]; decide
  let 𝒮₀ : Finset (Finset (Fin 4 × Fin 4)) := {B, X, Y}
  have hDiff : peelT 1 2 𝒮 2 \ peelW 1 2 𝒮 2 = 𝒮₀ := by rw [hT2, hW2]; decide
  have hT1_sub : simplifyFamily 1 𝒮₀ = {{p0}} := by
    let P : Finset (Finset (Fin 4 × Fin 4)) → Prop :=
      fun ℱ ↦ ({p0} ∈ ℱ ∧ ∀ A ∈ ℱ, {p0} ⊆ A) ∨ ℱ = 𝒮₀
    have hP : P (simplifyFamily 1 𝒮₀) := by
      refine simplifyFamily_induction 1 (P := P) ?_ ?_ (Or.inr rfl)
      · rintro ℱ T₁ T₂ hT₁ hT₂ hsub (⟨hp0, hsubAll⟩ | rfl)
        · have hne : {p0} ≠ T₂ := fun heq ↦ by
            have := card_lt_card hsub; have := card_le_card (hsubAll T₁ hT₁); subst heq; omega
          exact Or.inl ⟨mem_erase.mpr ⟨hne, hp0⟩, fun A hA ↦ hsubAll A (mem_erase.mp hA).2⟩
        · exact absurd ⟨T₁, hT₁, T₂, hT₂, hsub⟩ (by decide : ¬ ∃ T₁ ∈ 𝒮₀, ∃ T₂ ∈ 𝒮₀, T₁ ⊂ T₂)
      · rintro ℱ S Z hS hZS hint (⟨hp0, hsubAll⟩ | rfl)
        · have hSne : {p0} ≠ S := by
            rintro rfl
            have hZe : Z = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hZS.ne (Subset.antisymm
              hZS.subset (singleton_subset_iff.mpr (mem_singleton.mp (hZS.subset hx) ▸ hx)))
            have h1 := hint (mem_insert_self Z _) (mem_insert_self Z _)
            rw [hZe, inter_self, card_empty] at h1; omega
          have hp0' : {p0} ∈ ℱ.erase S := mem_erase.mpr ⟨hSne, hp0⟩
          have hZp0 : {p0} ⊆ Z := by
            have h1 := hint (mem_insert_self Z _) (mem_insert_of_mem hp0')
            by_contra hnot
            have hemp : Z ∩ {p0} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              rw [mem_singleton.mp (mem_inter.mp hx).2] at hx
              exact hnot (singleton_subset_iff.mpr (mem_inter.mp hx).1)
            rw [hemp, card_empty] at h1; omega
          refine Or.inl ⟨mem_insert_of_mem hp0', fun A hA ↦ ?_⟩
          rcases mem_insert.mp hA with rfl | hA'
          · exact hZp0
          · exact hsubAll A (mem_erase.mp hA').2
        · have hZp0 : p0 ∈ Z := by
            by_contra hp0Z
            have hpair : ∃ q T, S = {p0, q} ∧ T ∈ 𝒮₀.erase S ∧ q ∉ T := by
              simp only [𝒮₀, mem_insert, mem_singleton] at hS
              rcases hS with rfl | rfl | rfl <;>
                first | exact ⟨p1, X, rfl, by decide, by decide⟩
                      | exact ⟨p2, B, rfl, by decide, by decide⟩
                      | exact ⟨p3, B, rfl, by decide, by decide⟩
            obtain ⟨q, T, rfl, hT, hqT⟩ := hpair
            have hemp : Z ∩ T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              rcases mem_insert.mp (hZS.subset (mem_inter.mp hx).1) with h | h1
              · exact hp0Z (h ▸ (mem_inter.mp hx).1)
              · rw [mem_singleton.mp h1] at hx; exact hqT (mem_inter.mp hx).2
            have h1 := hint (mem_insert_self Z _) (mem_insert_of_mem hT)
            rw [hemp, card_empty] at h1; omega
          have hZcard : #Z ≤ 1 := by
            have hS2 : #S = 2 := by
              simp only [𝒮₀, mem_insert, mem_singleton] at hS
              rcases hS with rfl | rfl | rfl <;> decide
            have := card_lt_card hZS; omega
          have hZeq : Z = {p0} := Subset.antisymm (fun x hx ↦ by
            by_contra hx0
            have h2 : 2 ≤ #({p0, x} : Finset (Fin 4 × Fin 4)) := by
              rw [card_pair (fun h ↦ hx0 (mem_singleton.mpr h.symm))]
            have := card_le_card (insert_subset_iff.mpr ⟨hZp0, singleton_subset_iff.mpr hx⟩)
            omega) (singleton_subset_iff.mpr hZp0)
          subst hZeq; refine Or.inl ⟨mem_insert_self _ _, fun A hA ↦ ?_⟩
          rcases mem_insert.mp hA with rfl | hA'; · exact Subset.rfl
          have hA0 : A ∈ 𝒮₀ := (mem_erase.mp hA').2
          simp only [𝒮₀, mem_insert, mem_singleton] at hA0
          rcases hA0 with rfl | rfl | rfl <;> decide
    rcases hP with ⟨hp0, hsubAll⟩ | heq
    · ext A; rw [mem_singleton]; refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ hp0⟩
      by_contra hne; exact isAntichain_simplifyFamily 1 𝒮₀ hp0 hA (Ne.symm hne) (hsubAll A hA)
    · exfalso
      have h𝒮₀_int : (𝒮₀ : Set (Finset (Fin 4 × Fin 4))).IsTIntersecting 1 := by
        intro U hU V hV; simp only [𝒮₀, mem_coe, mem_insert, mem_singleton] at hU hV
        rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> decide
      obtain ⟨T, hT, hlt⟩ := exists_card_inter_lt_of_ssubset_simplifyFamily h𝒮₀_int
        (by rw [heq]; exact mem_insert_self _ _ : B ∈ simplifyFamily 1 𝒮₀) (by decide : {p0} ⊂ B)
      rw [heq] at hT; simp only [𝒮₀, mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> exact absurd hlt (by decide)
  have hT1 : peelT 1 2 𝒮 1 = {{p0}} := by
    rw [peelT_of_lt 1 2 𝒮 (by omega : 1 < 2), hDiff, hT1_sub]
  refine ⟨𝒮, h𝒮_int, h𝒮_perm, fun heq ↦ ?_⟩
  let π : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
  let G := BooleanFunction.permGraph 4 π
  have hGRHS : G ∈ (BooleanFunction.perfectMatchingGraphs 4).starUnion (peelT 1 2 𝒮 1) ∪
      (BooleanFunction.perfectMatchingGraphs 4).starUnion (peelW 1 2 𝒮 2) := by
    refine mem_union_left _ (mem_starUnion.mpr
      ⟨BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨π, rfl⟩, {p0}, ?_, fun x hx ↦ ?_⟩)
    · rw [hT1]; exact mem_singleton_self _
    · rw [mem_singleton.mp hx]; exact BooleanFunction.mem_permGraph_iff.mpr (by decide)
  rw [← heq] at hGRHS
  obtain ⟨_, S, hS, hSG⟩ := mem_starUnion.mp hGRHS
  rw [hT2] at hS
  have hnot : p1 ∉ G ∧ p2 ∉ G ∧ p3 ∉ G := by
    refine ⟨?_, ?_, ?_⟩ <;> exact fun h ↦
      absurd (BooleanFunction.mem_permGraph_iff.mp h) (by decide)
  simp only [𝒮, mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl <;> first
    | exact hnot.1 (hSG (by decide)) | exact hnot.2.1 (hSG (by decide))
    | exact hnot.2.2 (hSG (by decide))

private lemma choose_add_le_succ_pow (d k : ℕ) : (d + k).choose d ≤ (k + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (d + 1 + k).choose (d + 1) * (d + 1) = (d + k).choose d * (d + k + 1) := by
      have ha := Nat.add_one_mul_choose_eq (d + k) d
      rw [show d + 1 + k = d + k + 1 by ring, ← ha, mul_comm]
    have h2 : d + k + 1 ≤ (k + 1) * (d + 1) := by nlinarith
    have hmul := calc (d + 1 + k).choose (d + 1) * (d + 1)
        = (d + k).choose d * (d + k + 1) := h1
      _ ≤ (k + 1) ^ d * ((k + 1) * (d + 1)) := Nat.mul_le_mul ih h2
      _ = (k + 1) ^ (d + 1) * (d + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos d)

/-- Property (c) of peeling (repaired base `k + 1`): no link of `peelT t m 𝒮 k` can contain a
subfamily of cardinality `> 1` that is `r`-spread for any `r > k + 1`. -/
theorem not_isRSpread_linkAt_peelT {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m)
    {X : Finset α} {𝒴 : Finset (Finset α)}
    (h𝒴sub : 𝒴 ⊆ (peelT t m 𝒮 k).linkAt X) (h𝒴card : 1 < #𝒴)
    {r : ℝ} (h𝒴sp : 𝒴.IsRSpread r) : r ≤ (k + 1 : ℝ) := by
  by_contra hr_gt; push Not at hr_gt
  have h1lt : 1 < #((peelT t m 𝒮 k).linkAt X) := h𝒴card.trans_le (card_le_card h𝒴sub)
  obtain ⟨P₀, hP₀⟩ := card_pos.mp (lt_trans Nat.zero_lt_one h1lt)
  have hS₀ : P₀ ∪ X ∈ peelT t m 𝒮 k := (mem_linkAt.mp hP₀).2
  have hssub : X ⊂ P₀ ∪ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun hEq ↦ ?_⟩
    have hstar_sub : (peelT t m 𝒮 k).starAt X ⊆ {X} := fun T hT ↦ by
      obtain ⟨hTmem, hXT⟩ := mem_starAt.mp hT; by_contra hTne
      exact isAntichain_peelT t m 𝒮 k (hEq ▸ hS₀) hTmem (Ne.symm (mem_singleton.not.mp hTne)) hXT
    have hle1 := (card_linkAt (peelT t m 𝒮 k) X).symm ▸
      ((card_le_card hstar_sub).trans_eq (card_singleton X))
    omega
  obtain ⟨T, hT, hXTlt⟩ := exists_card_inter_lt_of_ssubset_peelT h𝒮 k hS₀ hssub
  set z : ℕ := #(X ∩ T); set d : ℕ := t - z
  have hD_card : #(T \ X) ≤ d + k := by
    have hTle := card_le_of_mem_peelT hm hk T hT
    have hcs : #(T \ X) = #T - #(X ∩ T) := card_sdiff
    omega
  have hcover : 𝒴 ⊆ ((T \ X).powersetCard d).biUnion fun U ↦ 𝒴.starAt U := by
    intro R hR; obtain ⟨hdisj, hRX⟩ := mem_linkAt.mp (h𝒴sub hR)
    have hInt := isTIntersecting_peelT h𝒮 k hRX hT
    have hSplit : (R ∪ X) ∩ T = R ∩ (T \ X) ∪ (X ∩ T) := by
      ext y; simp only [mem_inter, mem_union, Finset.mem_sdiff]; constructor
      · rintro ⟨hyR | hyX, hyT⟩
        · exact Or.inl ⟨hyR, hyT, fun hyX ↦ disjoint_left.mp hdisj hyR hyX⟩
        · exact Or.inr ⟨hyX, hyT⟩
      · rintro (⟨hyR, hyT, _⟩ | ⟨hyX, hyT⟩) <;> [exact ⟨Or.inl hyR, hyT⟩; exact ⟨Or.inr hyX, hyT⟩]
    have hDisjInter : Disjoint (R ∩ (T \ X)) (X ∩ T) := disjoint_left.mpr fun _ hy1 hy2 ↦
      (Finset.mem_sdiff.mp (mem_inter.mp hy1).2).2 (mem_inter.mp hy2).1
    have hRge : d ≤ #(R ∩ (T \ X)) := by
      rw [hSplit, card_union_of_disjoint hDisjInter] at hInt; omega
    obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hRge
    exact mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨hUsub.trans inter_subset_right, hUcard⟩,
      mem_starAt.mpr ⟨hR, hUsub.trans inter_subset_left⟩⟩
  have hcard_sum : (#𝒴 : ℝ) ≤ ((#(T \ X)).choose d : ℝ) * r⁻¹ ^ d * (#𝒴 : ℝ) :=
    calc (#𝒴 : ℝ)
        ≤ ((∑ U ∈ (T \ X).powersetCard d, #(𝒴.starAt U) : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ = ∑ U ∈ (T \ X).powersetCard d, (#(𝒴.starAt U) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _U ∈ (T \ X).powersetCard d, r⁻¹ ^ d * (#𝒴 : ℝ) :=
          sum_le_sum fun U hU ↦ by simpa [(mem_powersetCard.mp hU).2] using h𝒴sp.2.2 U
      _ = ((#(T \ X)).choose d : ℝ) * r⁻¹ ^ d * (#𝒴 : ℝ) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring
  have h𝒴_pos : (0 : ℝ) < (#𝒴 : ℝ) := by exact_mod_cast (by omega : 0 < #𝒴)
  have h1_le : 1 ≤ ((#(T \ X)).choose d : ℝ) * r⁻¹ ^ d := by
    nlinarith [mul_le_mul_of_nonneg_right hcard_sum (inv_nonneg.mpr h𝒴_pos.le)]
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  have hpow_le : r ^ d ≤ ((#(T \ X)).choose d : ℝ) := by
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hr_pos d)] at h1_le; exact h1_le
  have hpow_lt : (k + 1 : ℝ) ^ d < r ^ d := pow_lt_pow_left₀ hr_gt (by positivity) (by omega)
  have hch_le : ((#(T \ X)).choose d : ℝ) ≤ (k + 1 : ℝ) ^ d := by
    exact_mod_cast (Nat.choose_le_choose d hD_card).trans (choose_add_le_succ_pow d k)
  linarith

private lemma linkAt_mono {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜 ⊆ ℬ) (X : Finset α) : 𝒜.linkAt X ⊆ ℬ.linkAt X :=
  fun _ hP ↦ let ⟨hdisj, hPX⟩ := mem_linkAt.mp hP; mem_linkAt.mpr ⟨hdisj, h hPX⟩

/-- Property (d) of peeling (repaired base `k + 1`, link form):
`#((peelW t m 𝒮 k).linkAt X) ≤ (k + 1) ^ (t + k - #X)`. -/
theorem card_linkAt_peelW_le {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) (X : Finset α) :
    #((peelW t m 𝒮 k).linkAt X) ≤ (k + 1) ^ (t + k - #X) := by
  by_contra hlt; push Not at hlt; rw [card_linkAt] at hlt
  have hXne : ((peelW t m 𝒮 k).starAt X).Nonempty :=
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  by_cases hXge : t + k ≤ #X
  · have hsub : (peelW t m 𝒮 k).starAt X ⊆ {X} := fun S hS ↦ by
      obtain ⟨hSW, hXS⟩ := mem_starAt.mp hS
      exact mem_singleton.mpr
        (eq_of_subset_of_card_le hXS ((card_mem_peelW hSW).le.trans hXge)).symm
    have h1 := (card_le_card hsub).trans_eq (card_singleton X)
    rw [show t + k - #X = 0 by omega, pow_zero] at hlt; omega
  · set d : ℕ := t + k - #X; set N : ℕ := #((peelW t m 𝒮 k).starAt X)
    have hN_gt : ((k + 1 : ℝ) ^ d) < (N : ℝ) := by exact_mod_cast hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hlt
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    let β : ℝ := (N : ℝ) ^ (1 / (d : ℝ))
    have hβ_pow : β ^ d = (N : ℝ) := by
      dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel hd_pos_real.ne', Real.rpow_one]
    have hkp1_lt_β : (k + 1 : ℝ) < β := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ β) hle d; linarith
    let r : ℝ := ((k + 1 : ℝ) + β) / 2
    have hr_gt : (k + 1 : ℝ) < r := by dsimp [r]; linarith
    have hr_lt : r < β := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
    have hr_pow : r ^ d < (N : ℝ) :=
      (pow_lt_pow_left₀ hr_lt hr_pos.le (by omega : d ≠ 0)).trans_eq hβ_pow
    obtain ⟨Y, hXY, _, hYsp, hYheavy, hYne⟩ := exists_superset_linkAt_isRSpread hr_pos hXne
    obtain ⟨S, hSY⟩ := hYne; obtain ⟨hSW, hYS⟩ := mem_starAt.mp hSY
    have hY_le : #Y ≤ t + k := (card_le_card hYS).trans_eq (card_mem_peelW hSW)
    have hYX_le : #Y - #X ≤ d := by have := card_le_card hXY; omega
    have hYcard_gt : (1 : ℝ) < (#((peelW t m 𝒮 k).linkAt Y) : ℝ) := by
      rw [card_linkAt]
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1_le : (1 : ℝ) ≤ r ^ (d - (#Y - #X)) := one_le_pow₀ (le_trans hk1_ge hr_gt.le)
      have hpow_eq : r⁻¹ ^ (#Y - #X) * r ^ d = r ^ (d - (#Y - #X)) := by
        rw [inv_pow, show r ^ d = r ^ (#Y - #X) * r ^ (d - (#Y - #X)) by
          rw [← pow_add, Nat.add_sub_cancel' hYX_le]]
        have hpow_ne : r ^ (#Y - #X) ≠ 0 := (pow_pos hr_pos _).ne'; field_simp
      calc (1 : ℝ) ≤ r ^ (d - (#Y - #X)) := h1_le
        _ = r⁻¹ ^ (#Y - #X) * r ^ d := hpow_eq.symm
        _ < r⁻¹ ^ (#Y - #X) * (N : ℝ) :=
            mul_lt_mul_of_pos_left hr_pow (pow_pos (inv_pos.mpr hr_pos) _)
        _ ≤ (#((peelW t m 𝒮 k).starAt Y) : ℝ) := hYheavy
    linarith [not_isRSpread_linkAt_peelT h𝒮 hm hk (linkAt_mono (peelW_subset_peelT t m 𝒮 k) Y)
      (by exact_mod_cast hYcard_gt) hYsp]

/-- Property (d) of peeling (repaired base `k + 1`, star form):
`#((peelW t m 𝒮 k).starAt X) ≤ (k + 1) ^ (t + k - #X)`. -/
theorem card_starAt_peelW_le {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) (X : Finset α) :
    #((peelW t m 𝒮 k).starAt X) ≤ (k + 1) ^ (t + k - #X) := by
  rw [← card_linkAt]; exact card_linkAt_peelW_le h𝒮 hm hk X

private def diagBall (n m : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image fun i ↦ (i, i)

private lemma card_diagBall {n m : ℕ} (hm : m ≤ n) : (diagBall n m).card = m := by
  rw [diagBall, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hImg :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = Finset.range m := by
    ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  have hinj : Set.InjOn Fin.val
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  rw [← card_image_of_injOn hinj, hImg, card_range]

private lemma isPartialPerm_diagBall (n m : ℕ) : (diagBall n m).IsPartialPerm n := by
  refine isPartialPerm_iff.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [diagBall, mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
  exact BooleanFunction.mem_permGraph_iff.mpr rfl

private lemma peelW_diagSlices_eq {n t : ℕ} (ht : 1 ≤ t) (htn : t + 2 ≤ n) :
    let D := diagBall n (t + 2)
    let 𝒮 := D.powersetCard (t + 1)
    (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t ∧
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + 1) ∧
      peelT t 1 𝒮 1 = 𝒮 ∧ peelW t 1 𝒮 1 = 𝒮 := by
  intro D 𝒮
  have hD_card : #D = t + 2 := card_diagBall htn
  have hD_pp : D.IsPartialPerm n := isPartialPerm_diagBall n (t + 2)
  have h𝒮_int : (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t := by
    intro A hA B hB
    have hA_c := (mem_powersetCard.mp hA).2; have hB_c := (mem_powersetCard.mp hB).2
    have hu : #(A ∪ B) ≤ t + 2 :=
      (card_le_card (union_subset (mem_powersetCard.mp hA).1
        (mem_powersetCard.mp hB).1)).trans_eq hD_card
    have hid := card_inter_add_card_union A B; omega
  have h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + 1 := fun S hS ↦
    let ⟨hSD, hSc⟩ := mem_powersetCard.mp hS; ⟨isPartialPerm_of_subset hSD hD_pp, hSc.le⟩
  have h𝒮_simp : simplifyFamily t 𝒮 = 𝒮 := by
    refine simplifyFamily_eq_self (fun A hA B hB hne hsub ↦ hne (eq_of_subset_of_card_le hsub
      (by have := (mem_powersetCard.mp hA).2; have := (mem_powersetCard.mp hB).2; omega))) ?_
    intro S hS Z hZS hint
    obtain ⟨hSD, hSc⟩ := mem_powersetCard.mp hS
    by_cases hZlt : #Z < t
    · have hZZ := hint (mem_insert_self Z _) (mem_insert_self Z _); rw [inter_self] at hZZ; omega
    · have hZltS := card_lt_card hZS
      obtain ⟨x, hxZ⟩ := card_pos.mp (by omega : 0 < #Z)
      have hxS : x ∈ S := hZS.subset hxZ
      let T := D.erase x
      have hTmem : T ∈ 𝒮 := mem_powersetCard.mpr
        ⟨erase_subset _ _, by rw [card_erase_of_mem (hSD hxS), hD_card]; omega⟩
      have hTne : T ≠ S := by rintro rfl; exact notMem_erase x D hxS
      have hsub : Z ∩ T ⊆ Z.erase x := fun y hy ↦ mem_erase.mpr
        ⟨by rintro rfl; exact notMem_erase y D (mem_inter.mp hy).2, (mem_inter.mp hy).1⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hxZ] at hle
      have hge := hint (mem_insert_self Z _) (mem_insert_of_mem (mem_erase.mpr ⟨hTne, hTmem⟩))
      omega
  have hT1 : peelT t 1 𝒮 1 = 𝒮 := by rw [peelT_of_ge t 1 𝒮 le_rfl, h𝒮_simp]
  have hW1 : peelW t 1 𝒮 1 = 𝒮 := by
    rw [peelW_def, hT1]; ext S
    simp only [mem_filter, and_iff_left_iff_imp]; intro hS; exact (mem_powersetCard.mp hS).2
  exact ⟨h𝒮_int, h𝒮_perm, hT1, hW1⟩

/-- Erratum witness for `\label{prop:peeling_properties}` (c): for every `t ≥ 1` and `n ≥ t + 2`,
the `(t + 1)`-subsets of a `(t + 2)`-element partial permutation give a simplified `t`-intersecting
family with `k = 1` whose `t`-link is `2`-spread (so `r > k` is possible in part (c)). -/
theorem peeling_spread_base_k_counterexample {n t : ℕ} (ht : 1 ≤ t) (htn : t + 2 ≤ n) :
    ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
      (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t ∧
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + 1) ∧
      ∃ X : Finset (Fin n × Fin n), ∃ 𝒴 ⊆ (peelT t 1 𝒮 1).linkAt X,
        1 < #𝒴 ∧ 𝒴.IsRSpread 2 := by
  let D := diagBall n (t + 2); let 𝒮 := D.powersetCard (t + 1)
  obtain ⟨h𝒮_int, h𝒮_perm, hT1, _⟩ := peelW_diagSlices_eq ht htn
  let a : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let b : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have haD : a ∈ D := mem_image.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, rfl⟩
  have hbD : b ∈ D := mem_image.mpr ⟨⟨1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp⟩, rfl⟩
  have hab : a ≠ b := fun h ↦ by
    have := congrArg (fun p : Fin n × Fin n ↦ (p.1 : ℕ)) h; simp [a, b] at this
  let X := (D.erase a).erase b
  have hXD : X ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
  have haX : a ∉ X := fun h ↦ notMem_erase a D (erase_subset _ _ h)
  have hbX : b ∉ X := notMem_erase b _
  have hXcard : #X = t := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbD⟩), card_erase_of_mem haD,
      card_diagBall htn]; omega
  let 𝒴 : Finset (Finset (Fin n × Fin n)) := {{a}, {b}}
  have h𝒴_eq : #𝒴 = 2 := card_pair fun heq ↦ hab (mem_singleton.mp (heq ▸ mem_singleton_self a))
  refine ⟨𝒮, h𝒮_int, h𝒮_perm, X, 𝒴, ?_, by omega, ?_⟩
  · rw [hT1]; intro P hP; simp only [𝒴, mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl
    · refine mem_linkAt.mpr ⟨disjoint_singleton_left.mpr haX,
        mem_powersetCard.mpr ⟨union_subset (singleton_subset_iff.mpr haD) hXD, ?_⟩⟩
      rw [← insert_eq, card_insert_of_notMem haX, hXcard]
    · refine mem_linkAt.mpr ⟨disjoint_singleton_left.mpr hbX,
        mem_powersetCard.mpr ⟨union_subset (singleton_subset_iff.mpr hbD) hXD, ?_⟩⟩
      rw [← insert_eq, card_insert_of_notMem hbX, hXcard]
  · refine ⟨by norm_num, by rw [← card_pos, h𝒴_eq]; omega, fun Z ↦ ?_⟩; rw [h𝒴_eq]
    by_cases hZe : Z = ∅
    · subst hZe; simp [h𝒴_eq]
    · by_cases hZ1 : #Z = 1
      · obtain ⟨z, rfl⟩ := card_eq_one.mp hZ1
        have hle1 : #(𝒴.starAt {z}) ≤ 1 := by
          by_cases hza : z = a
          · rw [hza]
            refine (card_le_card (show 𝒴.starAt {a} ⊆ {{a}} from fun P hP ↦ ?_)).trans_eq
              (card_singleton _)
            obtain ⟨hPmem, hsub⟩ := mem_starAt.mp hP
            simp only [𝒴, mem_insert, mem_singleton] at hPmem
            rcases hPmem with rfl | rfl; · exact mem_singleton_self _
            exact absurd (mem_singleton.mp (hsub (mem_singleton_self a))) hab
          · refine (card_le_card (show 𝒴.starAt {z} ⊆ {{b}} from fun P hP ↦ ?_)).trans_eq
              (card_singleton _)
            obtain ⟨hPmem, hsub⟩ := mem_starAt.mp hP
            simp only [𝒴, mem_insert, mem_singleton] at hPmem
            rcases hPmem with rfl | rfl
            · exact absurd (mem_singleton.mp (hsub (mem_singleton_self z))) hza
            · exact mem_singleton_self _
        rw [card_singleton, pow_one]
        have hle1r : (#(𝒴.starAt {z}) : ℝ) ≤ 1 := by exact_mod_cast hle1
        norm_num at hle1r ⊢; exact hle1r
      · have hZpos : 1 ≤ #Z := (nonempty_iff_ne_empty.mpr hZe).card_pos
        have hemp : 𝒴.starAt Z = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
          obtain ⟨hPmem, hsub⟩ := mem_starAt.mp hP
          have hP1 : #P ≤ 1 := by
            simp only [𝒴, mem_insert, mem_singleton] at hPmem; rcases hPmem with rfl | rfl <;> simp
          have := card_le_card hsub; omega
        rw [hemp, card_empty, Nat.cast_zero]; positivity

end Peeling

/-! ### 3. Rough Bound on `|\mathcal{W}_k|` -/

section RoughBound

private lemma card_inter_add_sdiff {α : Type*} [DecidableEq α] (C X I : Finset α)
    (hIX : I ⊆ X) : #(C ∩ X) = #(C ∩ I) + #(C ∩ (X \ I)) := by
  have hSplit : C ∩ X = (C ∩ I) ∪ (C ∩ (X \ I)) := by
    ext x; simp only [mem_inter, mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hxC, hxX⟩ ↦ if hxI : x ∈ I then Or.inl ⟨hxC, hxI⟩ else Or.inr ⟨hxC, hxX, hxI⟩,
      fun h ↦ h.elim (fun ⟨hxC, hxI⟩ ↦ ⟨hxC, hIX hxI⟩) fun ⟨hxC, hxX, _⟩ ↦ ⟨hxC, hxX⟩⟩
  rw [hSplit, card_union_of_disjoint (disjoint_sdiff_self_right.mono inter_subset_right
    inter_subset_right)]

/-- Repaired `\label{prop:bound_W_k}` (base `k + 1` instead of `k`):
`#(peelW t m 𝒮 k) ≤ ∑ j ∈ range (k + 1), t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j)`. -/
theorem card_peelW_le_sum {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) :
    #(peelW t m 𝒮 k) ≤
      ∑ j ∈ Finset.range (k + 1), t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) := by
  by_cases hne : (peelW t m 𝒮 k).Nonempty
  · obtain ⟨A, hA, B, hB, hAB⟩ :=
      exists_card_inter_eq_of_peelT_nonempty h𝒮 k (hne.mono (peelW_subset_peelT t m 𝒮 k))
    set I : Finset α := A ∩ B
    have hA_diff : #(A \ I) ≤ k := by
      have hAc := card_le_of_mem_peelT hm hk A hA
      rw [card_sdiff_of_subset inter_subset_left, hAB]; omega
    have hB_diff : #(B \ I) ≤ k := by
      have hBc := card_le_of_mem_peelT hm hk B hB
      rw [card_sdiff_of_subset inter_subset_right, hAB]; omega
    have hDisjIA : Disjoint I (A \ I) := disjoint_sdiff_self_right
    have hDisjIB : Disjoint I (B \ I) := disjoint_sdiff_self_right
    have hDisjAB : Disjoint (A \ I) (B \ I) := disjoint_left.mpr fun _ hxA hxB ↦
      (Finset.mem_sdiff.mp hxA).2
        (mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxB).1⟩)
    let box : ℕ → Finset (Finset α) := fun j ↦
      (I.powersetCard (t - j)).biUnion fun C₀ ↦ ((A \ I).powersetCard j).biUnion fun C₁ ↦
        ((B \ I).powersetCard j).biUnion fun C₂ ↦ (peelW t m 𝒮 k).starAt (C₀ ∪ C₁ ∪ C₂)
    have hcover : peelW t m 𝒮 k ⊆ (Finset.range (min t k + 1)).biUnion box := by
      intro C hCW
      have hCT := peelW_subset_peelT t m 𝒮 k hCW
      have hCA := isTIntersecting_peelT h𝒮 k hCT hA; have hCB := isTIntersecting_peelT h𝒮 k hCT hB
      have hCI_le : #(C ∩ I) ≤ t := (card_le_card inter_subset_right).trans_eq hAB
      have hCardA := card_inter_add_sdiff C A I inter_subset_left
      have hCardB := card_inter_add_sdiff C B I inter_subset_right
      set j : ℕ := t - #(C ∩ I)
      have hj_le_k : j ≤ k := by
        have := card_le_card (inter_subset_right : C ∩ (A \ I) ⊆ A \ I); omega
      obtain ⟨C₁, hC₁sub, hC₁card⟩ := exists_subset_card_eq (by omega : j ≤ #(C ∩ (A \ I)))
      obtain ⟨C₂, hC₂sub, hC₂card⟩ := exists_subset_card_eq (by omega : j ≤ #(C ∩ (B \ I)))
      refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_biUnion.mpr ⟨C ∩ I,
        mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩, mem_biUnion.mpr ⟨C₁,
        mem_powersetCard.mpr ⟨hC₁sub.trans inter_subset_right, hC₁card⟩, mem_biUnion.mpr ⟨C₂,
        mem_powersetCard.mpr ⟨hC₂sub.trans inter_subset_right, hC₂card⟩, ?_⟩⟩⟩⟩
      exact mem_starAt.mpr ⟨hCW, union_subset (union_subset inter_subset_left
        (hC₁sub.trans inter_subset_left)) (hC₂sub.trans inter_subset_left)⟩
    have hbox_card : ∀ j ∈ Finset.range (min t k + 1),
        #(box j) ≤ t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) := by
      intro j hj
      have hj_le_t : j ≤ t := (mem_range.mp hj |> Nat.lt_succ_iff.mp).trans (min_le_left t k)
      calc #(box j)
          ≤ ∑ C₀ ∈ I.powersetCard (t - j), ∑ C₁ ∈ (A \ I).powersetCard j,
              ∑ C₂ ∈ (B \ I).powersetCard j, #((peelW t m 𝒮 k).starAt (C₀ ∪ C₁ ∪ C₂)) :=
            card_biUnion_le.trans <| sum_le_sum fun _ _ ↦
              card_biUnion_le.trans <| sum_le_sum fun _ _ ↦ card_biUnion_le
        _ ≤ ∑ _C₀ ∈ I.powersetCard (t - j), ∑ _C₁ ∈ (A \ I).powersetCard j,
              ∑ _C₂ ∈ (B \ I).powersetCard j, (k + 1) ^ (k - j) := by
            refine sum_le_sum fun C₀ hC₀ ↦ sum_le_sum fun C₁ hC₁ ↦ sum_le_sum fun C₂ hC₂ ↦ ?_
            obtain ⟨hC₀I, hC₀c⟩ := mem_powersetCard.mp hC₀
            obtain ⟨hC₁A, hC₁c⟩ := mem_powersetCard.mp hC₁
            obtain ⟨hC₂B, hC₂c⟩ := mem_powersetCard.mp hC₂
            have h012 : Disjoint (C₀ ∪ C₁) C₂ :=
              disjoint_union_left.mpr ⟨hDisjIB.mono hC₀I hC₂B, hDisjAB.mono hC₁A hC₂B⟩
            have hUcard : #(C₀ ∪ C₁ ∪ C₂) = t + j := by
              rw [card_union_of_disjoint h012,
                card_union_of_disjoint (hDisjIA.mono hC₀I hC₁A), hC₀c, hC₁c, hC₂c]; omega
            have hstar := card_starAt_peelW_le h𝒮 hm hk (C₀ ∪ C₁ ∪ C₂)
            rwa [hUcard, show t + k - (t + j) = k - j by omega] at hstar
        _ = (t.choose (t - j)) * (#(A \ I)).choose j * (#(B \ I)).choose j *
              (k + 1) ^ (k - j) := by
            simp only [sum_const, card_powersetCard, hAB, smul_eq_mul]; ring
        _ ≤ t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) := by
            rw [Nat.choose_symm hj_le_t, sq]
            have h1 := Nat.choose_le_choose j hA_diff; have h2 := Nat.choose_le_choose j hB_diff
            calc t.choose j * (#(A \ I)).choose j * (#(B \ I)).choose j * (k + 1) ^ (k - j)
                = t.choose j * ((#(A \ I)).choose j * (#(B \ I)).choose j) * (k + 1) ^ (k - j) :=
                  by ring
              _ ≤ t.choose j * (k.choose j * k.choose j) * (k + 1) ^ (k - j) := by gcongr
    calc #(peelW t m 𝒮 k)
        ≤ ∑ j ∈ Finset.range (min t k + 1), #(box j) :=
          (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (min t k + 1), t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) :=
          sum_le_sum hbox_card
      _ ≤ ∑ j ∈ Finset.range (k + 1), t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) :=
          sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (min_le_right t k)))
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- Erratum witness for `\label{prop:bound_W_k}` and `\label{prop:peeling_properties}` (d):
for `t ≥ 1`, `n ≥ t + 2`, the `(t + 1)`-subsets of a `(t + 2)`-element partial permutation give
`k = 1` with `#(peelW t 1 𝒮 1) = t + 2 > t + 1` and `#((peelW t 1 𝒮 1).linkAt ∅) = t + 2 > 1`. -/
theorem prop_bound_W_k_base_k_counterexample {n t : ℕ} (ht : 1 ≤ t) (htn : t + 2 ≤ n) :
    ∃ 𝒮 : Finset (Finset (Fin n × Fin n)),
      (𝒮 : Set (Finset (Fin n × Fin n))).IsTIntersecting t ∧
      (∀ S ∈ 𝒮, S.IsPartialPerm n ∧ #S ≤ t + 1) ∧
      ∑ j ∈ Finset.range 2, t.choose j * (1 : ℕ).choose j ^ 2 * 1 ^ (1 - j) <
        #(peelW t 1 𝒮 1) ∧
      1 ^ (t + 1 - #(∅ : Finset (Fin n × Fin n))) < #((peelW t 1 𝒮 1).linkAt ∅) := by
  let D := diagBall n (t + 2); let 𝒮 := D.powersetCard (t + 1)
  obtain ⟨h𝒮_int, h𝒮_perm, _, hW1⟩ := peelW_diagSlices_eq ht htn
  have hWcard : #(peelW t 1 𝒮 1) = t + 2 := by
    rw [hW1, card_powersetCard, card_diagBall htn, Nat.choose_succ_self_right (t + 1)]
  have hSum : ∑ j ∈ Finset.range 2, t.choose j * (1 : ℕ).choose j ^ 2 * 1 ^ (1 - j) = t + 1 := by
    rw [sum_range_succ, sum_range_one]; simp; ring
  refine ⟨𝒮, h𝒮_int, h𝒮_perm, ?_, ?_⟩
  · rw [hWcard, hSum]; omega
  · rw [card_linkAt, starAt_empty, hWcard, card_empty, one_pow]; omega

/-- The summand `f(j) = binom(t, j) * binom(k, j)^2 * (k + 1)^{k - j}` in the repaired
`\label{prop:bound_W_k}`. -/
noncomputable def peelTerm (t k j : ℕ) : ℝ :=
  (t.choose j : ℝ) * (k.choose j : ℝ) ^ 2 * ((k + 1 : ℝ) ^ (k - j))

/-- Definitional unfolding of `peelTerm`. -/
theorem peelTerm_def (t k j : ℕ) :
    peelTerm t k j = (t.choose j : ℝ) * (k.choose j : ℝ) ^ 2 * ((k + 1 : ℝ) ^ (k - j)) := by rfl

@[simp, grind =]
theorem peelTerm_apply (t k j : ℕ) :
    peelTerm t k j = (t.choose j : ℝ) * (k.choose j : ℝ) ^ 2 * ((k + 1 : ℝ) ^ (k - j)) := by rfl

/-- Nonnegativity of `peelTerm`. -/
theorem peelTerm_nonneg (t k j : ℕ) : 0 ≤ peelTerm t k j := by rw [peelTerm_def]; positivity

/-- Strict positivity of `peelTerm t k j` when `j ≤ t` and `j ≤ k`. -/
theorem peelTerm_pos {t k j : ℕ} (hjt : j ≤ t) (hjk : j ≤ k) : 0 < peelTerm t k j := by
  rw [peelTerm_def]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjt))
    (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hjk)) 2)) (pow_pos (by positivity) _)

/-- Vanishing of `peelTerm t k j` when `t < j`. -/
theorem peelTerm_eq_zero_of_lt_left {t k j : ℕ} (h : t < j) : peelTerm t k j = 0 := by
  rw [peelTerm_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]

/-- Vanishing of `peelTerm t k j` when `k < j`. -/
theorem peelTerm_eq_zero_of_lt_right {t k j : ℕ} (h : k < j) : peelTerm t k j = 0 := by
  rw [peelTerm_def, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_pow (by norm_num),
    mul_zero, zero_mul]

/-- Real-valued version of `card_peelW_le_sum` in terms of `peelTerm`. -/
theorem card_peelW_le_sum_peelTerm {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hk : k ≤ m) :
    (#(peelW t m 𝒮 k) : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), peelTerm t k j := by
  have hreal : (#(peelW t m 𝒮 k) : ℝ) ≤
      ((∑ j ∈ Finset.range (k + 1), t.choose j * k.choose j ^ 2 * (k + 1) ^ (k - j) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_peelW_le_sum h𝒮 hm hk)
  refine hreal.trans_eq ?_; push_cast; exact sum_congr rfl fun _ _ ↦ (peelTerm_def _ _ _).symm

/-- Consecutive ratio formula (`\eqref{eq:solve_j}` with base `k + 1`):
`peelTerm t k j / peelTerm t k (j + 1) = (j + 1)^3 * (k + 1) / ((t - j) * (k - j)^2)`. -/
theorem peelTerm_div_succ {t k j : ℕ} (hjt : j < t) (hjk : j < k) :
    peelTerm t k j / peelTerm t k (j + 1) =
      ((j : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) / (((t : ℝ) - j) * ((k : ℝ) - j) ^ 2) := by
  rw [peelTerm_def, peelTerm_def]
  have hpow : ((k : ℝ) + 1) ^ (k - j) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k - (j + 1)) := by
    rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
  have hct : (t.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (t.choose j : ℝ) * ((t : ℝ) - j) := by
    rw [← Nat.cast_sub hjt.le]; exact_mod_cast Nat.choose_succ_right_eq t j
  have hck : (k.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (k.choose j : ℝ) * ((k : ℝ) - j) := by
    rw [← Nat.cast_sub hjk.le]; exact_mod_cast Nat.choose_succ_right_eq k j
  have hct_pos : (0 : ℝ) < t.choose (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos hjt)
  have hck_pos : (0 : ℝ) < k.choose (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos hjk)
  have htj_ne : (t : ℝ) - j ≠ 0 := by have : (j : ℝ) < t := Nat.cast_lt.mpr hjt; linarith
  have hkj_ne : (k : ℝ) - j ≠ 0 := by have : (j : ℝ) < k := Nat.cast_lt.mpr hjk; linarith
  have hden_ne : (t.choose (j + 1) : ℝ) * (k.choose (j + 1) : ℝ) ^ 2 *
      ((k : ℝ) + 1) ^ (k - (j + 1)) ≠ 0 := by positivity
  rw [hpow, div_eq_div_iff hden_ne (mul_ne_zero htj_ne (pow_ne_zero 2 hkj_ne))]
  calc (t.choose j : ℝ) * (k.choose j : ℝ) ^ 2 *
        (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k - (j + 1))) * (((t : ℝ) - j) * ((k : ℝ) - j) ^ 2)
      = ((t.choose j : ℝ) * ((t : ℝ) - j)) * ((k.choose j : ℝ) * ((k : ℝ) - j)) ^ 2 *
          (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k - (j + 1))) := by ring
    _ = ((j : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) * ((t.choose (j + 1) : ℝ) *
          (k.choose (j + 1) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (k - (j + 1))) := by rw [← hct, ← hck]; ring

/-- Strict monotonicity of the consecutive ratio `peelTerm t k j / peelTerm t k (j + 1)` for
`j < min t k`. -/
theorem peelTerm_div_succ_lt_of_lt {t k a b : ℕ} (hab : a < b) (hbt : b < t) (hbk : b < k) :
    peelTerm t k a / peelTerm t k (a + 1) < peelTerm t k b / peelTerm t k (b + 1) := by
  rw [peelTerm_div_succ (hab.trans hbt) (hab.trans hbk), peelTerm_div_succ hbt hbk]
  have hab_r : (a : ℝ) < b := Nat.cast_lt.mpr hab
  have hbt_r : (b : ℝ) < t := Nat.cast_lt.mpr hbt
  have hbk_r : (b : ℝ) < k := Nat.cast_lt.mpr hbk
  have hnum : ((a : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) < ((b : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) := by gcongr
  have hden : ((t : ℝ) - b) * ((k : ℝ) - b) ^ 2 < ((t : ℝ) - a) * ((k : ℝ) - a) ^ 2 := by
    have : ((k : ℝ) - b) ^ 2 < ((k : ℝ) - a) ^ 2 := by nlinarith
    have : 0 ≤ (t : ℝ) - b := by linarith
    have : 0 < ((k : ℝ) - a) ^ 2 := pow_pos (by linarith) 2; nlinarith
  have hden_b : 0 < ((t : ℝ) - b) * ((k : ℝ) - b) ^ 2 :=
    mul_pos (by linarith) (pow_pos (by linarith) 2)
  exact (div_lt_div_of_pos_left (by positivity) hden_b hden).trans
    (div_lt_div_of_pos_right hnum hden_b)

/-- Quantitative `\label{prop:max_j}` (a): if `1 ≤ k ≤ t` and `k ^ 3 * (k + 1) < t - k + 1`, then
`peelTerm t k` attains its unique maximum on `range (k + 1)` at `j₀ = k`. -/
theorem peelTerm_argmax_eq_k {t k j₀ : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t)
    (hsmall : k ^ 3 * (k + 1) < t - k + 1) (hj₀_mem : j₀ ∈ Finset.range (k + 1))
    (hj₀_max : ∀ j ∈ Finset.range (k + 1), peelTerm t k j ≤ peelTerm t k j₀) : j₀ = k := by
  by_contra hne
  have hj₀_lt_k : j₀ < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj₀_mem)) hne
  have hratio_lt : peelTerm t k j₀ / peelTerm t k (j₀ + 1) < 1 := by
    have hle : peelTerm t k j₀ / peelTerm t k (j₀ + 1) ≤
        peelTerm t k (k - 1) / peelTerm t k k := by
      rcases eq_or_lt_of_le (by omega : j₀ ≤ k - 1) with heq | hlt
      · rw [heq, show k - 1 + 1 = k by omega]
      · simpa [show k - 1 + 1 = k by omega] using
          (peelTerm_div_succ_lt_of_lt hlt (by omega : k - 1 < t) (by omega : k - 1 < k)).le
    have hlast : peelTerm t k (k - 1) / peelTerm t k k < 1 := by
      have hdiv := peelTerm_div_succ (by omega : k - 1 < t) (by omega : k - 1 < k)
      rw [show k - 1 + 1 = k by omega] at hdiv
      have hden_pos : 0 < ((t : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ 2 :=
        mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
          (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega))) 2)
      rw [hdiv, div_lt_one hden_pos]
      have hnum : (((k - 1 : ℕ) : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) = (k : ℝ) ^ 3 * ((k : ℝ) + 1) := by
        rw [Nat.cast_sub hk]; simp
      have hden : ((t : ℝ) - ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ 2 =
          ((t - k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_sub hkt]; simp; ring
      rw [hnum, hden]; exact_mod_cast hsmall
    exact hle.trans_lt hlast
  exact ((div_lt_one (peelTerm_pos (by omega) (by omega))).mp hratio_lt).not_ge
    (hj₀_max (j₀ + 1) (mem_range.mpr (by omega)))

/-- Asymptotic `\label{prop:max_j}` (a): if `1 ≤ᶠ k`, `1 ≤ᶠ t`, and `k ^ 4 / t → 0`, then
eventually any maximizer `j₀` of `peelTerm t k` on `range (k + 1)` equals `k`. -/
theorem tendsto_peelTerm_argmax_eq_k {ι : Type*} {l : Filter ι} {t k j₀ : ι → ℕ}
    (hk : ∀ᶠ i in l, 1 ≤ k i) (ht : ∀ᶠ i in l, 1 ≤ t i)
    (ho : Filter.Tendsto (fun i ↦ (k i : ℝ) ^ 4 / (t i : ℝ)) l (nhds 0))
    (hj₀ : ∀ᶠ i in l, j₀ i ∈ Finset.range (k i + 1) ∧
      ∀ j ∈ Finset.range (k i + 1), peelTerm (t i) (k i) j ≤ peelTerm (t i) (k i) (j₀ i)) :
    ∀ᶠ i in l, j₀ i = k i := by
  have hsmall := ho.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hk, ht, hsmall, hj₀] with i hki hti hli ⟨hmem, hmax⟩
  have hk4_lt : 4 * k i ^ 4 < t i := by
    have hr := (div_lt_iff₀ (Nat.cast_pos.mpr hti)).mp hli
    exact_mod_cast (by linarith : 4 * ((k i : ℝ) ^ 4) < (t i : ℝ))
  have hk4 : k i ≤ k i ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) (k i)
  have h1 : k i ^ 3 * (k i + 1) ≤ 2 * k i ^ 4 :=
    (Nat.mul_le_mul_left _ (by omega : k i + 1 ≤ 2 * k i)).trans_eq (by ring)
  exact peelTerm_argmax_eq_k hki (by omega) (by omega) hmem hmax

/-- Quantitative `\label{prop:max_j}` (b): if `5 ≤ k` and `k ^ 2 ≤ t`, then any maximizer `j₀` of
`peelTerm t k` on `range (k + 1)` satisfies `(k : ℝ) / 2 ≤ j₀`. -/
theorem peelTerm_argmax_ge_half {t k j₀ : ℕ} (hk : 5 ≤ k) (hkt : k ^ 2 ≤ t)
    (_hj₀_mem : j₀ ∈ Finset.range (k + 1))
    (hj₀_max : ∀ j ∈ Finset.range (k + 1), peelTerm t k j ≤ peelTerm t k j₀) :
    (k : ℝ) / 2 ≤ (j₀ : ℝ) := by
  by_contra hlt; push Not at hlt
  have hj₀_le : 2 * j₀ ≤ k - 1 := by
    have : 2 * j₀ < k := by exact_mod_cast (by linarith : 2 * (j₀ : ℝ) < k)
    omega
  have hj₀_lt_k : j₀ < k := by omega
  have hj₀_lt_t : j₀ < t := lt_of_lt_of_le hj₀_lt_k (le_trans (by nlinarith) hkt)
  have hratio_lt : peelTerm t k j₀ / peelTerm t k (j₀ + 1) < 1 := by
    rw [peelTerm_div_succ hj₀_lt_t hj₀_lt_k]
    have hden_pos : 0 < ((t : ℝ) - j₀) * ((k : ℝ) - j₀) ^ 2 :=
      mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hj₀_lt_t))
        (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hj₀_lt_k)) 2)
    rw [div_lt_one hden_pos]
    have hj0_r : 2 * (j₀ : ℝ) ≤ (k : ℝ) - 1 := by
      have : 2 * (j₀ : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : 2 * j₀ + 1 ≤ k)
      linarith
    have hj_half : (j₀ : ℝ) + 1 ≤ ((k : ℝ) + 1) / 2 := by linarith
    have hkj_ge : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) - j₀ := by linarith
    have htj_ge : (k : ℝ) ^ 2 - ((k : ℝ) - 1) / 2 ≤ (t : ℝ) - j₀ := by
      have : (k : ℝ) ^ 2 ≤ t := by exact_mod_cast hkt
      linarith
    have hk_ge5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hnum_le : ((j₀ : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) ≤ (((k : ℝ) + 1) / 2) ^ 3 * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj_half 3) (by positivity)
    have hden_ge : ((k : ℝ) ^ 2 - ((k : ℝ) - 1) / 2) * (((k : ℝ) + 1) / 2) ^ 2 ≤
        ((t : ℝ) - j₀) * ((k : ℝ) - j₀) ^ 2 :=
      mul_le_mul htj_ge (by gcongr) (by positivity) (by nlinarith)
    have : (0 : ℝ) < (((k : ℝ) + 1) / 2) ^ 2 := by positivity
    have : (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1) < (k : ℝ) ^ 2 - ((k : ℝ) - 1) / 2 := by nlinarith
    nlinarith
  exact ((div_lt_one (peelTerm_pos (by omega) (by omega))).mp hratio_lt).not_ge
    (hj₀_max (j₀ + 1) (mem_range.mpr (by omega)))

/-- Quantitative `\label{prop:max_j}` (c): if `100 ≤ k`, `t ≤ k ^ 2`, and `10 ^ 6 * k ≤ t ^ 2`,
then any maximizer `j₀` of `peelTerm t k` on `range (k + 1)` satisfies `(1 / 8) * t * k ≤ j₀ ^ 3`
(equivalently `(1 / 2) * (t * k) ^ (1 / 3) ≤ j₀`). -/
theorem peelTerm_argmax_ge_cbrt {t k j₀ : ℕ} (hk : 100 ≤ k) (htk : t ≤ k ^ 2)
    (hkt2 : 10 ^ 6 * k ≤ t ^ 2) (_hj₀_mem : j₀ ∈ Finset.range (k + 1))
    (hj₀_max : ∀ j ∈ Finset.range (k + 1), peelTerm t k j ≤ peelTerm t k j₀) :
    (1 / 8 : ℝ) * (t : ℝ) * (k : ℝ) ≤ (j₀ : ℝ) ^ 3 := by
  by_contra hlt; push Not at hlt
  have ht_ge : 10 ^ 4 ≤ t := by
    by_contra htl
    have : t ^ 2 < (10 ^ 4) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num); nlinarith
  have h8j : 8 * j₀ ^ 3 < t * k := by
    exact_mod_cast (by linarith : 8 * (j₀ : ℝ) ^ 3 < (t : ℝ) * k)
  have h2j_le_k : 2 * j₀ ≤ k := by
    by_contra hgt
    have h1 := Nat.pow_lt_pow_left (by omega : k < 2 * j₀) (by norm_num : 3 ≠ 0)
    have h2 : (2 * j₀) ^ 3 = 8 * j₀ ^ 3 := by ring
    have h3 : t * k ≤ k ^ 3 := by nlinarith
    omega
  have h200j_le_t : 200 * j₀ ≤ t := by
    by_contra hgt
    have h1 := Nat.pow_lt_pow_left (by omega : t < 200 * j₀) (by norm_num : 3 ≠ 0)
    have h2 : (200 * j₀) ^ 3 = 10 ^ 6 * (8 * j₀ ^ 3) := by ring
    have h3 : 10 ^ 6 * (t * k) ≤ t ^ 3 := by nlinarith
    omega
  have hj₀_lt_k : j₀ < k := by omega
  have hj₀_lt_t : j₀ < t := by omega
  have hratio_lt : peelTerm t k j₀ / peelTerm t k (j₀ + 1) < 1 := by
    rw [peelTerm_div_succ hj₀_lt_t hj₀_lt_k]
    have hden_pos : 0 < ((t : ℝ) - j₀) * ((k : ℝ) - j₀) ^ 2 :=
      mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hj₀_lt_t))
        (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hj₀_lt_k)) 2)
    rw [div_lt_one hden_pos]
    have hj_pow : ((j₀ : ℝ) + 1) ^ 3 ≤ (23 / 100 : ℝ) * (t : ℝ) * (k : ℝ) := by
      have htk_ge : (10 ^ 6 : ℝ) ≤ (t : ℝ) * (k : ℝ) := by
        have : (10 ^ 4 : ℝ) ≤ t := by exact_mod_cast ht_ge
        have : (100 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      by_cases hj60 : j₀ ≤ 60
      · have hj61 : (j₀ : ℝ) + 1 ≤ 61 := by
          have : (j₀ : ℝ) ≤ 60 := by exact_mod_cast hj60
          linarith
        have h1 := pow_le_pow_left₀ (by positivity) hj61 3; nlinarith
      · have hj61 : (61 : ℝ) ≤ j₀ := by exact_mod_cast (by omega : 61 ≤ j₀)
        have h1 : (j₀ : ℝ) + 1 ≤ (62 / 61 : ℝ) * j₀ := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 3; nlinarith
    have hk_r : (100 : ℝ) ≤ k := by exact_mod_cast hk
    have hnum_le : ((j₀ : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) ≤
        (23 / 100 : ℝ) * (101 / 100 : ℝ) * (t : ℝ) * (k : ℝ) ^ 2 := by
      have := mul_le_mul hj_pow (by linarith : (k : ℝ) + 1 ≤ (101 / 100 : ℝ) * k)
        (by positivity) (by positivity)
      linarith
    have htj_ge : (199 / 200 : ℝ) * t ≤ (t : ℝ) - j₀ := by
      have : 200 * (j₀ : ℝ) ≤ t := by exact_mod_cast h200j_le_t
      linarith
    have hkj_ge : (k : ℝ) / 2 ≤ (k : ℝ) - j₀ := by
      have : 2 * (j₀ : ℝ) ≤ k := by exact_mod_cast h2j_le_k
      linarith
    have htj_nn : (0 : ℝ) ≤ (199 / 200 : ℝ) * t := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hden_ge : (199 / 200 : ℝ) * (t : ℝ) * ((k : ℝ) / 2) ^ 2 ≤
        ((t : ℝ) - j₀) * ((k : ℝ) - j₀) ^ 2 :=
      mul_le_mul htj_ge (by gcongr) (sq_nonneg _) (htj_nn.trans htj_ge)
    have htk2_pos : 0 < (t : ℝ) * (k : ℝ) ^ 2 := by positivity
    nlinarith
  exact ((div_lt_one (peelTerm_pos (by omega) (by omega))).mp hratio_lt).not_ge
    (hj₀_max (j₀ + 1) (mem_range.mpr (by omega)))

private lemma add_one_le_ratio_pow {k : ℕ} (hk : 2400 ≤ k) :
    ((k : ℝ) + 1) ≤ (200 / 199 : ℝ) ^ k := by
  have h200 : (2 : ℝ) ≤ (200 / 199 : ℝ) ^ 200 := by
    have h1 := one_add_mul_le_pow (a := (1 / 199 : ℝ)) (by norm_num) 200
    rw [show (1 : ℝ) + 1 / 199 = 200 / 199 by norm_num] at h1; linarith
  have hpow_gen : ∀ q : ℕ, 12 ≤ q → (200 * (q + 1) + 1 : ℝ) ≤ (2 : ℝ) ^ q := by
    intro q hq12; induction q, hq12 using Nat.le_induction with
    | base => norm_num
    | succ q hq ih =>
      push_cast at ih ⊢; have : (12 : ℝ) ≤ q := by exact_mod_cast hq
      calc 200 * ((q : ℝ) + 1 + 1) + 1 ≤ 2 * (200 * ((q : ℝ) + 1) + 1) := by linarith
        _ ≤ 2 * (2 : ℝ) ^ q := by linarith
        _ = (2 : ℝ) ^ (q + 1) := by rw [pow_succ']
  set q : ℕ := k / 200
  have hpow2 := hpow_gen q (by omega)
  have hk_le : (k : ℝ) + 1 ≤ (200 * (q + 1) + 1 : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 200 * (q + 1) + 1)
  have hq_le : (2 : ℝ) ^ q ≤ (200 / 199 : ℝ) ^ (200 * q) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h200 q
  have hpow_mono := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 200 / 199) (Nat.mul_div_le k 200)
  linarith

/-- Quantitative `\label{cor:bound_W_k}`: for `2400 ≤ k ≤ m` and `10 ^ 6 * k ≤ t ^ 2`,
`#(peelW t m 𝒮 k) ≤ (200 * max k (t / k)) ^ k`. -/
theorem card_peelW_le_two_hundred_pow {α : Type*} [DecidableEq α] {t m k : ℕ}
    {𝒮 : Finset (Finset α)} (h𝒮 : (𝒮 : Set (Finset α)).IsTIntersecting t)
    (hm : ∀ S ∈ 𝒮, #S ≤ t + m) (hkm : k ≤ m) (hk : 2400 ≤ k) (hkt : 10 ^ 6 * k ≤ t ^ 2) :
    (#(peelW t m 𝒮 k) : ℝ) ≤ (200 * max (k : ℝ) ((t : ℝ) / k)) ^ k := by
  have hsum_le := card_peelW_le_sum_peelTerm h𝒮 hm hkm
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    exists_max_image (Finset.range (k + 1)) (peelTerm t k) nonempty_range_add_one
  have hj₀_le_k : j₀ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj₀_mem)
  have hsum_max : ∑ j ∈ Finset.range (k + 1), peelTerm t k j ≤ ((k : ℝ) + 1) * peelTerm t k j₀ :=
    (sum_le_sum hj₀_max).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have he8 : 8 * Real.exp 1 ^ 3 ≤ 199 := by
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    have hc : 8 * (2.7182818286 : ℝ) ^ 3 ≤ 199 := by norm_num
    linarith
  set M : ℝ := max (k : ℝ) ((t : ℝ) / k)
  have hM_nonneg : 0 ≤ M := le_trans hk_pos.le (le_max_left _ _)
  have hch : peelTerm t k j₀ ≤
      (Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / (j₀ : ℝ) ^ 3) ^ j₀ *
        ((k : ℝ) + 1) ^ (k - j₀) := by
    rw [peelTerm_def]
    have h1 := mul_le_mul (choose_le_exp_mul_div_pow_all t j₀)
      (pow_le_pow_left₀ (by positivity) (choose_le_exp_mul_div_pow_all k j₀) 2)
      (by positivity) (by positivity)
    have h2 : (Real.exp 1 * t / j₀) ^ j₀ * ((Real.exp 1 * k / j₀) ^ j₀) ^ 2 =
        (Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / (j₀ : ℝ) ^ 3) ^ j₀ := by
      rw [← pow_mul, mul_comm j₀ 2, pow_mul, ← mul_pow]; congr 1; ring
    rw [h2] at h1; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hkp1_le : (k : ℝ) + 1 ≤ 199 * M := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [le_max_left (k : ℝ) ((t : ℝ) / k)]
  have hbase : Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / (j₀ : ℝ) ^ 3 ≤ 199 * M := by
    by_cases hk2t : k ^ 2 ≤ t
    · have hj₀_half := peelTerm_argmax_ge_half (by omega) hk2t hj₀_mem hj₀_max
      have hj₀_pow : (k : ℝ) ^ 3 / 8 ≤ (j₀ : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by positivity) hj₀_half 3; linarith
      have hk_le_tk : (k : ℝ) ≤ (t : ℝ) / k := by
        rw [le_div_iff₀ hk_pos]; exact_mod_cast (by simpa [sq] using hk2t : k * k ≤ t)
      calc Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / (j₀ : ℝ) ^ 3
          ≤ Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) ^ 3 / 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hj₀_pow
        _ = (8 * Real.exp 1 ^ 3) * ((t : ℝ) / k) := by field_simp
        _ ≤ 199 * M := by nlinarith [le_max_right (k : ℝ) ((t : ℝ) / k)]
    · have hj₀_cbrt := peelTerm_argmax_ge_cbrt (by omega) (by omega) hkt hj₀_mem hj₀_max
      have ht_pos : (0 : ℝ) < t := by
        have hpos : 0 < t ^ 2 := lt_of_lt_of_le (by omega : 0 < 10 ^ 6 * k) hkt
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos)
      calc Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / (j₀ : ℝ) ^ 3
          ≤ Real.exp 1 ^ 3 * (t : ℝ) * (k : ℝ) ^ 2 / ((1 / 8 : ℝ) * (t : ℝ) * (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hj₀_cbrt
        _ = (8 * Real.exp 1 ^ 3) * (k : ℝ) := by field_simp
        _ ≤ 199 * M := by nlinarith [le_max_left (k : ℝ) ((t : ℝ) / k)]
  have hpeel_le : peelTerm t k j₀ ≤ (199 * M) ^ k :=
    calc peelTerm t k j₀
        ≤ (199 * M) ^ j₀ * (199 * M) ^ (k - j₀) :=
          hch.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase j₀)
            (pow_le_pow_left₀ (by positivity) hkp1_le (k - j₀)) (by positivity) (by positivity))
      _ = (199 * M) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hj₀_le_k]
  calc (#(peelW t m 𝒮 k) : ℝ)
      ≤ ((k : ℝ) + 1) * peelTerm t k j₀ := hsum_le.trans hsum_max
    _ ≤ ((k : ℝ) + 1) * (199 * M) ^ k := mul_le_mul_of_nonneg_left hpeel_le (by positivity)
    _ ≤ (200 / 199 : ℝ) ^ k * (199 * M) ^ k :=
        mul_le_mul_of_nonneg_right (add_one_le_ratio_pow hk) (by positivity)
    _ = (200 * M) ^ k := by rw [← mul_pow]; congr 1; ring

/-- Asymptotic `\label{cor:bound_W_k}` under `t > n^{0.99}` and `2400 ≤ k ≤ n`. -/
theorem eventually_card_peelW_le_two_hundred_pow :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ) →
      ∀ k : ℕ, 2400 ≤ k → k ≤ n →
        ∀ {α : Type*} [DecidableEq α] {m : ℕ} {𝒮 : Finset (Finset α)},
          (𝒮 : Set (Finset α)).IsTIntersecting t → (∀ S ∈ 𝒮, #S ≤ t + m) → k ≤ m →
          (#(peelW t m 𝒮 k) : ℝ) ≤ (200 * max (k : ℝ) ((t : ℝ) / k)) ^ k := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (98 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 98 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop (10 ^ 6 : ℝ)] with n hn1 hn98
  intro t ht k hk hkn α _ m 𝒮 h𝒮 hm hkm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ 2 = (n : ℝ) ^ (98 / 100 : ℝ) * (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (99 / 100 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add_one hn_pos.ne']
    congr 1; norm_num
  have h2 := pow_lt_pow_left₀ ht (Real.rpow_nonneg hn_pos.le _) (by norm_num : 2 ≠ 0)
  have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkt_r : (10 ^ 6 : ℝ) * k ≤ (t : ℝ) ^ 2 := by nlinarith
  exact card_peelW_le_two_hundred_pow h𝒮 hm hkm hk (by exact_mod_cast hkt_r)

end RoughBound

end Papers.arxiv_2605_26051

end
