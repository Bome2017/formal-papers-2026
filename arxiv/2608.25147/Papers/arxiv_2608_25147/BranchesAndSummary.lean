module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.FiveCoverExclusion
public import Papers.arxiv_2608_25147.FourCoverNormal
public import Papers.arxiv_2608_25147.Projection
public import PaperLib.Combinatorics.SetFamily.UnionClosed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 8, Theorem 1.3, and Frankl Conjecture Corollaries

This module completes the formalization of Chenxiao Tian's preprint (`arXiv:2608.25147`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the three remaining height-five branches `(A)`, `(B)`, `(C)` of Section 8 together with the
  persisting structural invariants (critical coatoms, critical-pair dichotomy, and projection
  witness inequalities);
- the stable-pair defect count `d_𝒜(y)` and transfer target `HasStablePairDefectTarget`
  (Problem 8.1), including its real-valued equivalence, its impossibility in any `5`-minimal
  counterexample in branch `(C)`, and the resulting reduction to branches `(A)` and `(B)`;
- the conditional height-five structure theorem `height5_summary` and
  `exists_height5_summary` packaging items `(i)`–`(vii)` of Theorem 1.3 (noting Remark 1.4 that
  no unrestricted empty-set-free height-five theorem is claimed);
- corollaries connecting Theorem 1.1 and Corollary 1.2 directly to `Finset.FranklUnionClosedFor`
  (`PaperLib.Combinatorics.SetFamily.UnionClosed`);
- concrete non-vacuity witnesses for minimal critical join-covers, stable pairs, and the
  stable-pair defect target.

## Main declarations

- `IsMinimalCounterexample.branch_trichotomy`,
  `IsMinimalCounterexample.branches_with_invariants`: Section 8 branch trichotomy `(A)`/`(B)`/`(C)`
  and persisting invariants.
- `stableLowerAvoidCount`, `HasStablePairDefectTarget`, `hasStablePairDefectTarget_iff_real`,
  `IsMinimalCounterexample.not_stableDefect_branchC`,
  `IsMinimalCounterexample.branchA_or_branchB_of_stableDefect`: Problem 8.1 and its reduction.
- `IsMinimalCounterexample.height5_summary`, `exists_height5_summary`: Theorem 1.3 `(i)`–`(vii)`.
- `franklUnionClosedFor_of_height_le_four`,
  `franklUnionClosedFor_of_empty_mem_of_height_le_five`: `Finset.FranklUnionClosedFor`
  corollaries.
- `exampleJoinCoverFamily`, `exampleStableLower`, `exampleStableUpper`,
  `exampleStablePair_witness`: non-vacuity witnesses.

## Source correspondence

- Section 1, Theorem 1.3 and Remark 1.4: `IsMinimalCounterexample.height5_summary`,
  `exists_height5_summary`.
- Section 8, Problem 8.1: `IsMinimalCounterexample.branch_trichotomy`,
  `IsMinimalCounterexample.branches_with_invariants`, `stableLowerAvoidCount`,
  `HasStablePairDefectTarget`, `hasStablePairDefectTarget_iff_real`,
  `IsMinimalCounterexample.not_stableDefect_branchC`,
  `IsMinimalCounterexample.branchA_or_branchB_of_stableDefect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Section 8: Remaining height-five branches `(A)`, `(B)`, `(C)` -/

section RemainingBranches

variable [DecidableEq α]

/-- **Height-five branch trichotomy**: every `5`-minimal counterexample satisfies either
(A) `ρ_c(ℱ) = 3`,
(B) `ρ_c(ℱ) = 4` with a full minimal four-cover (`⋃ ℬ₀ = U`), or
(C) `ρ_c(ℱ) = 4` with a nonfull minimal four-cover in the one-coordinate normal form. -/
theorem IsMinimalCounterexample.branch_trichotomy {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    criticalJoinCoverNum ℱ = 3 ∨
      (criticalJoinCoverNum ℱ = 4 ∧
        ∃ ℬ₀ : Finset (Finset α),
          IsMinimalCriticalJoinCover ℱ ℬ₀ ∧ #ℬ₀ = 4 ∧ ℬ₀.biUnion id = groundSet ℱ) ∨
      (criticalJoinCoverNum ℱ = 4 ∧
        ∃ ℬ₀ : Finset (Finset α),
          IsMinimalCriticalJoinCover ℱ ℬ₀ ∧ #ℬ₀ = 4 ∧ ℬ₀.biUnion id ≠ groundSet ℱ ∧
            let V := ℬ₀.biUnion id
            let 𝒜 := stableLowerFiber ℱ V
            ∃ w ∈ groundSet ℱ \ criticalSet ℱ,
              let ℬ := stableUpperFiber ℱ w
              groundSet ℱ \ V = {w} ∧
                Disjoint 𝒜 (ℬ.image (insert w)) ∧
                ℱ = 𝒜 ∪ ℬ.image (insert w) ∧
                IsStablePair 𝒜 ℬ V ∧
                #ℬ < #𝒜 ∧
                ∃ (B : Fin 4 → Finset α) (x : Fin 4 → α),
                  Function.Injective B ∧ univ.image B = ℬ₀ ∧
                    (∀ i, x i ∈ criticalSet ℱ ∧ ∀ j, x i ∈ B j ↔ j = i) ∧
                    (∀ I : Finset (Fin 4), I.Nonempty →
                      coverSpan B I ∈ boolFiber 𝒜 x I ∧
                        ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I) ∧
                    (∀ I : Finset (Fin 4), familyHeight (boolFiber 𝒜 x I) ≤ #I) ∧
                    #(((univ : Finset (Fin 4)).powerset.erase ∅).image (coverSpan B)) = 15) := by
  rcases hmin.criticalJoinCoverNum_eq_three_or_four with h3 | h4
  · exact Or.inl h3
  · obtain ⟨ℬ₀, hℬ, hcard, hcase⟩ := hmin.exists_four_cover_dichotomy h4
    rcases hcase with hfull | hnf
    · exact Or.inr (Or.inl ⟨h4, ℬ₀, hℬ, hcard, hfull⟩)
    · have hne : ℬ₀.biUnion id ≠ groundSet ℱ := by
        intro heq
        rcases hnf with ⟨w, _, hw, _⟩
        rw [heq, sdiff_self] at hw
        exact singleton_ne_empty w hw.symm
      exact Or.inr (Or.inr ⟨h4, ℬ₀, hℬ, hcard, hne, hnf⟩)

/-- **Remaining branches with persisting invariants**: in every branch `(A)`, `(B)`, `(C)`,
the critical coatoms, critical-pair dichotomy, and projection-witness inequalities remain in
force. -/
theorem IsMinimalCounterexample.branches_with_invariants {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    (criticalJoinCoverNum ℱ = 3 ∨
        (criticalJoinCoverNum ℱ = 4 ∧
          ∃ ℬ₀ : Finset (Finset α),
            IsMinimalCriticalJoinCover ℱ ℬ₀ ∧ #ℬ₀ = 4 ∧ ℬ₀.biUnion id = groundSet ℱ) ∨
        (criticalJoinCoverNum ℱ = 4 ∧
          ∃ ℬ₀ : Finset (Finset α),
            IsMinimalCriticalJoinCover ℱ ℬ₀ ∧ #ℬ₀ = 4 ∧ ℬ₀.biUnion id ≠ groundSet ℱ)) ∧
      (∀ x ∈ criticalSet ℱ, maxAvoiding ℱ x = groundSet ℱ \ {x}) ∧
      (∀ x ∈ criticalSet ℱ, ∀ y ∈ criticalSet ℱ, x ≠ y →
        doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} ∨
          (#ℱ / 2 + 1 ≤ 2 * pairAvoidCount ℱ x y ∧ #(groundSet ℱ) ≤ pairAvoidCount ℱ x y)) ∧
      (∀ p ∈ criticalSet ℱ,
        3 ≤ matchingCount ℱ p ∧
          ∃ z ∈ groundSet ℱ, z ≠ p ∧
            2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hmin.branch_trichotomy with
        h3 | ⟨h4, ℬ₀, hℬ, hcard, hfull⟩ | ⟨h4, ℬ₀, hℬ, hcard, hne, _⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨h4, ℬ₀, hℬ, hcard, hfull⟩)
    · exact Or.inr (Or.inr ⟨h4, ℬ₀, hℬ, hcard, hne⟩)
  · intro x hx
    exact hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hx
  · intro x hx y hy hxy
    exact hmin.doubleAvoidTop_eq_sdiff_or_two_mul_le hx hy hxy
  · intro p hp
    exact ⟨hmin.three_le_matchingCount hp, hmin.exists_projection_witness hp⟩

end RemainingBranches

/-! ### 2. Stable-pair defect target -/

section StableDefectTarget

variable [DecidableEq α]

/-- The lower-fiber avoidance count `d_𝒜(y) = |{A ∈ 𝒜 | y ∉ A}|`. -/
@[expose] def stableLowerAvoidCount (𝒜 : Finset (Finset α)) (y : α) : ℕ :=
  #(avoidSlice 𝒜 y)

lemma stableLowerAvoidCount_def (𝒜 : Finset (Finset α)) (y : α) :
    stableLowerAvoidCount 𝒜 y = #(avoidSlice 𝒜 y) := by
  rfl

@[simp]
lemma stableLowerAvoidCount_eq_card_avoidSlice (𝒜 : Finset (Finset α)) (y : α) :
    stableLowerAvoidCount 𝒜 y = #(avoidSlice 𝒜 y) := by
  rfl

/-- The **stable-pair defect target**: there exists `y ∈ V` satisfying
`2 * d_𝒜(y) + |ℬ| < 2 * f_ℬ(y) + |𝒜|`, equivalently `d_𝒜(y) - f_ℬ(y) < (|𝒜| - |ℬ|) / 2`. -/
@[expose] def HasStablePairDefectTarget (𝒜 ℬ : Finset (Finset α)) (V : Finset α) : Prop :=
  ∃ y ∈ V, 2 * stableLowerAvoidCount 𝒜 y + #ℬ < 2 * ℬ.memberFreq y + #𝒜

lemma hasStablePairDefectTarget_def (𝒜 ℬ : Finset (Finset α)) (V : Finset α) :
    HasStablePairDefectTarget 𝒜 ℬ V ↔
      ∃ y ∈ V, 2 * stableLowerAvoidCount 𝒜 y + #ℬ < 2 * ℬ.memberFreq y + #𝒜 := by
  rfl

/-- Real-valued equivalence with the fractional target `d_𝒜(y) - f_ℬ(y) < (a - b) / 2`. -/
theorem hasStablePairDefectTarget_iff_real (𝒜 ℬ : Finset (Finset α)) (V : Finset α) :
    HasStablePairDefectTarget 𝒜 ℬ V ↔
      ∃ y ∈ V,
        (stableLowerAvoidCount 𝒜 y : ℝ) - (ℬ.memberFreq y : ℝ) < ((#𝒜 : ℝ) - (#ℬ : ℝ)) / 2 := by
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have hR : (2 * (stableLowerAvoidCount 𝒜 y : ℝ) + (#ℬ : ℝ)) <
        (2 * (ℬ.memberFreq y : ℝ) + (#𝒜 : ℝ)) := by
      exact_mod_cast h
    linarith
  · intro h
    have hR : ((2 * stableLowerAvoidCount 𝒜 y + #ℬ : ℕ) : ℝ) <
        ((2 * ℬ.memberFreq y + #𝒜 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR

private lemma memberFreq_image_insert_eq_of_notMem {ℬ : Finset (Finset α)} {w y : α}
    (hwB : ∀ B ∈ ℬ, w ∉ B) (hyw : y ≠ w) :
    (ℬ.image (insert w)).memberFreq y = ℬ.memberFreq y := by
  have himg : (ℬ.image (insert w)).filter (y ∈ ·) = (ℬ.filter (y ∈ ·)).image (insert w) := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hy⟩
      exact ⟨B, ⟨hB, (mem_insert.mp hy).resolve_left hyw⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hy⟩, rfl⟩
      exact ⟨⟨B, hB, rfl⟩, mem_insert_of_mem hy⟩
  have hinj :
      Set.InjOn (insert w) ((ℬ.filter (y ∈ ·) : Finset (Finset α)) : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hw1 : w ∉ B₁ := hwB B₁ (filter_subset _ _ (mem_coe.mp hB₁))
    have hw2 : w ∉ B₂ := hwB B₂ (filter_subset _ _ (mem_coe.mp hB₂))
    have h := congrArg (fun S : Finset α ↦ S.erase w) heq
    rwa [erase_insert hw1, erase_insert hw2] at h
  rw [memberFreq_eq_card_memSlice, memberFreq_eq_card_memSlice, Finset.memSlice_def,
    Finset.memSlice_def, himg, card_image_of_injOn hinj]

/-- No `5`-minimal counterexample in branch `(C)` can satisfy the stable-pair defect target on
its stable decomposition `(𝒜, ℬ)`. -/
theorem IsMinimalCounterexample.not_stableDefect_branchC {ℱ ℬ₀ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) (hℬ : IsMinimalCriticalJoinCover ℱ ℬ₀)
    (hcard : #ℬ₀ = 4) {w : α} (hw : groundSet ℱ \ ℬ₀.biUnion id = {w}) :
    let V := ℬ₀.biUnion id
    ¬ HasStablePairDefectTarget (stableLowerFiber ℱ V) (stableUpperFiber ℱ w) V := by
  intro V ⟨y, hyV, htarget⟩
  let 𝒜 := stableLowerFiber ℱ V
  let ℬ := stableUpperFiber ℱ w
  obtain ⟨_, _, hdisj, hunion⟩ := hmin.four_cover_decomp hℬ hcard hw
  obtain ⟨hsum, _, _, _⟩ := hmin.four_cover_card_bounds hℬ hcard hw
  have hw_mem : w ∈ groundSet ℱ \ V := hw ▸ mem_singleton_self w
  have hwV : w ∉ V := (mem_sdiff.mp hw_mem).2
  have hyw : y ≠ w := fun heq ↦ hwV (heq ▸ hyV)
  have hfreq_split : ℱ.memberFreq y = 𝒜.memberFreq y + ℬ.memberFreq y := by
    have hfilt : ℱ.memSlice y = 𝒜.memSlice y ∪ (ℬ.image (insert w)).memSlice y := by
      rw [Finset.memSlice_def, Finset.memSlice_def, Finset.memSlice_def, hunion, filter_union]
    have hdisj_slice : Disjoint (𝒜.memSlice y) ((ℬ.image (insert w)).memSlice y) := by
      rw [Finset.memSlice_def, Finset.memSlice_def]
      exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
    rw [memberFreq_eq_card_memSlice ℱ y, hfilt, card_union_of_disjoint hdisj_slice,
      ← memberFreq_eq_card_memSlice 𝒜 y,
      ← memberFreq_eq_card_memSlice (ℬ.image (insert w)) y,
      memberFreq_image_insert_eq_of_notMem (fun _ hB ↦ notMem_of_mem_stableUpperFiber hB) hyw]
  have h𝒜_split := memberFreq_add_card_avoidSlice 𝒜 y
  have hle : 2 * ℱ.memberFreq y ≤ #ℱ := hmin.two_mul_memberFreq_le y
  rw [stableLowerAvoidCount_eq_card_avoidSlice] at htarget
  change #𝒜 + #ℬ = #ℱ at hsum
  change 2 * #(avoidSlice 𝒜 y) + #ℬ < 2 * ℬ.memberFreq y + #𝒜 at htarget
  omega

/-- If every stable pair arising from a nonfull four-cover satisfies the stable-pair defect
target, then any `5`-minimal counterexample lies in branch `(A)` or branch `(B)`. -/
theorem IsMinimalCounterexample.branchA_or_branchB_of_stableDefect {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    (hdef : ∀ ℬ₀ : Finset (Finset α),
      IsMinimalCriticalJoinCover ℱ ℬ₀ → #ℬ₀ = 4 → ℬ₀.biUnion id ≠ groundSet ℱ →
        let V := ℬ₀.biUnion id
        ∀ w : α, groundSet ℱ \ V = {w} →
          HasStablePairDefectTarget (stableLowerFiber ℱ V) (stableUpperFiber ℱ w) V) :
    criticalJoinCoverNum ℱ = 3 ∨
      (criticalJoinCoverNum ℱ = 4 ∧
        ∃ ℬ₀ : Finset (Finset α),
          IsMinimalCriticalJoinCover ℱ ℬ₀ ∧ #ℬ₀ = 4 ∧ ℬ₀.biUnion id = groundSet ℱ) := by
  rcases hmin.branch_trichotomy with h3 | hB | ⟨_, ℬ₀, hℬ, hcard, hne, _⟩
  · exact Or.inl h3
  · exact Or.inr hB
  · exfalso
    obtain ⟨w, _, hw⟩ := hmin.four_cover_outside_eq_singleton hℬ hcard hne
    exact hmin.not_stableDefect_branchC hℬ hcard hw (hdef ℬ₀ hℬ hcard hne w hw)

end StableDefectTarget

/-! ### 3. Conditional height-five structure summary (`i`–`vii`) -/

section HeightFiveSummary

variable [DecidableEq α]

/-- **Structure of a `5`-minimal counterexample**: packages items `(i)`–`(vii)` for any
`5`-minimal counterexample `ℱ` (`#ℱ = 2t`, `t = #ℱ / 2`, `n = #(groundSet ℱ)`). -/
theorem IsMinimalCounterexample.height5_summary {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    (#ℱ = 2 * (#ℱ / 2) ∧ 3 ≤ #(criticalSet ℱ) ∧
        (∀ a : α, ℱ.memberFreq a ≤ #ℱ / 2) ∧
        2 * #(groundSet ℱ) - 1 ≤ #ℱ / 2) ∧
      (∀ x ∈ criticalSet ℱ, maxAvoiding ℱ x = groundSet ℱ \ {x}) ∧
      (∀ x ∈ criticalSet ℱ, ∀ y ∈ criticalSet ℱ, x ≠ y →
        doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} ∨
          ((#ℱ / 2 + 2) / 2 ≤ pairAvoidCount ℱ x y ∧
            #(groundSet ℱ) ≤ (#ℱ / 2 + 2) / 2 ∧
            #(groundSet ℱ) ≤ pairAvoidCount ℱ x y)) ∧
      (∀ x ∈ criticalSet ℱ, ∀ y ∈ criticalSet ℱ, x ≠ y →
        doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y} →
          let T := doubleAvoidTop ℱ x y
          let P := nonfullMissingSet ℱ x y
          (∀ F ∈ ℱ, F ∩ P = ∅ ∨ F ∩ P = P ∨ ∃ p ∈ P, F ∩ P = P.erase p) ∧
            ℱ = traceLayerReconstruct ℱ T P ∧
            2 * (#ℱ / 2) =
              #(traceLayerZero ℱ T) + (∑ p ∈ P, #(traceLayerAvoid ℱ T P p)) +
                #(traceLayerFull ℱ T P) ∧
            (∀ p ∈ P,
              #(traceLayerAvoid ℱ T P p) = #ℱ / 2 - #(traceLayerZero ℱ T) + deficit ℱ p) ∧
            #(traceLayerFull ℱ T P) + (#P - 2) * (#ℱ / 2) + (∑ p ∈ P, deficit ℱ p) =
              (#P - 1) * #(traceLayerZero ℱ T) ∧
            (#P - 2) * (#ℱ / 2) + 1 + (∑ p ∈ P, deficit ℱ p) ≤ (#P - 1) * #(traceLayerZero ℱ T)) ∧
      (∀ p ∈ criticalSet ℱ,
        3 ≤ matchingCount ℱ p ∧
          ∃ z ∈ groundSet ℱ, z ≠ p ∧
            2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) ∧
      (criticalJoinCoverNum ℱ = 3 ∨ criticalJoinCoverNum ℱ = 4) ∧
      (∀ ℬ₀ : Finset (Finset α),
        IsMinimalCriticalJoinCover ℱ ℬ₀ → #ℬ₀ = 4 → ℬ₀.biUnion id ≠ groundSet ℱ →
          let V := ℬ₀.biUnion id
          let 𝒜 := stableLowerFiber ℱ V
          ∃ w ∈ groundSet ℱ \ criticalSet ℱ,
            let ℬ := stableUpperFiber ℱ w
            groundSet ℱ \ V = {w} ∧
              Disjoint 𝒜 (ℬ.image (insert w)) ∧
              ℱ = 𝒜 ∪ ℬ.image (insert w) ∧
              IsStablePair 𝒜 ℬ V ∧
              #ℬ < #𝒜 ∧
              ∃ (B : Fin 4 → Finset α) (x : Fin 4 → α),
                Function.Injective B ∧ univ.image B = ℬ₀ ∧
                  (∀ i, x i ∈ criticalSet ℱ ∧ ∀ j, x i ∈ B j ↔ j = i) ∧
                  (∀ I : Finset (Fin 4), I.Nonempty →
                    coverSpan B I ∈ boolFiber 𝒜 x I ∧
                      ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I) ∧
                  (∀ I : Finset (Fin 4), familyHeight (boolFiber 𝒜 x I) ≤ #I) ∧
                  #(((univ : Finset (Fin 4)).powerset.erase ∅).image (coverSpan B)) = 15) := by
  refine ⟨⟨hmin.card_eq_two_mul_half, hmin.three_le_card_criticalSet,
      hmin.memberFreq_le_half_card, hmin.two_mul_card_groundSet_sub_one_le⟩,
    ?_, ?_, ?_, ?_, hmin.criticalJoinCoverNum_eq_three_or_four, ?_⟩
  · intro x hx
    exact hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hx
  · intro x hx y hy hxy
    rcases hmin.doubleAvoidTop_eq_sdiff_or_two_mul_le hx hy hxy with hfull | ⟨hd_half, hd_n⟩
    · exact Or.inl hfull
    · have hlb := hmin.two_mul_card_groundSet_sub_one_le
      have hn3 : 3 ≤ #(groundSet ℱ) := hmin.three_le_card_criticalSet.trans
        (card_le_card (criticalSet_subset_groundSet ℱ))
      exact Or.inr ⟨by omega, by omega, hd_n⟩
  · intro x hx y hy hxy hnonfull
    obtain ⟨h1, h2, h3, h4, _⟩ := hmin.two_mul_half_eq_sum_traceLayers hx hy hxy hnonfull
    refine ⟨fun F hF ↦ hmin.inter_nonfullMissingSet_mem_three_traces hx hy hxy hnonfull hF,
      hmin.eq_traceLayerReconstruct hx hy hxy hnonfull, h1, h2, h3, h4⟩
  · intro p hp
    exact ⟨hmin.three_le_matchingCount hp, hmin.exists_projection_witness hp⟩
  · intro ℬ₀ hℬ hcard hV
    exact hmin.four_cover_normal hℬ hcard hV

/-- **Conditional height-five structure theorem**: if an empty-set-free counterexample of height
at most five exists, then choosing a minimal counterexample `ℱ` (`#ℱ = 2t`, `n = |⋃ ℱ|`) yields
all structural conditions `(i)`–`(vii)`. -/
theorem exists_height5_summary {ℱ₀ : Finset (Finset α)} (hce : IsHeightCounterexample 5 ℱ₀) :
    ∃ ℱ : Finset (Finset α),
      IsMinimalCounterexample 5 ℱ ∧
        (#ℱ = 2 * (#ℱ / 2) ∧ 3 ≤ #(criticalSet ℱ) ∧
            (∀ a : α, ℱ.memberFreq a ≤ #ℱ / 2) ∧
            2 * #(groundSet ℱ) - 1 ≤ #ℱ / 2) ∧
          (∀ x ∈ criticalSet ℱ, maxAvoiding ℱ x = groundSet ℱ \ {x}) ∧
          (∀ x ∈ criticalSet ℱ, ∀ y ∈ criticalSet ℱ, x ≠ y →
            doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} ∨
              ((#ℱ / 2 + 2) / 2 ≤ pairAvoidCount ℱ x y ∧
                #(groundSet ℱ) ≤ (#ℱ / 2 + 2) / 2 ∧
                #(groundSet ℱ) ≤ pairAvoidCount ℱ x y)) ∧
          (∀ x ∈ criticalSet ℱ, ∀ y ∈ criticalSet ℱ, x ≠ y →
            doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y} →
              let T := doubleAvoidTop ℱ x y
              let P := nonfullMissingSet ℱ x y
              (∀ F ∈ ℱ, F ∩ P = ∅ ∨ F ∩ P = P ∨ ∃ p ∈ P, F ∩ P = P.erase p) ∧
                ℱ = traceLayerReconstruct ℱ T P ∧
                2 * (#ℱ / 2) =
                  #(traceLayerZero ℱ T) + (∑ p ∈ P, #(traceLayerAvoid ℱ T P p)) +
                    #(traceLayerFull ℱ T P) ∧
                (∀ p ∈ P,
                  #(traceLayerAvoid ℱ T P p) = #ℱ / 2 - #(traceLayerZero ℱ T) + deficit ℱ p) ∧
                #(traceLayerFull ℱ T P) + (#P - 2) * (#ℱ / 2) + (∑ p ∈ P, deficit ℱ p) =
                  (#P - 1) * #(traceLayerZero ℱ T) ∧
                (#P - 2) * (#ℱ / 2) + 1 + (∑ p ∈ P, deficit ℱ p) ≤
                  (#P - 1) * #(traceLayerZero ℱ T)) ∧
          (∀ p ∈ criticalSet ℱ,
            3 ≤ matchingCount ℱ p ∧
              ∃ z ∈ groundSet ℱ, z ≠ p ∧
                2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) ∧
          (criticalJoinCoverNum ℱ = 3 ∨ criticalJoinCoverNum ℱ = 4) ∧
          (∀ ℬ₀ : Finset (Finset α),
            IsMinimalCriticalJoinCover ℱ ℬ₀ → #ℬ₀ = 4 → ℬ₀.biUnion id ≠ groundSet ℱ →
              let V := ℬ₀.biUnion id
              let 𝒜 := stableLowerFiber ℱ V
              ∃ w ∈ groundSet ℱ \ criticalSet ℱ,
                let ℬ := stableUpperFiber ℱ w
                groundSet ℱ \ V = {w} ∧
                  Disjoint 𝒜 (ℬ.image (insert w)) ∧
                  ℱ = 𝒜 ∪ ℬ.image (insert w) ∧
                  IsStablePair 𝒜 ℬ V ∧
                  #ℬ < #𝒜 ∧
                  ∃ (B : Fin 4 → Finset α) (x : Fin 4 → α),
                    Function.Injective B ∧ univ.image B = ℬ₀ ∧
                      (∀ i, x i ∈ criticalSet ℱ ∧ ∀ j, x i ∈ B j ↔ j = i) ∧
                      (∀ I : Finset (Fin 4), I.Nonempty →
                        coverSpan B I ∈ boolFiber 𝒜 x I ∧
                          ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I) ∧
                      (∀ I : Finset (Fin 4), familyHeight (boolFiber 𝒜 x I) ≤ #I) ∧
                      #(((univ : Finset (Fin 4)).powerset.erase ∅).image (coverSpan B)) = 15) := by
  obtain ⟨ℱ, hmin⟩ := exists_isMinimalCounterexample_of_isHeightCounterexample hce
  exact ⟨ℱ, hmin, hmin.height5_summary⟩

end HeightFiveSummary

/-! ### 4. Corollaries in `Finset.FranklUnionClosedFor` -/

section FranklConjectureCorollaries

variable [DecidableEq α]

/-- Height-four Frankl conjecture in the canonical predicate `Finset.FranklUnionClosedFor`
(allowing both empty-set-free families and families containing `∅`). -/
theorem franklUnionClosedFor_of_height_le_four {ℱ : Finset (Finset α)}
    (hh : familyHeight ℱ ≤ 4) :
    ℱ.FranklUnionClosedFor := by
  rw [Finset.franklUnionClosedFor_iff]
  intro huc ⟨A₀, hA₀, hA₀ne⟩
  rw [Finset.hasAbundantElement_iff]
  by_cases hem : ∅ ∈ ℱ
  · have hnt : ℱ ≠ {∅} := fun heq ↦ by
      rw [heq, mem_singleton] at hA₀
      exact hA₀ne.ne_empty hA₀
    simpa [groundSet_def] using
      exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five
        huc hem hnt (by omega)
  · have hef : IsEmptyFree ℱ := (isEmptyFree_iff_empty_notMem ℱ).mpr hem
    obtain ⟨x, hx, hgt⟩ := exists_two_mul_memberFreq_gt_of_familyHeight_le_four
      huc ⟨A₀, hA₀⟩ hef hh
    exact ⟨x, (groundSet_def ℱ) ▸ hx, by omega⟩

/-- Height-five bottom-element corollary in the canonical predicate
`Finset.FranklUnionClosedFor`. -/
theorem franklUnionClosedFor_of_empty_mem_of_height_le_five {ℱ : Finset (Finset α)}
    (hem : ∅ ∈ ℱ) (hh : familyHeight ℱ ≤ 5) :
    ℱ.FranklUnionClosedFor := by
  rw [Finset.franklUnionClosedFor_iff]
  intro huc ⟨A₀, hA₀, hA₀ne⟩
  rw [Finset.hasAbundantElement_iff]
  have hnt : ℱ ≠ {∅} := fun heq ↦ by
    rw [heq, mem_singleton] at hA₀
    exact hA₀ne.ne_empty hA₀
  simpa [groundSet_def] using
    exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five
      huc hem hnt hh

end FranklConjectureCorollaries

/-! ### 5. Non-vacuity witnesses for critical join-covers and stable pairs -/

section StructuralWitnesses

/-- Concrete empty-set-free union-closed family `{{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}` on
`Fin 4` with critical set `{2, 3}` and minimal critical join-cover `{{0, 1, 2}, {0, 1, 3}}`. -/
def exampleJoinCoverFamily : Finset (Finset (Fin 4)) :=
  {{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}

lemma isUnionClosed_exampleJoinCoverFamily : exampleJoinCoverFamily.IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  revert A B hA hB
  decide

lemma criticalSet_exampleJoinCoverFamily :
    criticalSet exampleJoinCoverFamily = ({2, 3} : Finset (Fin 4)) := by
  decide

lemma isMinimalCriticalJoinCover_exampleJoinCoverFamily :
    IsMinimalCriticalJoinCover exampleJoinCoverFamily
      ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · decide
  · decide
  · intro ℬ' hss hcov
    have h2K : (2 : Fin 4) ∈ criticalSet exampleJoinCoverFamily := by decide
    have h3K : (3 : Fin 4) ∈ criticalSet exampleJoinCoverFamily := by decide
    obtain ⟨B2, hB2, h2B2⟩ := mem_biUnion.mp (hcov.2 h2K)
    obtain ⟨B3, hB3, h3B3⟩ := mem_biUnion.mp (hcov.2 h3K)
    have hB2_eq : B2 = {0, 1, 2} := by
      rcases mem_insert.mp (hss.subset hB2) with rfl | h
      · rfl
      · rw [mem_singleton.mp h] at h2B2; exact absurd h2B2 (by decide)
    have hB3_eq : B3 = {0, 1, 3} := by
      rcases mem_insert.mp (hss.subset hB3) with rfl | h
      · exact absurd h3B3 (by decide)
      · exact mem_singleton.mp h
    refine hss.not_subset fun B hB ↦ ?_
    rcases mem_insert.mp hB with rfl | hB'
    · exact hB2_eq ▸ hB2
    · rw [mem_singleton.mp hB']
      exact hB3_eq ▸ hB3

lemma criticalJoinCoverNum_exampleJoinCoverFamily :
    criticalJoinCoverNum exampleJoinCoverFamily = 2 := by
  apply le_antisymm
  · have hle := criticalJoinCoverNum_le_card isMinimalCriticalJoinCover_exampleJoinCoverFamily.1
    simpa [show (#({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4)))) = 2 by decide] using hle
  · rw [criticalJoinCoverNum_def]
    refine le_csInf ?_ ?_
    · exact ⟨2, {{0, 1, 2}, {0, 1, 3}},
        isMinimalCriticalJoinCover_exampleJoinCoverFamily.1, by decide⟩
    · rintro s ⟨ℬ, hℬ, rfl⟩
      have h2 : (2 : Fin 4) ∈ criticalSet exampleJoinCoverFamily := by
        rw [criticalSet_exampleJoinCoverFamily]
        decide
      have h3 : (3 : Fin 4) ∈ criticalSet exampleJoinCoverFamily := by
        rw [criticalSet_exampleJoinCoverFamily]
        decide
      obtain ⟨B2, hB2, h2B2⟩ := mem_biUnion.mp (hℬ.2 h2)
      obtain ⟨B3, hB3, h3B3⟩ := mem_biUnion.mp (hℬ.2 h3)
      have hJ : ∀ B ∈ joinIrreducibles exampleJoinCoverFamily,
          ¬ ((2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∈ B) := by
        decide
      have hne : B2 ≠ B3 := fun heq ↦ hJ B2 (hℬ.1 hB2) ⟨h2B2, heq ▸ h3B3⟩
      have hsub : ({B2, B3} : Finset (Finset (Fin 4))) ⊆ ℬ := by
        intro B hB
        rcases mem_insert.mp hB with rfl | hB'
        · exact hB2
        · exact (mem_singleton.mp hB') ▸ hB3
      have hcard2 : #({B2, B3} : Finset (Finset (Fin 4))) = 2 := by
        rw [card_insert_of_notMem (by simp [hne]), card_singleton]
      exact hcard2 ▸ card_le_card hsub

/-- Concrete stable lower fiber `{{0}, {1}, {0, 1}}` on `{0, 1} ⊆ Fin 3`. -/
def exampleStableLower : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {0, 1}}

/-- Concrete stable upper fiber `{{0, 1}}` on `{0, 1} ⊆ Fin 3`. -/
def exampleStableUpper : Finset (Finset (Fin 3)) :=
  {{0, 1}}

/-- Concrete witness of a stable pair `(𝒜, ℬ)` on `{0, 1} ⊆ Fin 3` with `#ℬ < #𝒜` and
satisfying `HasStablePairDefectTarget`. -/
lemma exampleStablePair_witness :
    IsStablePair exampleStableLower exampleStableUpper ({0, 1} : Finset (Fin 3)) ∧
      #exampleStableUpper < #exampleStableLower ∧
      HasStablePairDefectTarget exampleStableLower exampleStableUpper
        ({0, 1} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, 0, by decide, by decide⟩
  · rw [isStablePair_def]
    decide
  · decide

end StructuralWitnesses

end Papers.arxiv_2608_25147
