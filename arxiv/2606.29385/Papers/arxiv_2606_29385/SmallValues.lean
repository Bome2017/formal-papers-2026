module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29385.Defs
public import Papers.arxiv_2606_29385.LayeredBound
public import Papers.arxiv_2606_29385.FixedLength
public import Papers.arxiv_2606_29385.InversionCover

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 1 Remark & Section 2.6 (Part 1): Total Chain Counts and Upper Bounds for Small $N(n, 2)$

This module formalizes:

1. **Total $r$-chain count bounds (`chain_covers.tex:156`)**:
   - `card_strictChains_le_pow`: $T(n, r) \le (r + 1)^n$.
   - `pow_le_card_strictChains_add` and `pow_sub_le_card_strictChains`:
     $(r + 1)^n - (r + 1) r^n \le T(n, r)$.
2. **Small exact values and upper bound for $r = 2$ (`chain_covers.tex:441-458`)**:
   - `chainCoverNumber_1_2` ($N(1, 2) = 1$), `chainCoverNumber_2_2` ($N(2, 2) = 2$),
     `chainCoverNumber_3_2` ($N(3, 2) = 6$), `chainCoverNumber_4_2` ($N(4, 2) = 12$).
   - `chainCoverNumber_5_2_le`: $N(5, 2) \le 31$, witnessed by an explicit 31-permutation cover.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2606_29385

/-! ### 1. Total $r$-chain count $T(n, r)$ bounds (`chain_covers.tex:156`) -/

private def strictChainOfColoring {n r : ℕ} (f : Fin n → Fin (r + 1)) :
    Finset (Finset (Fin n)) :=
  univ.image fun j : Fin r ↦ univ.filter fun x : Fin n ↦ (f x).1 ≤ j.1

private lemma strictChainOfColoring_surj {n r : ℕ} {D : Finset (Finset (Fin n))}
    (hD : D ∈ strictChains n r) :
    ∃ f : Fin n → Fin (r + 1),
      (∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1) ∧
      strictChainOfColoring f = D := by
  rcases mem_strictChains_iff.mp hD with ⟨hDchain, hDcard⟩
  let f : Fin n → Fin (r + 1) := fun x ↦
    ⟨gapIndexOfChain D x, lt_of_le_of_lt (gapIndexOfChain_le_card D x) (by omega)⟩
  let _ : LinearOrder D :=
    { le := fun A B ↦ A.1 ⊆ B.1
      le_refl := fun _ ↦ Subset.rfl
      le_trans := fun _ _ _ ↦ Subset.trans
      le_antisymm := fun A B h1 h2 ↦ Subtype.ext (Subset.antisymm h1 h2)
      le_total := fun A B ↦ by
        by_cases h : A = B
        · left; subst h; exact Subset.rfl
        · exact isBooleanChain_iff_forall.mp hDchain A.1 A.2 B.1 B.2
            (fun heq ↦ h (Subtype.ext heq))
      toDecidableLE := fun A B ↦ inferInstanceAs (Decidable (A.1 ⊆ B.1)) }
  have hcard : Fintype.card D = r := by rw [Fintype.card_coe, hDcard]
  let e : Fin r ≃o D := Fintype.orderIsoFinOfCardEq D hcard
  have hsublevel : ∀ j : Fin r,
      (univ.filter fun x : Fin n ↦ (f x).1 ≤ j.1) = (e j).1 := by
    intro j
    ext x
    simp only [mem_filter, mem_univ, true_and, f, gapIndexOfChain_def]
    have hset : (D.filter fun A ↦ x ∉ A) =
        (univ.filter fun k : Fin r ↦ x ∉ (e k).1).image (fun k ↦ (e k).1) := by
      ext A
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hAD, hxA⟩
        exact ⟨e.symm ⟨A, hAD⟩, by simpa using hxA, by simp⟩
      · rintro ⟨k, hxk, rfl⟩
        exact ⟨(e k).2, hxk⟩
    have hinj : Function.Injective (fun k : Fin r ↦ (e k).1) :=
      fun k₁ k₂ h ↦ e.injective (Subtype.ext h)
    rw [hset, card_image_of_injective _ hinj]
    by_cases hx : x ∈ (e j).1
    · simp only [hx, iff_true]
      have hsub : (univ.filter fun k : Fin r ↦ x ∉ (e k).1) ⊆
          univ.filter fun k : Fin r ↦ k.1 < j.1 := by
        intro k hk
        rw [mem_filter] at hk ⊢
        refine ⟨mem_univ _, ?_⟩
        by_contra hge
        have hjk : j ≤ k := by change j.1 ≤ k.1; omega
        have hsub' : (e j).1 ⊆ (e k).1 := e.monotone hjk
        exact hk.2 (hsub' hx)
      calc
        #(univ.filter fun k : Fin r ↦ x ∉ (e k).1)
            ≤ #(univ.filter fun k : Fin r ↦ k.1 < j.1) := card_le_card hsub
        _ = j.1 := by rw [Fin.card_filter_val_lt, Nat.min_eq_right (le_of_lt j.isLt)]
    · simp only [hx, iff_false, not_le]
      have hsup : (univ.filter fun k : Fin r ↦ k.1 ≤ j.1) ⊆
          univ.filter fun k : Fin r ↦ x ∉ (e k).1 := by
        intro k hk
        rw [mem_filter] at hk ⊢
        refine ⟨mem_univ _, fun hxk ↦ hx ?_⟩
        have hkj : k ≤ j := hk.2
        have hsub' : (e k).1 ⊆ (e j).1 := e.monotone hkj
        exact hsub' hxk
      have hcard_le : #(univ.filter fun k : Fin r ↦ k.1 ≤ j.1) = j.1 + 1 := by
        have heq : (univ.filter fun k : Fin r ↦ k.1 ≤ j.1) =
            univ.filter fun k : Fin r ↦ k.1 < j.1 + 1 := by
          ext k; simp
        rw [heq, Fin.card_filter_val_lt, Nat.min_eq_right j.isLt]
      have hle := card_le_card hsup
      omega
  refine ⟨f, ?_, ?_⟩
  · intro j hj
    let jPrev : Fin r := ⟨j.1 - 1, by omega⟩
    have hlt : jPrev < j := by change j.1 - 1 < j.1; omega
    have hssub : (e jPrev).1 ⊂ (e j).1 := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨e.monotone (le_of_lt hlt), fun heq ↦ ne_of_lt hlt (e.injective (Subtype.ext heq))⟩
    rcases Finset.exists_of_ssubset hssub with ⟨x, hxj, hxjPrev⟩
    refine ⟨x, ?_⟩
    have h1 : (f x).1 ≤ j.1 := by
      have hx' : x ∈ univ.filter fun y : Fin n ↦ (f y).1 ≤ j.1 := by rw [hsublevel j]; exact hxj
      exact (mem_filter.mp hx').2
    have h2 : ¬ (f x).1 ≤ jPrev.1 := by
      intro hle
      have hx' : x ∈ univ.filter fun y : Fin n ↦ (f y).1 ≤ jPrev.1 :=
        mem_filter.mpr ⟨mem_univ _, hle⟩
      rw [hsublevel jPrev] at hx'
      exact hxjPrev hx'
    have : jPrev.1 = j.1 - 1 := rfl
    omega
  · ext A
    simp only [strictChainOfColoring, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hsublevel j]
      exact (e j).2
    · intro hA
      exact ⟨e.symm ⟨A, hA⟩, by rw [hsublevel, OrderIso.apply_symm_apply]⟩

private lemma strictChainOfColoring_mem_of_surj {n r : ℕ} (f : Fin n → Fin (r + 1))
    (hsurj : ∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1) :
    strictChainOfColoring f ∈ strictChains n r := by
  rw [mem_strictChains_iff]
  have hmono : StrictMono (fun j : Fin r ↦ univ.filter fun x : Fin n ↦ (f x).1 ≤ j.1) := by
    intro j₁ j₂ hlt
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, le_trans hx.2 (le_of_lt hlt)⟩
    · have hj₂pos : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
      rcases hsurj j₂ hj₂pos with ⟨x, hfx⟩
      have hx2 : x ∈ univ.filter fun y : Fin n ↦ (f y).1 ≤ j₂.1 :=
        mem_filter.mpr ⟨mem_univ _, le_of_eq hfx⟩
      dsimp only at heq
      rw [← heq, mem_filter] at hx2
      have : j₁.1 < j₂.1 := hlt
      omega
  refine ⟨?_, ?_⟩
  · rw [isBooleanChain_iff_forall]
    intro A hA B hB _
    rcases mem_image.mp hA with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hB with ⟨j₂, _, rfl⟩
    rcases le_total j₁ j₂ with h | h
    · exact Or.inl (hmono.monotone h)
    · exact Or.inr (hmono.monotone h)
  · rw [strictChainOfColoring, card_image_of_injective _ hmono.injective, Finset.card_univ,
      Fintype.card_fin]

private lemma strictChainOfColoring_injOn {n r : ℕ} :
    Set.InjOn (strictChainOfColoring (n := n) (r := r))
      {f : Fin n → Fin (r + 1) | ∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1} := by
  intro f₁ hf₁ f₂ hf₂ heq
  have hmono : ∀ (f : Fin n → Fin (r + 1)),
      (∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1) →
      StrictMono (fun j : Fin r ↦ #(univ.filter fun x : Fin n ↦ (f x).1 ≤ j.1)) := by
    intro f hf j₁ j₂ hlt
    have hssub : (univ.filter fun x : Fin n ↦ (f x).1 ≤ j₁.1) ⊂
        (univ.filter fun x : Fin n ↦ (f x).1 ≤ j₂.1) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hx).2 (le_of_lt hlt)⟩,
        fun h' ↦ ?_⟩
      rcases hf j₂ (lt_of_le_of_lt (Nat.zero_le _) hlt) with ⟨x, hfx⟩
      have hx2 : x ∈ univ.filter fun y : Fin n ↦ (f y).1 ≤ j₂.1 :=
        mem_filter.mpr ⟨mem_univ _, le_of_eq hfx⟩
      rw [← h', mem_filter] at hx2
      have : j₁.1 < j₂.1 := hlt
      omega
    exact card_lt_card hssub
  have hlevel_eq : ∀ j : Fin r,
      (univ.filter fun x : Fin n ↦ (f₁ x).1 ≤ j.1) =
        univ.filter fun x : Fin n ↦ (f₂ x).1 ≤ j.1 := by
    intro j
    have hmem : (univ.filter fun x : Fin n ↦ (f₁ x).1 ≤ j.1) ∈ strictChainOfColoring f₂ := by
      rw [← heq]
      exact mem_image_of_mem _ (mem_univ j)
    rcases mem_image.mp hmem with ⟨j', _, hj'⟩
    suffices hjj' : j' = j by subst hjj'; exact hj'.symm
    have hlt_card : ∀ (f : Fin n → Fin (r + 1)) (hf : ∀ j : Fin r, 0 < j.1 → ∃ x, (f x).1 = j.1)
        (k : Fin r),
        #((strictChainOfColoring f).filter fun A ↦
            #A < #(univ.filter fun x : Fin n ↦ (f x).1 ≤ k.1)) = k.1 := by
      intro f hf k
      have hfilt : ((strictChainOfColoring f).filter fun A ↦
            #A < #(univ.filter fun x : Fin n ↦ (f x).1 ≤ k.1)) =
          (univ.filter fun i : Fin r ↦ i.1 < k.1).image
            (fun i : Fin r ↦ univ.filter fun x : Fin n ↦ (f x).1 ≤ i.1) := by
        ext A
        simp only [strictChainOfColoring, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, rfl⟩, hlt⟩
          refine ⟨i, ?_, rfl⟩
          exact (hmono f hf).lt_iff_lt.mp hlt
        · rintro ⟨i, hilt, rfl⟩
          exact ⟨⟨i, rfl⟩, hmono f hf hilt⟩
      rw [hfilt, card_image_of_injective _ (fun i₁ i₂ h ↦ (hmono f hf).injective (congrArg _ h)),
        Fin.card_filter_val_lt, Nat.min_eq_right (le_of_lt k.isLt)]
    have h1 := hlt_card f₁ hf₁ j
    have h2 := hlt_card f₂ hf₂ j'
    rw [heq, ← hj'] at h1
    exact Fin.ext (h2.symm.trans h1)
  funext x
  apply Fin.ext
  by_contra hne
  wlog hlt : (f₁ x).1 < (f₂ x).1 generalizing f₁ f₂
  · exact this hf₂ hf₁ heq.symm (fun j ↦ (hlevel_eq j).symm) (Ne.symm hne) (by omega)
  have hlt_r : (f₁ x).1 < r := by have := (f₂ x).isLt; omega
  let j : Fin r := ⟨(f₁ x).1, hlt_r⟩
  have hx1 : x ∈ univ.filter fun y : Fin n ↦ (f₁ y).1 ≤ j.1 :=
    mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  rw [hlevel_eq j, mem_filter] at hx1
  have : (f₂ x).1 ≤ (f₁ x).1 := hx1.2
  omega

/-- Upper bound on the total number of strict $r$-chains in $B_n$ (`chain_covers.tex:156`):
$T(n, r) \le (r + 1)^n$. -/
theorem card_strictChains_le_pow (n r : ℕ) :
    #(strictChains n r) ≤ (r + 1) ^ n := by
  let S : Finset (Fin n → Fin (r + 1)) :=
    univ.filter fun f ↦ ∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1
  have himg : S.image strictChainOfColoring = strictChains n r := by
    ext D
    simp only [mem_image, S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact strictChainOfColoring_mem_of_surj f hf
    · exact strictChainOfColoring_surj
  rw [← himg]
  calc
    #(S.image strictChainOfColoring) ≤ #S := card_image_le
    _ ≤ #(univ : Finset (Fin n → Fin (r + 1))) := card_filter_le _ _
    _ = (r + 1) ^ n := by simp [Fintype.card_pi]

/-- Lower bound on the total number of strict $r$-chains in $B_n$ (`chain_covers.tex:156`):
$(r + 1)^n \le T(n, r) + (r + 1) r^n$ (and hence $(r + 1)^n - (r + 1) r^n \le T(n, r)$). -/
theorem pow_le_card_strictChains_add (n r : ℕ) :
    (r + 1) ^ n ≤ #(strictChains n r) + (r + 1) * r ^ n := by
  let S : Finset (Fin n → Fin (r + 1)) :=
    univ.filter fun f ↦ ∀ j : Fin r, 0 < j.1 → ∃ x : Fin n, (f x).1 = j.1
  have hcardS : #S = #(strictChains n r) := by
    have himg : S.image strictChainOfColoring = strictChains n r := by
      ext D
      simp only [mem_image, S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact strictChainOfColoring_mem_of_surj f hf
      · exact strictChainOfColoring_surj
    rw [← himg, card_image_of_injOn]
    intro f₁ hf₁ f₂ hf₂ heq
    exact strictChainOfColoring_injOn (mem_filter.mp hf₁).2 (mem_filter.mp hf₂).2 heq
  let bad (k : Fin (r + 1)) : Finset (Fin n → Fin (r + 1)) :=
    univ.filter fun f ↦ ∀ x : Fin n, f x ≠ k
  have hbad_card : ∀ k : Fin (r + 1), #(bad k) = r ^ n := by
    intro k
    have hbij : #(bad k) = #(univ : Finset (Fin n → {y : Fin (r + 1) // y ≠ k})) := by
      refine card_bij (fun f hf x ↦ ⟨f x, (mem_filter.mp hf).2 x⟩)
        (fun _ _ ↦ mem_univ _)
        (fun f₁ _ f₂ _ h ↦ funext fun x ↦ congrArg Subtype.val (congrFun h x))
        (fun g _ ↦ ⟨fun x ↦ (g x).1, mem_filter.mpr ⟨mem_univ _, fun x ↦ (g x).2⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_pi]
    have hsub : Fintype.card {y : Fin (r + 1) // y ≠ k} = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    simp [hsub]
  have hcov : (univ : Finset (Fin n → Fin (r + 1))) ⊆ S ∪ univ.biUnion bad := by
    intro f _
    by_cases hf : f ∈ S
    · exact mem_union_left _ hf
    · refine mem_union_right _ ?_
      rw [mem_biUnion]
      simp only [S, mem_filter, mem_univ, true_and] at hf
      push Not at hf
      rcases hf with ⟨j, _, hmiss⟩
      refine ⟨⟨j.1, lt_trans j.isLt (Nat.lt_succ_self r)⟩, mem_univ _, ?_⟩
      rw [mem_filter]
      exact ⟨mem_univ _, fun x hfx ↦ hmiss x (congrArg Fin.val hfx)⟩
  have hle : (r + 1) ^ n ≤ #S + #(univ.biUnion bad) := by
    calc
      (r + 1) ^ n = #(univ : Finset (Fin n → Fin (r + 1))) := by simp [Fintype.card_pi]
      _ ≤ #(S ∪ univ.biUnion bad) := card_le_card hcov
      _ ≤ #S + #(univ.biUnion bad) := card_union_le _ _
  have hunion_le : #(univ.biUnion bad) ≤ (r + 1) * r ^ n := by
    calc
      #(univ.biUnion bad) ≤ ∑ k : Fin (r + 1), #(bad k) := card_biUnion_le
      _ = ∑ _k : Fin (r + 1), r ^ n := sum_congr rfl fun k _ ↦ hbad_card k
      _ = (r + 1) * r ^ n := by rw [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Natural-number subtraction form of `pow_le_card_strictChains_add` (`chain_covers.tex:156`):
$(r + 1)^n - (r + 1) r^n \le T(n, r)$. -/
theorem pow_sub_le_card_strictChains (n r : ℕ) :
    (r + 1) ^ n - (r + 1) * r ^ n ≤ #(strictChains n r) := by
  have h := pow_le_card_strictChains_add n r
  omega

/-! ### 2. Small values of $N(n, 2)$ for $1 \le n \le 4$ (`chain_covers.tex:449-458`) -/

private theorem chainCoverNumber_le_factorial (n r : ℕ) :
    chainCoverNumber n r ≤ n.factorial := by
  have hcov : IsPermChainCover n r univ := by
    rw [isPermChainCover_iff]
    intro D hD
    exact ⟨extendChainToPerm D, mem_univ _,
      (mem_strictChains_iff.mp hD).1.chainCovers_maximalChainOfPerm_extendChainToPerm⟩
  calc
    chainCoverNumber n r ≤ #(univ : Finset (Equiv.Perm (Fin n))) :=
      chainCoverNumber_le_of_isPermChainCover hcov
    _ = n.factorial := by simp [Fintype.card_perm]

/-- Table value (`chain_covers.tex:455`): $N(1, 2) = 1$. -/
theorem chainCoverNumber_1_2 : chainCoverNumber 1 2 = 1 := by
  apply le_antisymm
  · exact (chainCoverNumber_le_factorial 1 2).trans (by decide)
  · have h := layeredMax_le_chainCoverNumber 1 2
    rw [layeredMax_1_2] at h
    exact h

/-- Table value (`chain_covers.tex:455`): $N(2, 2) = 2$. -/
theorem chainCoverNumber_2_2 : chainCoverNumber 2 2 = 2 := by
  apply le_antisymm
  · exact (chainCoverNumber_le_factorial 2 2).trans (by decide)
  · have h := layeredMax_le_chainCoverNumber 2 2
    rw [layeredMax_2_2] at h
    exact h

/-- Table value (`chain_covers.tex:455`): $N(3, 2) = 6$. -/
theorem chainCoverNumber_3_2 : chainCoverNumber 3 2 = 6 := by
  apply le_antisymm
  · exact (chainCoverNumber_le_factorial 3 2).trans (by decide)
  · have h := layeredMax_le_chainCoverNumber 3 2
    rw [layeredMax_3_2] at h
    exact h

/-- Table value (`chain_covers.tex:455`): $N(4, 2) = 12$. -/
theorem chainCoverNumber_4_2 : chainCoverNumber 4 2 = 12 := by
  have h := chainCoverNumber_sub_two (n := 4) (by omega)
  exact h.trans (by decide)

/-! ### 3. Upper bound $N(5, 2) \le 31$ via an explicit 31-permutation cover -/

private def explicitCover52Lists : List (List (Fin 5)) :=
  [ [0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [2, 0, 1, 4, 3],
    [0, 2, 3, 1, 4], [2, 0, 4, 3, 1], [0, 3, 1, 4, 2], [3, 0, 2, 1, 4],
    [0, 3, 4, 2, 1], [0, 4, 1, 2, 3], [0, 4, 2, 3, 1], [4, 0, 3, 1, 2],
    [1, 2, 0, 3, 4], [2, 1, 3, 4, 0], [1, 2, 4, 0, 3], [3, 1, 0, 2, 4],
    [1, 3, 2, 4, 0], [3, 1, 4, 0, 2], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3],
    [1, 4, 3, 2, 0], [2, 3, 0, 1, 4], [3, 2, 1, 0, 4], [3, 2, 4, 1, 0],
    [4, 2, 0, 1, 3], [2, 4, 1, 3, 0], [2, 4, 3, 0, 1], [3, 4, 0, 1, 2],
    [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [3, 2, 0, 4, 1] ]

private noncomputable def listToPerm5 (l : List (Fin 5)) : Equiv.Perm (Fin 5) :=
  if h : (l.length = 5 ∧ l.Nodup) then
    Equiv.ofBijective (fun i : Fin 5 ↦ l.get ⟨i.1, h.1.symm ▸ i.isLt⟩)
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hget := (List.Nodup.get_inj_iff h.2).mp hij
        exact Fin.ext (by simpa using congrArg Fin.val hget))
  else 1

private def maskCoversChain (l : List (Fin 5)) (a b : Fin 32) : Bool :=
  let pref := fun k : Nat ↦
    (l.take k).foldl (fun acc x ↦ acc ||| (1 <<< x.1)) 0
  let prefs := (List.range 6).map pref
  prefs.contains a.1 && prefs.contains b.1

private lemma maskCoversChain_all :
    (List.finRange 32).all (fun a ↦
      (List.finRange 32).all (fun b ↦
        if (a.1 &&& b.1) == a.1 && a.1 != b.1 then
          explicitCover52Lists.any (fun l ↦ maskCoversChain l a b)
        else true)) = true := by
  decide

private lemma explicitCover52Lists_valid :
    explicitCover52Lists.all (fun l ↦ l.length == 5 && l.Nodup) = true := by
  decide

private def finsetToMask5 (A : Finset (Fin 5)) : Fin 32 :=
  ⟨∑ x ∈ A, 2 ^ x.1, by
    have hle : ∑ x ∈ A, 2 ^ x.1 ≤ ∑ x : Fin 5, 2 ^ x.1 :=
      sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have htot : (∑ x : Fin 5, 2 ^ x.1) = 31 := by decide
    omega⟩

private lemma testBit_finsetToMask5 (A : Finset (Fin 5)) (x : Fin 5) :
    (finsetToMask5 A).1.testBit x.1 = decide (x ∈ A) := by
  revert A x
  decide

private lemma mask_subset_iff (A B : Finset (Fin 5)) :
    ((finsetToMask5 A).1 &&& (finsetToMask5 B).1) = (finsetToMask5 A).1 ↔ A ⊆ B := by
  revert A B
  decide

private lemma finsetToMask5_injective : Function.Injective finsetToMask5 := by
  intro A B h
  ext x
  have hb := congrArg (fun m : Fin 32 ↦ m.1.testBit x.1) h
  simpa [testBit_finsetToMask5] using hb

private lemma foldl_or_eq_finsetToMask5 (l : List (Fin 5)) (hl : l.length = 5 ∧ l.Nodup)
    (k : ℕ) (hk : k ≤ 5) :
    (l.take k).foldl (fun acc x ↦ acc ||| (1 <<< x.1)) 0 =
      (finsetToMask5 (initialSegmentOfPerm (listToPerm5 l) k)).1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hfold : ∀ (xs : List (Fin 5)) (acc : ℕ),
      (xs.foldl (fun a x ↦ a ||| (1 <<< x.1)) acc).testBit i =
        (acc.testBit i || xs.any fun x ↦ decide (x.1 = i)) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft,
        List.any_cons, Bool.or_assoc]
      congr 1
      by_cases hy : y.1 = i
      · subst hy; simp
      · have hne : decide (y.1 = i) = false := decide_eq_false hy
        rw [hne]
        by_cases hle : y.1 ≤ i
        · have hne' : i - y.1 ≠ 0 := by omega
          have h1 : Nat.testBit 1 (i - y.1) = false := by
            cases hsub : i - y.1 with
            | zero => exact False.elim (hne' hsub)
            | succ m => rw [Nat.testBit_succ]; simp
          simp [hle, h1]
        · simp [hle]
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < 5
  · let x : Fin 5 := ⟨i, hi⟩
    have hx : x.1 = i := rfl
    rw [← hx, testBit_finsetToMask5]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, mem_initialSegmentOfPerm_iff]
    constructor
    · rintro ⟨y, hy, hyi⟩
      have hyeq : y = x := Fin.ext (decide_eq_true_eq.mp hyi)
      subst hyeq
      rw [List.mem_iff_get] at hy
      rcases hy with ⟨idx, hidx⟩
      have hlt_k : idx.1 < k := lt_of_lt_of_le idx.isLt (List.length_take_le k l)
      let pos : Fin 5 := ⟨idx.1, by omega⟩
      have hperm : listToPerm5 l pos = x := by
        simp only [listToPerm5, hl, and_self, ↓reduceDIte, Equiv.ofBijective_apply]
        have hget : l.get ⟨pos.1, hl.1.symm ▸ pos.isLt⟩ = (l.take k).get idx := by
          simp [pos, List.get_eq_getElem]
        exact hget.trans hidx
      have hsymm : (listToPerm5 l).symm x = pos := by
        rw [Equiv.symm_apply_eq]
        exact hperm.symm
      rw [hsymm]
      exact hlt_k
    · intro hlt
      let pos := (listToPerm5 l).symm x
      have hpos_lt : pos.1 < k := hlt
      have hlen_take : (l.take k).length = k := by rw [List.length_take, hl.1]; omega
      refine ⟨x, ?_, by simp⟩
      rw [List.mem_iff_get]
      refine ⟨⟨pos.1, hlen_take.symm ▸ hpos_lt⟩, ?_⟩
      have hperm : listToPerm5 l pos = x := Equiv.apply_symm_apply _ _
      simp only [listToPerm5, hl, and_self, ↓reduceDIte, Equiv.ofBijective_apply] at hperm
      simpa [List.get_eq_getElem] using hperm
  · have h1 : ((l.take k).any fun x : Fin 5 ↦ decide (x.1 = i)) = false := by
      rw [List.any_eq_false]
      intro x _
      simp [show x.1 ≠ i by have := x.isLt; omega]
    have h2 : (finsetToMask5 (initialSegmentOfPerm (listToPerm5 l) k)).1.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hlt32 : (finsetToMask5 (initialSegmentOfPerm (listToPerm5 l) k)).1 < 32 :=
        (finsetToMask5 _).isLt
      have hpow : 32 ≤ 2 ^ i := by
        calc
          32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [h1, h2]

/-- Upper bound (`chain_covers.tex:447, 455`): $N(5, 2) \le 31$, witnessed by an explicit family of
31 permutations of $[5]$. -/
theorem chainCoverNumber_5_2_le : chainCoverNumber 5 2 ≤ 31 := by
  let ℱ : Finset (Equiv.Perm (Fin 5)) := (explicitCover52Lists.map listToPerm5).toFinset
  have hcard : #ℱ ≤ 31 := by
    calc
      #ℱ ≤ (explicitCover52Lists.map listToPerm5).length := List.toFinset_card_le _
      _ = 31 := by decide
  have hcov : IsPermChainCover 5 2 ℱ := by
    rw [isPermChainCover_iff]
    intro D hD
    rcases mem_strictChains_iff.mp hD with ⟨hDchain, hDcard⟩
    rcases card_eq_two.mp hDcard with ⟨A, B, hABne, rfl⟩
    have hcomp : A ⊆ B ∨ B ⊆ A :=
      isBooleanChain_iff_forall.mp hDchain A (by simp) B (by simp) hABne
    wlog hAB : A ⊆ B generalizing A B
    · have hBA : B ⊆ A := hcomp.resolve_left hAB
      have hpair : ({A, B} : Finset (Finset (Fin 5))) = {B, A} := pair_comm A B
      have hD' : ({B, A} : Finset (Finset (Fin 5))) ∈ strictChains 5 2 := hpair ▸ hD
      rw [hpair]
      exact this B A hABne.symm hD' (mem_strictChains_iff.mp hD').1 (mem_strictChains_iff.mp hD').2
        (Or.inl hBA) hBA
    have hall := maskCoversChain_all
    rw [List.all_eq_true] at hall
    have hall_a := hall (finsetToMask5 A) (List.mem_finRange _)
    rw [List.all_eq_true] at hall_a
    have hall_ab := hall_a (finsetToMask5 B) (List.mem_finRange _)
    have hcond : (((finsetToMask5 A).1 &&& (finsetToMask5 B).1) == (finsetToMask5 A).1 &&
        (finsetToMask5 A).1 != (finsetToMask5 B).1) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨(mask_subset_iff A B).mpr hAB,
        fun heq ↦ hABne (finsetToMask5_injective (Fin.ext heq))⟩
    simp only [hcond, ↓reduceIte, List.any_eq_true] at hall_ab
    rcases hall_ab with ⟨l, hlmem, hmc⟩
    have hval := List.all_eq_true.mp explicitCover52Lists_valid l hlmem
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    refine ⟨listToPerm5 l, List.mem_toFinset.mpr (List.mem_map_of_mem hlmem), ?_⟩
    rw [chainCovers_iff]
    intro X hX
    simp only [maskCoversChain, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      List.mem_map, List.mem_range] at hmc
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl
    · rcases hmc.1 with ⟨k, hk, hkeq⟩
      have hk5 : k ≤ 5 := by omega
      rw [foldl_or_eq_finsetToMask5 l hval k hk5] at hkeq
      have hXeq : initialSegmentOfPerm (listToPerm5 l) k = X :=
        finsetToMask5_injective (Fin.ext hkeq)
      rw [← hXeq]
      exact initialSegmentOfPerm_mem_maximalChainOfPerm (listToPerm5 l) hk5
    · rcases hmc.2 with ⟨k, hk, hkeq⟩
      have hk5 : k ≤ 5 := by omega
      rw [foldl_or_eq_finsetToMask5 l hval k hk5] at hkeq
      have hXeq : initialSegmentOfPerm (listToPerm5 l) k = X :=
        finsetToMask5_injective (Fin.ext hkeq)
      rw [← hXeq]
      exact initialSegmentOfPerm_mem_maximalChainOfPerm (listToPerm5 l) hk5
  exact (chainCoverNumber_le_of_isPermChainCover hcov).trans hcard

end Papers.arxiv_2606_29385

end
