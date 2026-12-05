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

public import Papers.arxiv_2605_14499.KRestrictedExchange
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mustafa–Ray Local-Search Analysis for `k`-Restricted Instances (Section 5)

Formalizes `t`-local optimality (`IsTLocallyOptimal`), balanced component bipartitioning from a
hereditary `3/4`-balanced separator, and the Mustafa–Ray recursive separator analysis showing that
any `localSearchThreshold k m`-locally optimal hitting set `L` on a `k`-restricted axis-parallel
instance satisfies `m * |L| ≤ (m + 1) * |O|` for every hitting set `O` (`main.tex:928-936`).

## Main definitions

- `IsTLocallyOptimal`: `t`-local optimality of an unweighted hitting set.
- `localSearchThreshold`: explicit swap bound `t(k, m) = (302400 * (2 * m + 1))^2 * (k + 1)`.

## Main results

- `localSearch_gap_of_hereditary_separator`: Mustafa–Ray recursive separator gap bound.
- `localSearch_approx_of_isKRestricted`: `m * |L| ≤ (m + 1) * |O|` for `k`-restricted instances.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open SimpleGraph Set

/-- A hitting set `L` is `t`-locally optimal if replacing at most `t` points of `L` with a
strictly smaller subset of `inst.points` never yields a valid hitting set (`main.tex:863-867`). -/
@[expose] def IsTLocallyOptimal (inst : AxisParallelInstance) (t : ℕ)
    (L : Finset (ℝ × ℝ)) : Prop :=
  inst.IsHittingSet L ∧
  ∀ L' O' : Finset (ℝ × ℝ), L' ⊆ L → O' ⊆ inst.points →
    L'.card ≤ t → O'.card < L'.card → ¬ inst.IsHittingSet ((L \ L') ∪ O')

/-- Greedy component grouping: given a `3/4`-balanced separator `S ⊆ W`, partition `W \ S` into
two disjoint sets `A, B` with no `G`-edges between `A` and `B` and `|A|, |B| ≤ (3/4) |W|`. -/
private lemma exists_balanced_bipartition {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (W S : Finset V)
    (hbal : ∀ C : (G.induce {v : V | v ∈ W ∧ v ∉ S}).ConnectedComponent,
      ((Set.toFinite C.supp).toFinset.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ)) :
    ∃ A B : Finset V,
      Disjoint A B ∧ A ∪ B = W \ S ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      (A.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ) ∧
      (B.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ) := by
  classical
  let U : Set V := {v : V | v ∈ W ∧ v ∉ S}
  have hcomp_fin : Finite (G.induce U).ConnectedComponent :=
    Finite.of_surjective (G.induce U).connectedComponentMk Quot.exists_rep
  let _ : Fintype (G.induce U).ConnectedComponent := Fintype.ofFinite _
  let compSet (C : (G.induce U).ConnectedComponent) : Finset V :=
    (Set.toFinite C.supp).toFinset.image Subtype.val
  have hcomp_card (C : (G.induce U).ConnectedComponent) :
      ((compSet C).card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ) := by
    dsimp only [compSet]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hbal C
  have hcomp_disj : ∀ C₁ C₂ : (G.induce U).ConnectedComponent, C₁ ≠ C₂ →
      Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hv2
    have hu : u₁ = u₂ := Subtype.ext hEq.symm
    subst hu
    exact hne (((Set.Finite.mem_toFinset _).mp hu₁).symm.trans ((Set.Finite.mem_toFinset _).mp hu₂))
  have hcomp_noadj : ∀ C₁ C₂ : (G.induce U).ConnectedComponent, C₁ ≠ C₂ →
      ∀ a ∈ compSet C₁, ∀ b ∈ compSet C₂, ¬ G.Adj a b := by
    intro C₁ C₂ hne a ha b hb hadj
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb
    have hreach : (G.induce U).Reachable u₁ u₂ := Adj.reachable hadj
    exact hne (((Set.Finite.mem_toFinset _).mp hu₁).symm.trans
      ((ConnectedComponent.sound hreach).trans ((Set.Finite.mem_toFinset _).mp hu₂)))
  -- Helper turning any bipartition `(P₁, P₂)` of `Finset.univ` into `(A, B)`.
  have hfromPart : ∀ P₁ P₂ : Finset (G.induce U).ConnectedComponent,
      Disjoint P₁ P₂ → P₁ ∪ P₂ = Finset.univ →
      let A := P₁.biUnion compSet
      let B := P₂.biUnion compSet
      Disjoint A B ∧ A ∪ B = W \ S ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
        (A.card : ℝ) + (B.card : ℝ) ≤ (W.card : ℝ) := by
    intro P₁ P₂ hPdisj hPunion A B
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_biUnion_left]
      intro C₁ hC₁
      rw [Finset.disjoint_biUnion_right]
      intro C₂ hC₂
      exact hcomp_disj C₁ C₂ fun h => Finset.disjoint_left.mp hPdisj hC₁ (h ▸ hC₂)
    have hAB_union : A ∪ B = W \ S := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro (⟨C, -, hv⟩ | ⟨C, -, hv⟩) <;>
        · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv; exact u.2
      · rintro ⟨hvW, hvS⟩
        let u : ↥U := ⟨v, hvW, hvS⟩
        let C := (G.induce U).connectedComponentMk u
        have hvC : v ∈ compSet C :=
          Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset _).mpr rfl, rfl⟩
        rcases Finset.mem_union.mp (hPunion ▸ Finset.mem_univ C) with h1 | h2
        · exact Or.inl ⟨C, h1, hvC⟩
        · exact Or.inr ⟨C, h2, hvC⟩
    have hAB_sum : (A.card : ℝ) + (B.card : ℝ) ≤ (W.card : ℝ) := by
      have h1 : A.card + B.card = (W \ S).card := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
      have h2 : (W \ S).card ≤ W.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast (h1.le.trans h2)
    refine ⟨hAB_disj, hAB_union, ?_, hAB_sum⟩
    intro a ha b hb hadj
    obtain ⟨C₁, hC₁, ha'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨C₂, hC₂, hb'⟩ := Finset.mem_biUnion.mp hb
    exact hcomp_noadj C₁ C₂ (fun h => Finset.disjoint_left.mp hPdisj hC₁ (h ▸ hC₂))
      a ha' b hb' hadj
  by_cases hbig : ∃ C₀ : (G.induce U).ConnectedComponent,
      (1 / 4 : ℝ) * (W.card : ℝ) ≤ ((compSet C₀).card : ℝ)
  · obtain ⟨C₀, hC₀_ge⟩ := hbig
    let P₁ : Finset (G.induce U).ConnectedComponent := {C₀}
    let P₂ : Finset (G.induce U).ConnectedComponent := Finset.univ.erase C₀
    have hPdisj : Disjoint P₁ P₂ := by simp [P₁, P₂]
    have hPunion : P₁ ∪ P₂ = Finset.univ := by
      ext C; simp [P₁, P₂]
    obtain ⟨hAB_disj, hAB_union, hAB_noadj, hAB_sum⟩ := hfromPart P₁ P₂ hPdisj hPunion
    have hA_eq : P₁.biUnion compSet = compSet C₀ := by simp [P₁]
    refine ⟨P₁.biUnion compSet, P₂.biUnion compSet, hAB_disj, hAB_union, hAB_noadj, ?_, ?_⟩
    · rw [hA_eq]; exact hcomp_card C₀
    · rw [hA_eq] at hAB_sum; linarith
  · push Not at hbig
    have hpack : ∀ T : Finset (G.induce U).ConnectedComponent,
        ∃ P₁ P₂ : Finset (G.induce U).ConnectedComponent,
          Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = T ∧
          (((P₁.biUnion compSet).card : ℝ) - ((P₂.biUnion compSet).card : ℝ) ≤
              (1 / 4 : ℝ) * (W.card : ℝ)) ∧
          (((P₂.biUnion compSet).card : ℝ) - ((P₁.biUnion compSet).card : ℝ) ≤
              (1 / 4 : ℝ) * (W.card : ℝ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
      | insert C T hCT ih =>
        obtain ⟨P₁, P₂, hdisj, hunion, hdiff1, hdiff2⟩ := ih
        have hCnot1 : C ∉ P₁ := fun h => hCT (hunion ▸ Finset.mem_union_left _ h)
        have hCnot2 : C ∉ P₂ := fun h => hCT (hunion ▸ Finset.mem_union_right _ h)
        have hd1 : Disjoint (compSet C) (P₁.biUnion compSet) := by
          rw [Finset.disjoint_biUnion_right]
          exact fun C' hC' => hcomp_disj C C' fun h => hCnot1 (h ▸ hC')
        have hd2 : Disjoint (compSet C) (P₂.biUnion compSet) := by
          rw [Finset.disjoint_biUnion_right]
          exact fun C' hC' => hcomp_disj C C' fun h => hCnot2 (h ▸ hC')
        by_cases hle : (P₁.biUnion compSet).card ≤ (P₂.biUnion compSet).card
        · refine ⟨insert C P₁, P₂, Finset.disjoint_insert_left.mpr ⟨hCnot2, hdisj⟩,
            by rw [Finset.insert_union, hunion], ?_, ?_⟩
          · rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd1]
            push_cast; linarith [(hbig C).le, (by exact_mod_cast hle :
              ((P₁.biUnion compSet).card : ℝ) ≤ ((P₂.biUnion compSet).card : ℝ))]
          · rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd1]
            push_cast; linarith [hdiff2]
        · refine ⟨P₁, insert C P₂, Finset.disjoint_insert_right.mpr ⟨hCnot1, hdisj⟩,
            by rw [Finset.union_insert, hunion], ?_, ?_⟩
          · rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd2]
            push_cast; linarith [hdiff1]
          · rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd2]
            push_cast; linarith [(hbig C).le, (by exact_mod_cast (le_of_not_ge hle) :
              ((P₂.biUnion compSet).card : ℝ) ≤ ((P₁.biUnion compSet).card : ℝ))]
    obtain ⟨P₁, P₂, hPdisj, hPunion, hdiff1, hdiff2⟩ := hpack Finset.univ
    obtain ⟨hAB_disj, hAB_union, hAB_noadj, hAB_sum⟩ := hfromPart P₁ P₂ hPdisj hPunion
    exact ⟨P₁.biUnion compSet, P₂.biUnion compSet, hAB_disj, hAB_union, hAB_noadj,
      by linarith, by linarith⟩

/-- **Mustafa–Ray Local-Search Theorem**: for any finite graph `G` with disjoint vertex subsets
`L, O`, hereditary `3/4`-balanced separators of size `≤ c √|W|` (`c ≥ 1`), and `t`-local expansion
(`|L'| ≤ |N_G(L') ∩ O|` for all `L' ⊆ L` with `|L'| ≤ t`), whenever `t ≥ (200 * c)^2` we have
`|L| - |O| ≤ (200 * c / √t) * (|L| + |O|)`. -/
theorem localSearch_gap_of_hereditary_separator {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L O : Finset V) (hdisj : Disjoint L O)
    {c : ℝ} (hc : 1 ≤ c) {t : ℕ} (ht : 200 * c ≤ Real.sqrt (t : ℝ))
    (hsep : ∀ W : Finset V, ∃ S : Finset V, S ⊆ W ∧
      (S.card : ℝ) ≤ c * Real.sqrt (W.card : ℝ) ∧
      ∀ C : (G.induce {v : V | v ∈ W ∧ v ∉ S}).ConnectedComponent,
        ((Set.toFinite C.supp).toFinset.card : ℝ) ≤ (3 / 4 : ℝ) * (W.card : ℝ))
    (hloc : ∀ L' : Finset V, L' ⊆ L → L'.card ≤ t →
      L'.card ≤ (O.filter fun o => ∃ l ∈ L', G.Adj l o).card) :
    ((L.card : ℝ) - (O.card : ℝ)) ≤
      (200 * c / Real.sqrt (t : ℝ)) * ((L.card : ℝ) + (O.card : ℝ)) := by
  classical
  have ht_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := by linarith
  let Bconst : ℝ := 20 * c
  let Dconst : ℝ := 200 * c
  have hmain : ∀ m : ℕ, ∀ W : Finset V, W.card = m → W ⊆ L ∪ O →
      (∀ l ∈ W ∩ L, ∀ o ∈ O, G.Adj l o → o ∈ W) →
      (((W ∩ L).card : ℝ) - ((W ∩ O).card : ℝ)) ≤
        if m ≤ t then 0
        else (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) - Bconst * Real.sqrt (m : ℝ) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro W hWm hWsub hclosed
      by_cases hmt : m ≤ t
      · rw [ite_eq_left hmt]
        have hL_le_t : (W ∩ L).card ≤ t :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hWm.le.trans hmt)
        have hnbr := hloc (W ∩ L) Finset.inter_subset_right hL_le_t
        have hsub : (O.filter fun o => ∃ l ∈ W ∩ L, G.Adj l o) ⊆ W ∩ O := by
          intro o ho
          obtain ⟨hoO, l, hlWL, hadj⟩ := Finset.mem_filter.mp ho
          exact Finset.mem_inter.mpr ⟨hclosed l hlWL o hoO hadj, hoO⟩
        have hle : (W ∩ L).card ≤ (W ∩ O).card := hnbr.trans (Finset.card_le_card hsub)
        have hle' : ((W ∩ L).card : ℝ) ≤ ((W ∩ O).card : ℝ) := by exact_mod_cast hle
        linarith
      · rw [ite_eq_right hmt]
        have hm_gt_t : t < m := Nat.lt_of_not_ge hmt
        have hsqrt_m_gt : Real.sqrt (t : ℝ) < Real.sqrt (m : ℝ) :=
          Real.sqrt_lt_sqrt (Nat.cast_nonneg t) (by exact_mod_cast hm_gt_t)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := lt_of_le_of_lt (Nat.zero_le t) hm_gt_t
          exact_mod_cast this
        obtain ⟨S, hSW, hScard, hSbal⟩ := hsep W
        obtain ⟨A, B, hAB_disj, hAB_union, hAB_noadj, hA_le, hB_le⟩ :=
          exists_balanced_bipartition G W S hSbal
        rw [hWm] at hScard hA_le hB_le
        have hs_small : (S.card : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) := by
          have h1 : c ≤ Real.sqrt (m : ℝ) / 200 := by linarith
          have h2 : c * Real.sqrt (m : ℝ) ≤ (Real.sqrt (m : ℝ) / 200) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt hm_pos.le] at h2
          linarith
        let OS : Finset V := S ∩ O
        let W₁ : Finset V := A ∪ OS
        let W₂ : Finset V := B ∪ OS
        have hA_sub : A ⊆ W \ S := hAB_union ▸ Finset.subset_union_left
        have hB_sub : B ⊆ W \ S := hAB_union ▸ Finset.subset_union_right
        have hA_disj_S : Disjoint A S := Finset.sdiff_disjoint.mono_left hA_sub
        have hB_disj_S : Disjoint B S := Finset.sdiff_disjoint.mono_left hB_sub
        have hW₁_sub : W₁ ⊆ L ∪ O := Finset.union_subset
          ((hA_sub.trans Finset.sdiff_subset).trans hWsub)
          ((Finset.inter_subset_left.trans hSW).trans hWsub)
        have hW₂_sub : W₂ ⊆ L ∪ O := Finset.union_subset
          ((hB_sub.trans Finset.sdiff_subset).trans hWsub)
          ((Finset.inter_subset_left.trans hSW).trans hWsub)
        have hW₁_closed : ∀ l ∈ W₁ ∩ L, ∀ o ∈ O, G.Adj l o → o ∈ W₁ := by
          intro l hl o hoO hadj
          obtain ⟨hlW₁, hlL⟩ := Finset.mem_inter.mp hl
          have hlA : l ∈ A := (Finset.mem_union.mp hlW₁).resolve_right fun h =>
            Finset.disjoint_left.mp hdisj hlL (Finset.mem_inter.mp h).2
          have hlW : l ∈ W := (Finset.mem_sdiff.mp (hA_sub hlA)).1
          have hoW : o ∈ W := hclosed l (Finset.mem_inter.mpr ⟨hlW, hlL⟩) o hoO hadj
          by_cases hoS : o ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hoS, hoO⟩)
          · have hoAB : o ∈ A ∪ B := hAB_union ▸ Finset.mem_sdiff.mpr ⟨hoW, hoS⟩
            exact Finset.mem_union_left _
              ((Finset.mem_union.mp hoAB).resolve_right fun hoB => hAB_noadj l hlA o hoB hadj)
        have hW₂_closed : ∀ l ∈ W₂ ∩ L, ∀ o ∈ O, G.Adj l o → o ∈ W₂ := by
          intro l hl o hoO hadj
          obtain ⟨hlW₂, hlL⟩ := Finset.mem_inter.mp hl
          have hlB : l ∈ B := (Finset.mem_union.mp hlW₂).resolve_right fun h =>
            Finset.disjoint_left.mp hdisj hlL (Finset.mem_inter.mp h).2
          have hlW : l ∈ W := (Finset.mem_sdiff.mp (hB_sub hlB)).1
          have hoW : o ∈ W := hclosed l (Finset.mem_inter.mpr ⟨hlW, hlL⟩) o hoO hadj
          by_cases hoS : o ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hoS, hoO⟩)
          · have hoAB : o ∈ A ∪ B := hAB_union ▸ Finset.mem_sdiff.mpr ⟨hoW, hoS⟩
            exact Finset.mem_union_left _
              ((Finset.mem_union.mp hoAB).resolve_left fun hoA =>
                hAB_noadj o hoA l hlB hadj.symm)
        have hAB_card_sum : (A.card : ℝ) + (B.card : ℝ) = (m : ℝ) - (S.card : ℝ) := by
          have h1 : A.card + B.card + S.card = W.card := by
            rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union,
              Finset.card_sdiff_add_card_eq_card hSW]
          rw [hWm] at h1
          have h1r : (A.card : ℝ) + (B.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by exact_mod_cast h1
          linarith
        have hOS_le : (OS.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : OS ⊆ S)
        have hW₁_card_eq : (W₁.card : ℝ) = (A.card : ℝ) + (OS.card : ℝ) := by
          have := Finset.card_union_of_disjoint
            (hA_disj_S.mono_right (Finset.inter_subset_left : OS ⊆ S))
          exact_mod_cast this
        have hW₂_card_eq : (W₂.card : ℝ) = (B.card : ℝ) + (OS.card : ℝ) := by
          have := Finset.card_union_of_disjoint
            (hB_disj_S.mono_right (Finset.inter_subset_left : OS ⊆ S))
          exact_mod_cast this
        have hW₁_lt : W₁.card < m := by
          have h1 : (W₁.card : ℝ) ≤ (76 / 100 : ℝ) * (m : ℝ) := by linarith
          have h2 : (W₁.card : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast h2
        have hW₂_lt : W₂.card < m := by
          have h1 : (W₂.card : ℝ) ≤ (76 / 100 : ℝ) * (m : ℝ) := by linarith
          have h2 : (W₂.card : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast h2
        have hW₁_ge : (24 / 100 : ℝ) * (m : ℝ) ≤ (W₁.card : ℝ) := by linarith
        have hW₂_ge : (24 / 100 : ℝ) * (m : ℝ) ≤ (W₂.card : ℝ) := by linarith
        have hW_sum_ge : (99 / 100 : ℝ) * (m : ℝ) ≤ (W₁.card : ℝ) + (W₂.card : ℝ) := by linarith
        have hW_sum_le : (W₁.card : ℝ) + (W₂.card : ℝ) ≤ (m : ℝ) + (S.card : ℝ) := by linarith
        have hW₁_le_76 : (W₁.card : ℝ) ≤ (76 / 100 : ℝ) * (m : ℝ) := by linarith
        have hW₂_le_76 : (W₂.card : ℝ) ≤ (76 / 100 : ℝ) * (m : ℝ) := by linarith
        have hgap_split : (((W ∩ L).card : ℝ) - ((W ∩ O).card : ℝ)) ≤
            (S.card : ℝ) + (((W₁ ∩ L).card : ℝ) - ((W₁ ∩ O).card : ℝ)) +
              (((W₂ ∩ L).card : ℝ) - ((W₂ ∩ O).card : ℝ)) := by
          have hL_eq : W ∩ L = (W₁ ∩ L) ∪ (W₂ ∩ L) ∪ (S ∩ L) := by
            ext v
            simp only [Finset.mem_inter, Finset.mem_union, W₁, W₂, OS]
            constructor
            · rintro ⟨hvW, hvL⟩
              by_cases hvS : v ∈ S
              · exact Or.inr ⟨hvS, hvL⟩
              · rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_sdiff.mpr ⟨hvW, hvS⟩) with
                  hA | hB
                · exact Or.inl (Or.inl ⟨Or.inl hA, hvL⟩)
                · exact Or.inl (Or.inr ⟨Or.inl hB, hvL⟩)
            · rintro ((⟨hA | ⟨hvS, hvO⟩, hvL⟩ | ⟨hB | ⟨hvS, hvO⟩, hvL⟩) | ⟨hvS, hvL⟩)
              · exact ⟨(Finset.mem_sdiff.mp (hA_sub hA)).1, hvL⟩
              · exact absurd hvO (Finset.disjoint_left.mp hdisj hvL)
              · exact ⟨(Finset.mem_sdiff.mp (hB_sub hB)).1, hvL⟩
              · exact absurd hvO (Finset.disjoint_left.mp hdisj hvL)
              · exact ⟨hSW hvS, hvL⟩
          have hL_le : (W ∩ L).card ≤ (W₁ ∩ L).card + (W₂ ∩ L).card + (S ∩ L).card := by
            rw [hL_eq]
            exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)
          have hO_eq : (W₁ ∩ O).card + (W₂ ∩ O).card = (W ∩ O).card + (S ∩ O).card := by
            have h1 : (W₁ ∩ O) ∪ (W₂ ∩ O) = W ∩ O := by
              ext v
              simp only [Finset.mem_union, Finset.mem_inter, W₁, W₂, OS]
              constructor
              · rintro (⟨hA | ⟨hvS, _⟩, hvO⟩ | ⟨hB | ⟨hvS, _⟩, hvO⟩)
                · exact ⟨(Finset.mem_sdiff.mp (hA_sub hA)).1, hvO⟩
                · exact ⟨hSW hvS, hvO⟩
                · exact ⟨(Finset.mem_sdiff.mp (hB_sub hB)).1, hvO⟩
                · exact ⟨hSW hvS, hvO⟩
              · rintro ⟨hvW, hvO⟩
                by_cases hvS : v ∈ S
                · exact Or.inl ⟨Or.inr ⟨hvS, hvO⟩, hvO⟩
                · rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_sdiff.mpr ⟨hvW, hvS⟩) with
                    hA | hB
                  · exact Or.inl ⟨Or.inl hA, hvO⟩
                  · exact Or.inr ⟨Or.inl hB, hvO⟩
            have h2 : (W₁ ∩ O) ∩ (W₂ ∩ O) = S ∩ O := by
              ext v
              simp only [Finset.mem_inter, Finset.mem_union, W₁, W₂, OS]
              constructor
              · rintro ⟨⟨hA | ⟨hvS, _⟩, hvO⟩, ⟨hB | ⟨hvS, _⟩, _⟩⟩
                · exact absurd hB (Finset.disjoint_left.mp hAB_disj hA)
                · exact ⟨hvS, hvO⟩
                · exact ⟨hvS, hvO⟩
                · exact ⟨hvS, hvO⟩
              · rintro ⟨hvS, hvO⟩
                exact ⟨⟨Or.inr ⟨hvS, hvO⟩, hvO⟩, ⟨Or.inr ⟨hvS, hvO⟩, hvO⟩⟩
            have h3 := Finset.card_union_add_card_inter (W₁ ∩ O) (W₂ ∩ O)
            rw [h1, h2] at h3; exact h3.symm
          have hS_part : (S ∩ L).card + (S ∩ O).card = S.card := by
            have h1 : (S ∩ L) ∪ (S ∩ O) = S := by
              ext v; simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hvS
                rcases Finset.mem_union.mp (hWsub (hSW hvS)) with hvL | hvO
                · exact Or.inl ⟨hvS, hvL⟩
                · exact Or.inr ⟨hvS, hvO⟩
            have h2 : Disjoint (S ∩ L) (S ∩ O) :=
              hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
            rw [← Finset.card_union_of_disjoint h2, h1]
          have hLr : ((W ∩ L).card : ℝ) ≤
              ((W₁ ∩ L).card : ℝ) + ((W₂ ∩ L).card : ℝ) + ((S ∩ L).card : ℝ) := by
            exact_mod_cast hL_le
          have hOr : ((W₁ ∩ O).card : ℝ) + ((W₂ ∩ O).card : ℝ) =
              ((W ∩ O).card : ℝ) + ((S ∩ O).card : ℝ) := by exact_mod_cast hO_eq
          have hSr : ((S ∩ L).card : ℝ) + ((S ∩ O).card : ℝ) = (S.card : ℝ) := by
            exact_mod_cast hS_part
          linarith
        have hih1 := ih W₁.card hW₁_lt W₁ rfl hW₁_sub hW₁_closed
        have hih2 := ih W₂.card hW₂_lt W₂ rfl hW₂_sub hW₂_closed
        have hDt_le1 : Dconst / Real.sqrt (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr ht
        have hD_sqrt : Dconst * Real.sqrt (m : ℝ) ≤ (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) := by
          have h1 : Real.sqrt (m : ℝ) * Real.sqrt (t : ℝ) ≤
              Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_m_gt.le (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt hm_pos.le] at h1
          have h2 : Real.sqrt (m : ℝ) ≤ (m : ℝ) / Real.sqrt (t : ℝ) :=
            (le_div_iff₀ ht_pos).mpr h1
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Dconst)
          rwa [mul_div_assoc', ← div_mul_eq_mul_div] at h3
        by_cases h1t : W₁.card ≤ t
        · rw [ite_eq_left h1t] at hih1
          by_cases h2t : W₂.card ≤ t
          · rw [ite_eq_left h2t] at hih2
            have hcsq_nn : 0 ≤ c * Real.sqrt (m : ℝ) :=
              mul_nonneg (by linarith) (Real.sqrt_nonneg _)
            linarith [hgap_split, hih1, hih2, hScard, hD_sqrt, hcsq_nn]
          · rw [ite_eq_right h2t] at hih2
            have hrem : (24 / 100 : ℝ) * (m : ℝ) ≤ (m : ℝ) - (W₂.card : ℝ) := by linarith
            have hDrem : (24 / 100 : ℝ) * Dconst * Real.sqrt (m : ℝ) ≤
                (Dconst / Real.sqrt (t : ℝ)) * ((m : ℝ) - (W₂.card : ℝ)) := by
              calc (24 / 100 : ℝ) * Dconst * Real.sqrt (m : ℝ)
                  ≤ (24 / 100 : ℝ) * ((Dconst / Real.sqrt (t : ℝ)) * (m : ℝ)) := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD_sqrt (by norm_num)
                _ = (Dconst / Real.sqrt (t : ℝ)) * ((24 / 100 : ℝ) * (m : ℝ)) := by ring
                _ ≤ (Dconst / Real.sqrt (t : ℝ)) * ((m : ℝ) - (W₂.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hrem (by positivity)
            have hBsq2 : 0 ≤ Bconst * Real.sqrt (W₂.card : ℝ) :=
              mul_nonneg (by positivity) (Real.sqrt_nonneg _)
            have hcsq_nn : 0 ≤ c * Real.sqrt (m : ℝ) :=
              mul_nonneg (by linarith) (Real.sqrt_nonneg _)
            linarith [hgap_split, hih1, hih2, hScard, hDrem, hBsq2, hcsq_nn]
        · rw [ite_eq_right h1t] at hih1
          by_cases h2t : W₂.card ≤ t
          · rw [ite_eq_left h2t] at hih2
            have hrem : (24 / 100 : ℝ) * (m : ℝ) ≤ (m : ℝ) - (W₁.card : ℝ) := by linarith
            have hDrem : (24 / 100 : ℝ) * Dconst * Real.sqrt (m : ℝ) ≤
                (Dconst / Real.sqrt (t : ℝ)) * ((m : ℝ) - (W₁.card : ℝ)) := by
              calc (24 / 100 : ℝ) * Dconst * Real.sqrt (m : ℝ)
                  ≤ (24 / 100 : ℝ) * ((Dconst / Real.sqrt (t : ℝ)) * (m : ℝ)) := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD_sqrt (by norm_num)
                _ = (Dconst / Real.sqrt (t : ℝ)) * ((24 / 100 : ℝ) * (m : ℝ)) := by ring
                _ ≤ (Dconst / Real.sqrt (t : ℝ)) * ((m : ℝ) - (W₁.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hrem (by positivity)
            have hBsq1 : 0 ≤ Bconst * Real.sqrt (W₁.card : ℝ) :=
              mul_nonneg (by positivity) (Real.sqrt_nonneg _)
            have hcsq_nn : 0 ≤ c * Real.sqrt (m : ℝ) :=
              mul_nonneg (by linarith) (Real.sqrt_nonneg _)
            linarith [hgap_split, hih1, hih2, hScard, hDrem, hBsq1, hcsq_nn]
          · rw [ite_eq_right h2t] at hih2
            have hsq_sum : (11 / 10 : ℝ) * Real.sqrt (m : ℝ) ≤
                Real.sqrt (W₁.card : ℝ) + Real.sqrt (W₂.card : ℝ) := by
              have hprod : (24 / 100 : ℝ) * (m : ℝ) ≤
                  Real.sqrt (W₁.card : ℝ) * Real.sqrt (W₂.card : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
                have hmul : ((24 / 100 : ℝ) * (m : ℝ)) ^ 2 ≤
                    (W₁.card : ℝ) * (W₂.card : ℝ) := by
                  nlinarith only [hW₁_ge, hW₂_ge, hW₁_le_76, hW₂_le_76, hW_sum_ge, hm_pos]
                calc (24 / 100 : ℝ) * (m : ℝ)
                    = Real.sqrt (((24 / 100 : ℝ) * (m : ℝ)) ^ 2) :=
                      (Real.sqrt_sq (by positivity)).symm
                  _ ≤ Real.sqrt ((W₁.card : ℝ) * (W₂.card : ℝ)) := Real.sqrt_le_sqrt hmul
              have hsq_ge : ((11 / 10 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤
                  (Real.sqrt (W₁.card : ℝ) + Real.sqrt (W₂.card : ℝ)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hm_pos.le, add_sq,
                  Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
                linarith
              nlinarith only [hsq_ge, Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (W₁.card : ℝ),
                Real.sqrt_nonneg (W₂.card : ℝ)]
            have hDsum : (Dconst / Real.sqrt (t : ℝ)) * ((W₁.card : ℝ) + (W₂.card : ℝ)) ≤
                (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) + (S.card : ℝ) := by
              calc (Dconst / Real.sqrt (t : ℝ)) * ((W₁.card : ℝ) + (W₂.card : ℝ))
                  ≤ (Dconst / Real.sqrt (t : ℝ)) * ((m : ℝ) + (S.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hW_sum_le (by positivity)
                _ = (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) +
                      (Dconst / Real.sqrt (t : ℝ)) * (S.card : ℝ) := mul_add _ _ _
                _ ≤ (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) + 1 * (S.card : ℝ) :=
                    add_le_add le_rfl (mul_le_mul_of_nonneg_right hDt_le1 (Nat.cast_nonneg _))
                _ = (Dconst / Real.sqrt (t : ℝ)) * (m : ℝ) + (S.card : ℝ) := by rw [one_mul]
            nlinarith [hgap_split, hih1, hih2, hScard, hsq_sum, hDsum]
  have htop := hmain (L ∪ O).card (L ∪ O) rfl (Finset.Subset.refl _)
    (fun _ _ o hoO _ => Finset.mem_union_right L hoO)
  have hL_eq : (L ∪ O) ∩ L = L := Finset.inter_eq_right.mpr Finset.subset_union_left
  have hO_eq : (L ∪ O) ∩ O = O := Finset.inter_eq_right.mpr Finset.subset_union_right
  have hcard_eq : ((L ∪ O).card : ℝ) = (L.card : ℝ) + (O.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  rw [hL_eq, hO_eq, hcard_eq] at htop
  split_ifs at htop
  · exact htop.trans (by positivity)
  · linarith [mul_nonneg (by positivity : 0 ≤ Bconst)
      (Real.sqrt_nonneg ((L.card : ℝ) + (O.card : ℝ)))]

/-- Threshold swap size `t(k, m)` guaranteeing `m * |L| ≤ (m + 1) * |O|` for `t`-locally optimal
hitting sets on `k`-restricted instances. -/
@[expose] def localSearchThreshold (k m : ℕ) : ℕ :=
  (302400 * (2 * m + 1)) ^ 2 * (k + 1)

/-- **Local-Search Approximation Theorem (`main.tex:928-936`)**: for any `k`-restricted instance
`inst`, any `m ≥ 1`, any `localSearchThreshold k m`-locally optimal hitting set `L`, and any
hitting set `O`, we have `m * |L| ≤ (m + 1) * |O|` (i.e. `|L| ≤ (1 + 1/m) |O|`). -/
theorem localSearch_approx_of_isKRestricted (inst : AxisParallelInstance) {k m : ℕ}
    (hk : IsKRestricted inst k) {L O : Finset (ℝ × ℝ)}
    (hL : IsTLocallyOptimal inst (localSearchThreshold k m) L)
    (hO : inst.IsHittingSet O) :
    m * L.card ≤ (m + 1) * O.card := by
  classical
  let C := L ∩ O
  let R := L \ C
  let B := O \ C
  have hRB_disj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro p hpR hpB
    exact (Finset.mem_sdiff.mp hpR).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hpR).1, (Finset.mem_sdiff.mp hpB).1⟩)
  let hSegs' : Finset HorSeg := inst.horSegs.filter fun s => ∀ p ∈ C, ¬ s.contains p
  let vSegs' : Finset VertSeg := inst.vertSegs.filter fun s => ∀ p ∈ C, ¬ s.contains p
  let inst' : AxisParallelInstance :=
    { points := inst.points
      weight := fun _ => 1
      weight_nonneg := fun _ _ => zero_le_one
      horSegs := hSegs'
      vertSegs := vSegs'
      hor_nonempty := fun s hs => inst.hor_nonempty s (Finset.mem_filter.mp hs).1
      vert_nonempty := fun s hs => inst.vert_nonempty s (Finset.mem_filter.mp hs).1 }
  have hLhit := (AxisParallelInstance.isHittingSet_iff inst L).mp hL.1
  have hOhit := (AxisParallelInstance.isHittingSet_iff inst O).mp hO
  have hk' : IsKRestricted inst' k := by
    rw [isKRestricted_iff] at hk ⊢
    refine ⟨fun h hh => ?_, fun v hv => ?_⟩
    · obtain ⟨X, hXc, hXcov⟩ := hk.1 h (Finset.mem_filter.mp hh).1
      exact ⟨X, hXc, fun v hv hint => hXcov v (Finset.mem_filter.mp hv).1 hint⟩
    · obtain ⟨Y, hYc, hYcov⟩ := hk.2 v (Finset.mem_filter.mp hv).1
      exact ⟨Y, hYc, fun h hh hint => hYcov h (Finset.mem_filter.mp hh).1 hint⟩
  have hR_hit : inst'.IsHittingSet R := by
    rw [AxisParallelInstance.isHittingSet_iff]
    refine ⟨Finset.sdiff_subset.trans hLhit.1, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨hsH, hsun⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, hpL, hps⟩ := hLhit.2.1 s hsH
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpL, fun hpC => hsun p hpC hps⟩, hps⟩
    · obtain ⟨hsV, hsun⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, hpL, hps⟩ := hLhit.2.2 s hsV
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpL, fun hpC => hsun p hpC hps⟩, hps⟩
  have hB_hit : inst'.IsHittingSet B := by
    rw [AxisParallelInstance.isHittingSet_iff]
    refine ⟨Finset.sdiff_subset.trans hOhit.1, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨hsH, hsun⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, hpO, hps⟩ := hOhit.2.1 s hsH
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpO, fun hpC => hsun p hpC hps⟩, hps⟩
    · obtain ⟨hsV, hsun⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, hpO, hps⟩ := hOhit.2.2 s hsV
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpO, fun hpC => hsun p hpC hps⟩, hps⟩
  have hBhit_sub : B ⊆ inst.points := ((AxisParallelInstance.isHittingSet_iff inst' B).mp hB_hit).1
  let G := exchangeGraph inst' R B
  let Lsub : Finset ↥(R ∪ B) := Finset.univ.filter fun v => v.1 ∈ R
  let Osub : Finset ↥(R ∪ B) := Finset.univ.filter fun v => v.1 ∈ B
  have hLsub_card : Lsub.card = R.card := by
    let fR : ↥R → ↥(R ∪ B) := fun p => ⟨p.1, Finset.mem_union_left B p.2⟩
    have himg : Lsub = R.attach.image fR := by
      ext v; simp only [Lsub, fR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      exact ⟨fun h => ⟨⟨v.1, h⟩, Subtype.ext rfl⟩, fun ⟨p, hp⟩ => by rw [← hp]; exact p.2⟩
    rw [himg, Finset.card_image_of_injective R.attach (f := fR)
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(R ∪ B) → ℝ × ℝ) h)),
      Finset.card_attach]
  have hOsub_card : Osub.card = B.card := by
    let fB : ↥B → ↥(R ∪ B) := fun p => ⟨p.1, Finset.mem_union_right R p.2⟩
    have himg : Osub = B.attach.image fB := by
      ext v; simp only [Osub, fB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      exact ⟨fun h => ⟨⟨v.1, h⟩, Subtype.ext rfl⟩, fun ⟨p, hp⟩ => by rw [← hp]; exact p.2⟩
    rw [himg, Finset.card_image_of_injective B.attach (f := fB)
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥(R ∪ B) → ℝ × ℝ) h)),
      Finset.card_attach]
  have hdisj_sub : Disjoint Lsub Osub := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Finset.disjoint_left.mp hRB_disj (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  have hloc_sub : ∀ L' : Finset ↥(R ∪ B), L' ⊆ Lsub → L'.card ≤ localSearchThreshold k m →
      L'.card ≤ (Osub.filter fun o => ∃ l ∈ L', G.Adj l o).card := by
    intro L' hL'sub hL'card
    let R' : Finset (ℝ × ℝ) := L'.image Subtype.val
    let nbrs : Finset (ℝ × ℝ) := B.filter fun b => ∃ r ∈ R',
      ∃ (hr : r ∈ R ∪ B) (hb : b ∈ R ∪ B), G.Adj ⟨r, hr⟩ ⟨b, hb⟩
    have hR'card : R'.card = L'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hR'subL : R' ⊆ L := by
      intro p hp
      obtain ⟨v, hvL', rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hL'sub hvL')).2).1
    have hnbrs_eq : (Osub.filter fun o => ∃ l ∈ L', G.Adj l o).card = nbrs.card := by
      have himg : (Osub.filter fun o => ∃ l ∈ L', G.Adj l o).image Subtype.val = nbrs := by
        ext b
        simp only [Finset.mem_image, Finset.mem_filter, Osub, Finset.mem_univ, true_and, nbrs, R']
        constructor
        · rintro ⟨⟨b', hb'U⟩, ⟨hb'B, ⟨l, hlL', hadj⟩⟩, rfl⟩
          exact ⟨hb'B, l.1, ⟨l, hlL', rfl⟩, l.2, hb'U, hadj⟩
        · rintro ⟨hbB, r, ⟨l, hlL', rfl⟩, hrU, hbU, hadj⟩
          exact ⟨⟨b, hbU⟩, ⟨hbB, l, hlL', hadj⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hnbrs_eq, ← hR'card]
    by_contra hlt
    push Not at hlt
    have hhit' := (AxisParallelInstance.isHittingSet_iff inst' _).mp
      (exchangeGraph_local_exchange inst' hRB_disj hR_hit hB_hit R')
    have hhit_inst : inst.IsHittingSet ((L \ R') ∪ nbrs) := by
      rw [AxisParallelInstance.isHittingSet_iff]
      refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hLhit.1)
        ((Finset.filter_subset _ _).trans hBhit_sub), fun s hs => ?_, fun s hs => ?_⟩
      · by_cases hC : ∃ p ∈ C, s.contains p
        · obtain ⟨p, hpC, hps⟩ := hC
          have hpL : p ∈ L := (Finset.mem_inter.mp hpC).1
          have hpnotR' : p ∉ R' := fun h => by
            obtain ⟨v, hvL', hv⟩ := Finset.mem_image.mp h
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hL'sub hvL')).2).2 (hv.symm ▸ hpC)
          exact ⟨p, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpL, hpnotR'⟩), hps⟩
        · push Not at hC
          obtain ⟨p, hp, hps⟩ := hhit'.2.1 s (Finset.mem_filter.mpr ⟨hs, hC⟩)
          rcases Finset.mem_union.mp hp with hpR | hpN
          · exact ⟨p, Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpR).1).1,
                (Finset.mem_sdiff.mp hpR).2⟩), hps⟩
          · exact ⟨p, Finset.mem_union_right _ hpN, hps⟩
      · by_cases hC : ∃ p ∈ C, s.contains p
        · obtain ⟨p, hpC, hps⟩ := hC
          have hpL : p ∈ L := (Finset.mem_inter.mp hpC).1
          have hpnotR' : p ∉ R' := fun h => by
            obtain ⟨v, hvL', hv⟩ := Finset.mem_image.mp h
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hL'sub hvL')).2).2 (hv.symm ▸ hpC)
          exact ⟨p, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpL, hpnotR'⟩), hps⟩
        · push Not at hC
          obtain ⟨p, hp, hps⟩ := hhit'.2.2 s (Finset.mem_filter.mpr ⟨hs, hC⟩)
          rcases Finset.mem_union.mp hp with hpR | hpN
          · exact ⟨p, Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpR).1).1,
                (Finset.mem_sdiff.mp hpR).2⟩), hps⟩
          · exact ⟨p, Finset.mem_union_right _ hpN, hps⟩
    exact hL.2 R' nbrs hR'subL ((Finset.filter_subset _ _).trans hBhit_sub)
      (hR'card.le.trans hL'card) hlt hhit_inst
  let c : ℝ := 1512 * Real.sqrt ((k : ℝ) + 1)
  have hc1 : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    nlinarith
  have ht_eq : Real.sqrt (localSearchThreshold k m : ℝ) =
      (2 * (m : ℝ) + 1) * (200 * c) := by
    unfold localSearchThreshold
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp only [c]; ring
  have hht : 200 * c ≤ Real.sqrt (localSearchThreshold k m : ℝ) := by
    rw [ht_eq]; nlinarith [hc1]
  have hgap := localSearch_gap_of_hereditary_separator G Lsub Osub hdisj_sub
    hc1 hht (fun W => exchangeGraph_hereditary_separator inst' hk' W) hloc_sub
  rw [hLsub_card, hOsub_card, ht_eq] at hgap
  have hc_pos : 0 < 200 * c := by linarith
  have hratio : 200 * c / ((2 * (m : ℝ) + 1) * (200 * c)) = 1 / (2 * (m : ℝ) + 1) := by
    field_simp [hc_pos.ne']
  rw [hratio] at hgap
  have hRB_ineq : (m : ℝ) * (R.card : ℝ) ≤ ((m : ℝ) + 1) * (B.card : ℝ) := by
    have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgap hden.le
    rw [← mul_assoc, mul_one_div_cancel hden.ne', one_mul] at hmul
    linarith
  have hL_split : L.card = R.card + C.card :=
    (Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left).symm
  have hO_split : O.card = B.card + C.card :=
    (Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right).symm
  have hreal : (m : ℝ) * (L.card : ℝ) ≤ ((m : ℝ) + 1) * (O.card : ℝ) := by
    rw [hL_split, hO_split]; push_cast; linarith
  exact_mod_cast hreal

end Papers.arxiv_2605_14499
