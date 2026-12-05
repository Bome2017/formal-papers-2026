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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Section 1 (Part 2): Multinomial Chain Counts and the Layered Lower Bound (Proposition 1.2)

This module proves the enumerative and lower-bound results of Section 1 of Nagy and Patkós,
*"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`):

1. **Multinomial enumeration of $\mathcal{P}_{\mathbf{a}}$ (`chain_covers.tex:115-118, 266`)**:
   - `IsAdmissibleGapVector.card_chainsOfGapVector_eq_multinomial`: for every
     `a ∈ admissibleGapVectors n r`, `#(chainsOfGapVector n a) = Nat.multinomial univ a`
     ($T_{\mathbf{a}} = \binom{n}{a_0, \ldots, a_r}$).
2. **Fiber uniformity of maximal chain extensions (`chain_covers.tex:361-364`)**:
   - `IsAdmissibleGapVector.card_perms_covering_eq_prod_factorial`: for every
     `a ∈ admissibleGapVectors n r` and every `D ∈ chainsOfGapVector n a`, the number of
     permutations `π : Equiv.Perm (Fin n)` whose maximal chain covers `D` is
     `∏ i : Fin (r + 1), (a i).factorial`.
3. **Proposition 1.2 — Layered lower bound (`\label{prop:layered-lower}`,
   `chain_covers.tex:126-135`)**:
   - `layeredMax_le_chainCoverNumber`: for all $n$ and $r$, $M(n, r) \le N(n, r)$.
4. **Gap-type partition and cardinality of $\mathcal{A}_{n,r}$ (`chain_covers.tex:120-125, 422`)**:
   - `admissibleGapVectors_nonempty`, `exists_mem_admissibleGapVectors_eq_layeredMax`,
     `card_admissibleGapVectors_le_choose` ($|\mathcal{A}_{n,r}| \le \binom{n+1}{r}$), and
     `strictChains_eq_biUnion_chainsOfGapVector`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2606_29385

/-! ### 1.4 Ordered partitions and exact multinomial cardinality $|\mathcal{P}_{\mathbf{a}}|$ -/

private def sublevelSet {n r : ℕ} (f : Fin n → Fin (r + 1)) (j : Fin r) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ (f x).1 ≤ j.1

private def chainOfOrderedPartition {n r : ℕ} (f : Fin n → Fin (r + 1)) :
    Finset (Finset (Fin n)) :=
  univ.image (sublevelSet f)

private def orderedPartitionsOn {n r : ℕ} (U : Finset (Fin n)) (s : Finset (Fin (r + 1)))
    (a : Fin (r + 1) → ℕ) : Finset (Fin n → Fin (r + 1)) :=
  (Fintype.piFinset fun x : Fin n ↦ if x ∈ U then s else {0}).filter fun f ↦
    ∀ i ∈ s, #(U.filter fun x ↦ f x = i) = a i

private lemma card_orderedPartitionsOn {n r : ℕ} :
    ∀ (s : Finset (Fin (r + 1))) (U : Finset (Fin n)) (a : Fin (r + 1) → ℕ),
      ∑ i ∈ s, a i = #U →
      #(orderedPartitionsOn U s a) = Nat.multinomial s a := by
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    intro U a hsum
    rw [sum_empty] at hsum
    have hU : U = ∅ := card_eq_zero.mp hsum.symm
    subst hU
    rw [Nat.multinomial_empty]
    have heq : orderedPartitionsOn (∅ : Finset (Fin n)) ∅ a = {fun _ ↦ 0} := by
      ext f
      simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset, notMem_empty, ↓reduceIte,
        mem_singleton, funext_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ False.elim hi⟩⟩
    rw [heq, card_singleton]
  | cons i₀ s' hi₀ ih =>
    intro U a hsum
    rw [sum_cons] at hsum
    rw [Nat.multinomial_cons hi₀ a, hsum]
    set sigSet := (U.powersetCard (a i₀)).sigma fun A ↦ orderedPartitionsOn (U \ A) s' a
    have hcard_sigma : #sigSet = (#U).choose (a i₀) * Nat.multinomial s' a := by
      rw [card_sigma]
      have hcongr : (∑ A ∈ U.powersetCard (a i₀), #(orderedPartitionsOn (U \ A) s' a)) =
          ∑ _A ∈ U.powersetCard (a i₀), Nat.multinomial s' a := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [mem_powersetCard] at hA
        have hsum' : ∑ i ∈ s', a i = #(U \ A) := by
          rw [card_sdiff, inter_eq_left.mpr hA.1, hA.2]
          omega
        exact ih (U \ A) a hsum'
      rw [hcongr, sum_const, card_powersetCard, smul_eq_mul]
    rw [← hcard_sigma]
    refine Eq.symm (card_bij
      (fun (p : (A : Finset (Fin n)) × (Fin n → Fin (r + 1))) _ ↦
        fun x : Fin n ↦ if x ∈ p.1 then i₀ else p.2 x)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hfp ↦ ?_) (fun f hf ↦ ?_))
    · rcases mem_sigma.mp hp with ⟨hA, hg⟩
      rw [mem_powersetCard] at hA
      simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset] at hg ⊢
      refine ⟨fun x ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte, mem_cons]
          by_cases hxA : x ∈ p.1
          · simp [hxA]
          · simp only [hxA, ↓reduceIte]
            have hxUA : x ∈ U \ p.1 := mem_sdiff.mpr ⟨hxU, hxA⟩
            have hgx := hg.1 x
            simp only [hxUA, ↓reduceIte] at hgx
            exact Or.inr hgx
        · have hxA : x ∉ p.1 := fun h ↦ hxU (hA.1 h)
          have hxUA : x ∉ U \ p.1 := fun h ↦ hxU (mem_sdiff.mp h).1
          have hgx := hg.1 x
          simp only [hxU, hxA, hxUA, ↓reduceIte, mem_singleton] at hgx ⊢
          exact hgx
      · rw [mem_cons] at hi
        rcases hi with hi_eq | his'
        · subst hi_eq
          have hfilt : (U.filter fun x ↦ (if x ∈ p.1 then i else p.2 x) = i) = p.1 := by
            ext x
            simp only [mem_filter]
            constructor
            · rintro ⟨hxU, hif⟩
              by_cases hxA : x ∈ p.1
              · exact hxA
              · simp only [hxA, ↓reduceIte] at hif
                have hxUA : x ∈ U \ p.1 := mem_sdiff.mpr ⟨hxU, hxA⟩
                have hgx := hg.1 x
                simp only [hxUA, ↓reduceIte] at hgx
                rw [hif] at hgx
                exact False.elim (hi₀ hgx)
            · intro hxA
              exact ⟨hA.1 hxA, by simp [hxA]⟩
          rw [hfilt, hA.2]
        · have hfilt : (U.filter fun x ↦ (if x ∈ p.1 then i₀ else p.2 x) = i) =
              (U \ p.1).filter fun x ↦ p.2 x = i := by
            ext x
            simp only [mem_filter, mem_sdiff]
            constructor
            · rintro ⟨hxU, hif⟩
              by_cases hxA : x ∈ p.1
              · simp only [hxA, ↓reduceIte] at hif
                subst hif
                exact False.elim (hi₀ his')
              · simp only [hxA, ↓reduceIte] at hif
                exact ⟨⟨hxU, hxA⟩, hif⟩
            · rintro ⟨⟨hxU, hxA⟩, hgx⟩
              exact ⟨hxU, by simp [hxA, hgx]⟩
          rw [hfilt, hg.2 i his']
    · rcases mem_sigma.mp hp₁ with ⟨hA₁, hg₁⟩
      rcases mem_sigma.mp hp₂ with ⟨hA₂, hg₂⟩
      rw [mem_powersetCard] at hA₁ hA₂
      simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset] at hg₁ hg₂
      have hAeq : p₁.1 = p₂.1 := by
        ext x
        constructor
        · intro hx₁
          have hxU : x ∈ U := hA₁.1 hx₁
          have hval := congrFun hfp x
          simp only [hx₁, ↓reduceIte] at hval
          by_contra hx₂
          simp only [hx₂, ↓reduceIte] at hval
          have hxUA₂ : x ∈ U \ p₂.1 := mem_sdiff.mpr ⟨hxU, hx₂⟩
          have hgx₂ := hg₂.1 x
          simp only [hxUA₂, ↓reduceIte] at hgx₂
          rw [← hval] at hgx₂
          exact hi₀ hgx₂
        · intro hx₂
          have hxU : x ∈ U := hA₂.1 hx₂
          have hval := congrFun hfp x
          simp only [hx₂, ↓reduceIte] at hval
          by_contra hx₁
          simp only [hx₁, ↓reduceIte] at hval
          have hxUA₁ : x ∈ U \ p₁.1 := mem_sdiff.mpr ⟨hxU, hx₁⟩
          have hgx₁ := hg₁.1 x
          simp only [hxUA₁, ↓reduceIte] at hgx₁
          rw [hval] at hgx₁
          exact hi₀ hgx₁
      refine Sigma.ext hAeq (heq_of_eq (funext fun x ↦ ?_))
      by_cases hx₁ : x ∈ p₁.1
      · have hx₂ : x ∈ p₂.1 := hAeq ▸ hx₁
        have hxUA₁ : x ∉ U \ p₁.1 := fun h ↦ (mem_sdiff.mp h).2 hx₁
        have hxUA₂ : x ∉ U \ p₂.1 := fun h ↦ (mem_sdiff.mp h).2 hx₂
        have hgx₁ := hg₁.1 x
        have hgx₂ := hg₂.1 x
        simp only [hxUA₁, hxUA₂, ↓reduceIte, mem_singleton] at hgx₁ hgx₂
        rw [hgx₁, hgx₂]
      · have hx₂ : x ∉ p₂.1 := hAeq ▸ hx₁
        have hval := congrFun hfp x
        simpa [hx₁, hx₂] using hval
    · simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset] at hf
      set A := U.filter fun x ↦ f x = i₀
      set g : Fin n → Fin (r + 1) := fun x ↦ if x ∈ U \ A then f x else 0
      refine ⟨⟨A, g⟩, mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨filter_subset _ _, hf.2 i₀ (mem_cons_self i₀ s')⟩
      · simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun x ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hxUA : x ∈ U \ A
          · simp only [g, hxUA, ↓reduceIte]
            have hxU : x ∈ U := (mem_sdiff.mp hxUA).1
            have hxA : x ∉ A := (mem_sdiff.mp hxUA).2
            have hfx := hf.1 x
            simp only [hxU, ↓reduceIte, mem_cons] at hfx
            rcases hfx with h0 | hs'
            · exact False.elim (hxA (mem_filter.mpr ⟨hxU, h0⟩))
            · exact hs'
          · simp only [g, hxUA, ↓reduceIte, mem_singleton]
        · have hfilt : ((U \ A).filter fun x ↦ g x = i) = U.filter fun x ↦ f x = i := by
            ext x
            simp only [mem_filter, mem_sdiff, g]
            constructor
            · rintro ⟨⟨hxU, hxA⟩, hgx⟩
              simp only [hxU, hxA, not_false_eq_true, and_self, ↓reduceIte] at hgx
              exact ⟨hxU, hgx⟩
            · rintro ⟨hxU, hfx⟩
              have hxA : x ∉ A := by
                intro hmem
                rw [mem_filter] at hmem
                rw [hfx] at hmem
                exact hi₀ (hmem.2 ▸ hi)
              exact ⟨⟨hxU, hxA⟩, by simp [hxU, hxA, hfx]⟩
          rw [hfilt, hf.2 i (mem_cons.mpr (Or.inr hi))]
      · funext x
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          exact (mem_filter.mp hxA).2.symm
        · simp only [hxA, ↓reduceIte, g]
          by_cases hxU : x ∈ U
          · have hxUA : x ∈ U \ A := mem_sdiff.mpr ⟨hxU, hxA⟩
            simp only [hxUA, ↓reduceIte]
          · have hxUA : x ∉ U \ A := fun h ↦ hxU (mem_sdiff.mp h).1
            have hfx := hf.1 x
            simp only [hxU, hxUA, ↓reduceIte, mem_singleton] at hfx ⊢
            exact hfx.symm

private lemma card_sublevelSet_of_mem_orderedPartitionsOn {n r : ℕ} {a : Fin (r + 1) → ℕ}
    {f : Fin n → Fin (r + 1)} (hf : f ∈ orderedPartitionsOn univ univ a) (j : Fin r) :
    #(sublevelSet f j) = gapRank a j := by
  simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset, mem_univ,
    ↓reduceIte] at hf
  rw [gapRank_def]
  have hpart : sublevelSet f j =
      (univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ j.1).biUnion
        (fun i ↦ univ.filter fun x : Fin n ↦ f x = i) := by
    ext x
    simp only [sublevelSet, mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hx ↦ ⟨f x, hx, rfl⟩, fun ⟨i, hi, hfi⟩ ↦ hfi ▸ hi⟩
  rw [hpart, card_biUnion]
  · refine sum_congr rfl fun i _ ↦ hf.2 i trivial
  · intro i₁ _ i₂ _ hne
    exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)

/-- The number of strict $r$-term chains in $B_n$ with admissible gap vector
`a ∈ admissibleGapVectors n r` is the multinomial coefficient
$T_{\mathbf{a}} = |\mathcal{P}_{\mathbf{a}}| = \binom{n}{a_0, \ldots, a_r}$
(`chain_covers.tex:115-118, 266`). -/
theorem IsAdmissibleGapVector.card_chainsOfGapVector_eq_multinomial {n r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a) :
    #(chainsOfGapVector n a) = Nat.multinomial univ a := by
  have hsum : ∑ i ∈ (univ : Finset (Fin (r + 1))), a i = #(univ : Finset (Fin n)) := by
    simp [ha.sum_eq]
  rw [← card_orderedPartitionsOn univ univ a hsum]
  refine Eq.symm (card_bij (fun f _ ↦ chainOfOrderedPartition f)
    (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ hchain ↦ ?_) (fun D hD ↦ ?_))
  · have hchain : IsBooleanChain n (chainOfOrderedPartition f) := by
      rw [isBooleanChain_iff_forall]
      intro A hA B hB _
      rcases mem_image.mp hA with ⟨j₁, _, rfl⟩
      rcases mem_image.mp hB with ⟨j₂, _, rfl⟩
      rcases le_total j₁.1 j₂.1 with h12 | h21
      · refine Or.inl fun x hx ↦ ?_
        rw [sublevelSet, mem_filter] at hx ⊢
        exact ⟨mem_univ _, le_trans hx.2 h12⟩
      · refine Or.inr fun x hx ↦ ?_
        rw [sublevelSet, mem_filter] at hx ⊢
        exact ⟨mem_univ _, le_trans hx.2 h21⟩
    have hinj : Function.Injective (sublevelSet f) := by
      intro j₁ j₂ hsub
      have hcard := congrArg Finset.card hsub
      rw [card_sublevelSet_of_mem_orderedPartitionsOn hf j₁,
        card_sublevelSet_of_mem_orderedPartitionsOn hf j₂] at hcard
      exact ha.strictMono_gapRank.injective hcard
    rw [mem_chainsOfGapVector_iff]
    refine ⟨hchain, ?_, ?_⟩
    · rw [chainOfOrderedPartition, card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    · rw [chainOfOrderedPartition, image_image]
      refine image_congr fun j _ ↦ card_sublevelSet_of_mem_orderedPartitionsOn hf j
  · have hkey : ∀ (f : Fin n → Fin (r + 1)),
        f ∈ orderedPartitionsOn univ univ a →
        ∀ x : Fin n, gapIndexOfChain (chainOfOrderedPartition f) x = (f x).1 := by
      intro f hf x
      have hinj : Function.Injective (sublevelSet f) := by
        intro j₁ j₂ hsub
        have hcard := congrArg Finset.card hsub
        rw [card_sublevelSet_of_mem_orderedPartitionsOn hf j₁,
          card_sublevelSet_of_mem_orderedPartitionsOn hf j₂] at hcard
        exact ha.strictMono_gapRank.injective hcard
      rw [gapIndexOfChain_def, chainOfOrderedPartition, filter_image,
        card_image_of_injective _ hinj]
      have hfilt : (univ.filter fun j : Fin r ↦ x ∉ sublevelSet f j) =
          univ.filter fun j : Fin r ↦ j.1 < (f x).1 := by
        ext j
        simp [sublevelSet]
      rw [hfilt]
      have hbij : #(univ.filter fun j : Fin r ↦ j.1 < (f x).1) = #(range (f x).1) := by
        refine card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
        · rw [mem_filter] at hj
          exact mem_range.mpr hj.2
        · rw [mem_range] at hm
          have hmr : m < r := lt_of_lt_of_le hm (Nat.le_of_lt_succ (f x).isLt)
          exact ⟨⟨m, hmr⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
      rw [hbij, card_range]
    funext x
    have h1 := hkey f₁ hf₁ x
    have h2 := hkey f₂ hf₂ x
    rw [hchain] at h1
    exact Fin.ext (h1.symm.trans h2)
  · rcases mem_chainsOfGapVector_iff.mp hD with ⟨hchain, hcardD, himg⟩
    set f : Fin n → Fin (r + 1) := fun x ↦
      ⟨gapIndexOfChain D x, lt_of_le_of_lt (gapIndexOfChain_le_card D x) (by omega)⟩
    have hA_exists : ∀ j : Fin r, ∃ A ∈ D, #A = gapRank a j := by
      intro j
      have hj : gapRank a j ∈ D.image Finset.card := by
        rw [himg]
        exact mem_image_of_mem _ (mem_univ j)
      exact mem_image.mp hj
    have hA_sublevel : ∀ j : Fin r, ∀ A ∈ D, #A = gapRank a j → A = sublevelSet f j := by
      intro j A hA hAcard
      have hcard_lt : #(D.filter fun B ↦ B ⊂ A) = j.1 := by
        have hinj : Set.InjOn Finset.card
            ((D.filter fun B ↦ B ⊂ A) : Set (Finset (Fin n))) :=
          hchain.card_injOn.mono (coe_subset.mpr (filter_subset _ _))
        rw [← Finset.card_image_of_injOn hinj]
        have himg_lt : (D.filter fun B ↦ B ⊂ A).image Finset.card =
            (univ.filter fun k : Fin r ↦ k.1 < j.1).image (gapRank a) := by
          ext m
          simp only [mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨B, ⟨hB, hBA⟩, rfl⟩
            have hm : #B ∈ univ.image (gapRank a) := by
              rw [← himg]
              exact mem_image_of_mem _ hB
            rcases mem_image.mp hm with ⟨k, _, hk⟩
            refine ⟨k, ?_, hk⟩
            have hlt : gapRank a k < gapRank a j := by
              rw [hk, ← hAcard]
              exact card_lt_card hBA
            exact ha.strictMono_gapRank.lt_iff_lt.mp hlt
          · rintro ⟨k, hkj, rfl⟩
            rcases hA_exists k with ⟨B, hB, hBk⟩
            refine ⟨B, ⟨hB, ?_⟩, hBk⟩
            rw [hchain.ssubset_iff_card_lt hB hA, hBk, hAcard]
            exact ha.strictMono_gapRank hkj
        rw [himg_lt, card_image_of_injective _ ha.strictMono_gapRank.injective]
        have hbij : #(univ.filter fun k : Fin r ↦ k.1 < j.1) = #(range j.1) := by
          refine card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
            fun m hm ↦ ?_
          · rw [mem_filter] at hk
            exact mem_range.mpr hk.2
          · rw [mem_range] at hm
            exact ⟨⟨m, lt_trans hm j.isLt⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
        rw [hbij, card_range]
      ext x
      rw [sublevelSet, mem_filter]
      simp only [mem_univ, true_and, f, gapIndexOfChain_def]
      constructor
      · intro hxA
        rw [← hcard_lt]
        refine card_le_card fun B hB ↦ ?_
        rw [mem_filter] at hB ⊢
        refine ⟨hB.1, ?_⟩
        by_cases hBA : B = A
        · subst hBA
          exact False.elim (hB.2 hxA)
        · rcases isBooleanChain_iff_forall.mp hchain B hB.1 A hA hBA with hsub | hsub
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hBA⟩
          · exact False.elim (hB.2 (hsub hxA))
      · intro hle
        by_contra hxA
        have hssub : D.filter (fun B ↦ B ⊂ A) ⊂ D.filter (fun B ↦ x ∉ B) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun B hB ↦ ?_, ?_⟩
          · rw [mem_filter] at hB ⊢
            exact ⟨hB.1, fun hxB ↦ hxA (hB.2.1 hxB)⟩
          · intro heq
            have hAmem : A ∈ D.filter (fun B ↦ x ∉ B) := mem_filter.mpr ⟨hA, hxA⟩
            rw [← heq, mem_filter] at hAmem
            exact ssubset_irrefl A hAmem.2
        have hlt := card_lt_card hssub
        omega
    have hD_eq : chainOfOrderedPartition f = D := by
      ext A
      simp only [chainOfOrderedPartition, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hA_exists j with ⟨B, hB, hBcard⟩
        rwa [← hA_sublevel j B hB hBcard]
      · intro hA
        have hAcard : #A ∈ univ.image (gapRank a) := by
          rw [← himg]
          exact mem_image_of_mem _ hA
        rcases mem_image.mp hAcard with ⟨j, _, hj⟩
        exact ⟨j, (hA_sublevel j A hA hj.symm).symm⟩
    refine ⟨f, ?_, hD_eq⟩
    simp only [orderedPartitionsOn, mem_filter, Fintype.mem_piFinset, mem_univ,
      ↓reduceIte]
    refine ⟨fun _ ↦ trivial, fun i _ ↦ ?_⟩
    by_cases hir : i.1 < r
    · let j : Fin r := ⟨i.1, hir⟩
      rcases hA_exists j with ⟨A, hA, hAcard⟩
      have hAj := hA_sublevel j A hA hAcard
      by_cases hi0 : i.1 = 0
      · have hfilt : (univ.filter fun x : Fin n ↦ f x = i) = sublevelSet f j := by
          ext x
          simp only [sublevelSet, mem_filter, mem_univ, true_and, Fin.ext_iff, j]
          omega
        rw [hfilt, ← hAj, hAcard, gapRank_def]
        have h0 : (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j.1) = {i} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, j]
          omega
        rw [h0, sum_singleton]
      · have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
        let j' : Fin r := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hir⟩
        rcases hA_exists j' with ⟨A', hA', hA'card⟩
        have hAj' := hA_sublevel j' A' hA' hA'card
        have hsub : sublevelSet f j' ⊆ sublevelSet f j := by
          intro x hx
          rw [sublevelSet, mem_filter] at hx ⊢
          exact ⟨mem_univ _, le_trans hx.2 (Nat.sub_le _ _)⟩
        have hfilt : (univ.filter fun x : Fin n ↦ f x = i) =
            sublevelSet f j \ sublevelSet f j' := by
          ext x
          simp only [sublevelSet, mem_sdiff, mem_filter, mem_univ, true_and, Fin.ext_iff, j, j']
          omega
        rw [hfilt, card_sdiff, inter_eq_left.mpr hsub, ← hAj, ← hAj', hAcard, hA'card,
          gapRank_def, gapRank_def]
        have hins : (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j.1) =
            insert i (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j'.1) := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j, j']
          omega
        have hnotMem : i ∉ univ.filter (fun k : Fin (r + 1) ↦ k.1 ≤ j'.1) := by
          simp only [mem_filter, mem_univ, true_and, j']
          omega
        rw [hins, sum_insert hnotMem, Nat.add_sub_cancel_right]
    · have hi_lt := i.isLt
      have hieq : i.1 = r := by omega
      by_cases hr0 : r = 0
      · subst hr0
        have hfilt : (univ.filter fun x : Fin n ↦ f x = i) = univ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, iff_true, Fin.ext_iff]
          have hfx := (f x).isLt
          omega
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
        have h0 : (univ : Finset (Fin 1)) = {i} := by
          ext k
          simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]
          have hkx := k.isLt
          omega
        have hsum0 := ha.sum_eq
        rw [h0, sum_singleton] at hsum0
        exact hsum0.symm
      · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
        let jlast : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩
        rcases hA_exists jlast with ⟨Alast, hAlast, hAlast_card⟩
        have hAjlast := hA_sublevel jlast Alast hAlast hAlast_card
        have hfilt : (univ.filter fun x : Fin n ↦ f x = i) = univ \ sublevelSet f jlast := by
          ext x
          simp only [sublevelSet, mem_sdiff, mem_filter, mem_univ, true_and, Fin.ext_iff, jlast]
          have hfx := (f x).isLt
          omega
        have hins : (univ : Finset (Fin (r + 1))) =
            insert i (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ jlast.1) := by
          ext k
          simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff, jlast]
          have hkx := k.isLt
          omega
        have hnotMem : i ∉ univ.filter (fun k : Fin (r + 1) ↦ k.1 ≤ jlast.1) := by
          simp only [mem_filter, mem_univ, true_and, jlast]
          omega
        have hsum_split : n = a i + gapRank a jlast := by
          have h1 := ha.sum_eq.symm
          rw [hins, sum_insert hnotMem, ← gapRank_def] at h1
          exact h1
        rw [hfilt, card_sdiff, inter_eq_left.mpr (subset_univ _),
          Finset.card_univ, Fintype.card_fin, ← hAjlast, hAlast_card, hsum_split,
          Nat.add_sub_cancel_right]

/-! ### 1.5 Fiber-size uniformity of maximal chain extensions and Proposition 1.2 -/

theorem chainOfPermGapVector_mul {n r : ℕ} (a : Fin (r + 1) → ℕ)
    (π σ : Equiv.Perm (Fin n)) :
    chainOfPermGapVector a (π * σ) =
      (chainOfPermGapVector a σ).image fun A ↦ A.map π.toEmbedding := by
  rw [chainOfPermGapVector_def, chainOfPermGapVector_def, image_image]
  refine image_congr fun j _ ↦ initialSegmentOfPerm_mul π σ (gapRank a j)

theorem chainOfPermGapVector_eq_iff_inv_mul_eq_one {n r : ℕ} (a : Fin (r + 1) → ℕ)
    (π π₀ : Equiv.Perm (Fin n)) :
    chainOfPermGapVector a π = chainOfPermGapVector a π₀ ↔
      chainOfPermGapVector a (π₀⁻¹ * π) = chainOfPermGapVector a 1 := by
  constructor
  · intro h
    have himg := congrArg (fun D : Finset (Finset (Fin n)) ↦
      D.image fun A ↦ A.map π₀⁻¹.toEmbedding) h
    simpa [← chainOfPermGapVector_mul] using himg
  · intro h
    have himg := congrArg (fun D : Finset (Finset (Fin n)) ↦
      D.image fun A ↦ A.map π₀.toEmbedding) h
    simpa [← chainOfPermGapVector_mul] using himg

/-- For any admissible gap vector `a ∈ admissibleGapVectors n r` and any strict $r$-chain
`D ∈ chainsOfGapVector n a`, the number of permutations `π : Equiv.Perm (Fin n)` whose maximal
chain covers `D` is `∏ i : Fin (r + 1), (a i).factorial` (`chain_covers.tex:361-364`). -/
theorem IsAdmissibleGapVector.card_perms_covering_eq_prod_factorial {n r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a)
    {D : Finset (Finset (Fin n))} (hD : D ∈ chainsOfGapVector n a) :
    #(univ.filter fun π : Equiv.Perm (Fin n) ↦ ChainCovers (maximalChainOfPerm π) D) =
      ∏ i : Fin (r + 1), (a i).factorial := by
  set stab := univ.filter fun σ : Equiv.Perm (Fin n) ↦
    chainOfPermGapVector a σ = chainOfPermGapVector a 1
  have hfiber_eq : ∀ E ∈ chainsOfGapVector n a,
      #(univ.filter fun π : Equiv.Perm (Fin n) ↦ ChainCovers (maximalChainOfPerm π) E) =
        #stab := by
    intro E hE
    have hEchain : IsBooleanChain n E := (mem_chainsOfGapVector_iff.mp hE).1
    set π₀ := extendChainToPerm E
    have hπ₀cov : ChainCovers (maximalChainOfPerm π₀) E :=
      hEchain.chainCovers_maximalChainOfPerm_extendChainToPerm
    have hπ₀eq : chainOfPermGapVector a π₀ = E :=
      (ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hE π₀).mp hπ₀cov
    refine card_bij (fun π _ ↦ π₀⁻¹ * π) (fun π hπ ↦ ?_) (fun π₁ _ π₂ _ h ↦ ?_) fun σ hσ ↦ ?_
    · rw [mem_filter] at hπ ⊢
      refine ⟨mem_univ _, ?_⟩
      have heq : chainOfPermGapVector a π = chainOfPermGapVector a π₀ := by
        rw [hπ₀eq]
        exact (ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hE π).mp hπ.2
      exact (chainOfPermGapVector_eq_iff_inv_mul_eq_one a π π₀).mp heq
    · exact mul_left_cancel h
    · rw [mem_filter] at hσ
      refine ⟨π₀ * σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      rw [ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hE (π₀ * σ), ← hπ₀eq]
      exact (chainOfPermGapVector_eq_iff_inv_mul_eq_one a (π₀ * σ) π₀).mpr (by simpa using hσ.2)
  have htotal : #(chainsOfGapVector n a) * #stab = n.factorial := by
    have hpart : (∑ E ∈ chainsOfGapVector n a,
        #(univ.filter fun π : Equiv.Perm (Fin n) ↦ ChainCovers (maximalChainOfPerm π) E)) =
        #(univ : Finset (Equiv.Perm (Fin n))) := by
      rw [← card_biUnion]
      · congr 1
        ext π
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨chainOfPermGapVector a π, ha.chainOfPermGapVector_mem_chainsOfGapVector π,
          chainCovers_maximalChainOfPerm_chainOfPermGapVector ha π⟩
      · intro E₁ hE₁ E₂ hE₂ hne
        exact disjoint_left.mpr fun π hπ₁ hπ₂ ↦ by
          rw [mem_filter] at hπ₁ hπ₂
          exact hne
            ((isBooleanChain_maximalChainOfPerm π).eq_of_mem_chainsOfGapVector_of_chainCovers
              hE₁ hE₂ hπ₁.2 hπ₂.2)
    have hsum_const : (∑ E ∈ chainsOfGapVector n a,
        #(univ.filter fun π : Equiv.Perm (Fin n) ↦ ChainCovers (maximalChainOfPerm π) E)) =
        #(chainsOfGapVector n a) * #stab := by
      rw [sum_congr rfl hfiber_eq, sum_const, smul_eq_mul]
    rw [← hsum_const, hpart, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hspec : (∏ i : Fin (r + 1), (a i).factorial) * Nat.multinomial univ a = n.factorial := by
    rw [Nat.multinomial_spec, ha.sum_eq]
  rw [hfiber_eq D hD]
  rw [ha.card_chainsOfGapVector_eq_multinomial, mul_comm] at htotal
  have hpos : 0 < Nat.multinomial univ a := Nat.multinomial_pos univ a
  exact Nat.eq_of_mul_eq_mul_right hpos (htotal.trans hspec.symm)

/-- For every `a ∈ admissibleGapVectors n r`, any chain cover `𝒞` of strict $r$-term chains in
$B_n$ has cardinality at least `#(chainsOfGapVector n a) = Nat.multinomial univ a`
(`chain_covers.tex:133-135`). -/
theorem IsAdmissibleGapVector.multinomial_le_card_of_isChainCover {n r : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a)
    {𝒞 : Finset (Finset (Finset (Fin n)))} (h𝒞 : IsChainCover n r 𝒞) :
    Nat.multinomial univ a ≤ #𝒞 := by
  rw [← ha.card_chainsOfGapVector_eq_multinomial]
  have hsub : chainsOfGapVector n a ⊆
      𝒞.biUnion (fun C ↦ (chainsOfGapVector n a).filter fun D ↦ ChainCovers C D) := by
    intro D hD
    rcases h𝒞.exists_chainCovers (chainsOfGapVector_subset_strictChains n a hD) with ⟨C, hC, hcov⟩
    exact mem_biUnion.mpr ⟨C, hC, mem_filter.mpr ⟨hD, hcov⟩⟩
  calc
    #(chainsOfGapVector n a)
        ≤ #(𝒞.biUnion fun C ↦ (chainsOfGapVector n a).filter fun D ↦ ChainCovers C D) :=
          card_le_card hsub
    _ ≤ ∑ C ∈ 𝒞, #((chainsOfGapVector n a).filter fun D ↦ ChainCovers C D) :=
          card_biUnion_le
    _ ≤ ∑ _C ∈ 𝒞, 1 := by
          refine sum_le_sum fun C hC ↦ ?_
          rw [Finset.card_le_one_iff]
          intro D₁ D₂ hD₁ hD₂
          rw [mem_filter] at hD₁ hD₂
          exact (h𝒞.isBooleanChain hC).eq_of_mem_chainsOfGapVector_of_chainCovers
            hD₁.1 hD₂.1 hD₁.2 hD₂.2
    _ = #𝒞 := by simp

/-- **Proposition 1.2 (Layered lower bound)** (`\label{prop:layered-lower}`,
`chain_covers.tex:126-135`): For all $n$ and $r$, $N(n, r) \ge M(n, r)$. -/
theorem layeredMax_le_chainCoverNumber (n r : ℕ) :
    layeredMax n r ≤ chainCoverNumber n r := by
  rw [le_chainCoverNumber_iff, layeredMax_def]
  intro 𝒞 h𝒞
  exact Finset.sup_le fun a ha ↦
    (mem_admissibleGapVectors_iff.mp ha).multinomial_le_card_of_isChainCover h𝒞

/-! ### 1.6 Nonemptiness and cardinality of $\mathcal{A}_{n,r}$ and partition of `strictChains` -/

/-- From any $r$-element subset $S \subseteq \{0, \ldots, n\}$, the finite differences of its sorted
enumeration `S.orderEmbOfFin hS` form an admissible gap vector `a ∈ admissibleGapVectors n r` with
`univ.image (gapRank a) = S`. -/
theorem exists_mem_admissibleGapVectors_image_gapRank_eq {n r : ℕ} {S : Finset ℕ}
    (hSsub : S ⊆ range (n + 1)) (hScard : #S = r) :
    ∃ a ∈ admissibleGapVectors n r, univ.image (gapRank a) = S := by
  let e : Fin r ↪o ℕ := S.orderEmbOfFin hScard
  have he_le : ∀ j : Fin r, e j ≤ n := fun j ↦
    Nat.lt_succ_iff.mp (mem_range.mp (hSsub (orderEmbOfFin_mem S hScard j)))
  let val : ℕ → ℕ := fun k ↦ if hk : k < r then e ⟨k, hk⟩ else n
  have hval_mono : ∀ m < r, val m ≤ val (m + 1) := by
    intro m hm
    by_cases hm1 : m + 1 < r
    · have hlt : e ⟨m, hm⟩ < e ⟨m + 1, hm1⟩ := e.strictMono (Nat.lt_succ_self m)
      simp only [val, hm, hm1, ↓reduceDIte]
      omega
    · have hle := he_le ⟨m, hm⟩
      simp only [val, hm, hm1, ↓reduceDIte]
      exact hle
  let a : Fin (r + 1) → ℕ := fun i ↦ if i.1 = 0 then val 0 else val i.1 - val (i.1 - 1)
  have hpartial : ∀ k ≤ r,
      (∑ i ∈ univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ k), a i) = val k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ 0) = {⟨0, Nat.zero_lt_succ r⟩} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        omega
      rw [h0, sum_singleton]
      simp [a]
    | succ m ih =>
      intro hm1
      have hm : m < r := Nat.lt_of_succ_le hm1
      let im1 : Fin (r + 1) := ⟨m + 1, Nat.lt_succ_of_le hm1⟩
      have hins : (univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ m + 1) =
          insert im1 (univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ m) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, im1]
        omega
      have hnotMem : im1 ∉ univ.filter (fun i : Fin (r + 1) ↦ i.1 ≤ m) := by
        simp [mem_filter, im1]
      rw [hins, sum_insert hnotMem, ih (le_of_lt hm)]
      have him1 : a im1 = val (m + 1) - val m := by
        simp [a, im1]
      have hle := hval_mono m hm
      omega
  have ha : IsAdmissibleGapVector n r a := by
    rw [isAdmissibleGapVector_iff]
    refine ⟨?_, ?_⟩
    · have huniv : (univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ r) = univ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact Nat.le_of_lt_succ i.isLt
      rw [← huniv, hpartial r le_rfl]
      simp [val]
    · intro i hi0 hir
      have hi0' : i.1 ≠ 0 := by omega
      have hai : a i = val i.1 - val (i.1 - 1) := by
        dsimp [a]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi0' h)
      have him1 : i.1 - 1 < r := lt_of_le_of_lt (Nat.sub_le _ _) hir
      have hlt : e ⟨i.1 - 1, him1⟩ < e ⟨i.1, hir⟩ := by
        apply e.strictMono
        change i.1 - 1 < i.1
        omega
      have hvi : val i.1 = e ⟨i.1, hir⟩ := by simp [val, hir]
      have hvim1 : val (i.1 - 1) = e ⟨i.1 - 1, him1⟩ := by simp [val, him1]
      omega
  refine ⟨a, mem_admissibleGapVectors_iff.mpr ha, ?_⟩
  have hrank_eq : ∀ j : Fin r, gapRank a j = e j := by
    intro j
    rw [gapRank_def, hpartial j.1 (le_of_lt j.isLt)]
    simp [val, j.isLt]
  ext m
  simp only [mem_image, mem_univ, true_and, hrank_eq]
  rw [← Set.mem_range, range_orderEmbOfFin S hScard, mem_coe]

/-- For $r \le n + 1$, the set of admissible gap vectors $\mathcal{A}_{n,r}$ is nonempty. -/
theorem admissibleGapVectors_nonempty {n r : ℕ} (_hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    (admissibleGapVectors n r).Nonempty := by
  have hcard : #(range r) = r := card_range r
  have hsub : range r ⊆ range (n + 1) := range_mono hrn
  rcases exists_mem_admissibleGapVectors_image_gapRank_eq hsub hcard with ⟨a, ha, _⟩
  exact ⟨a, ha⟩

/-- For $1 \le r \le n + 1$, there exists a balanced admissible gap vector
`m ∈ admissibleGapVectors n r` attaining $M(n, r) = \binom{n}{m_0, \ldots, m_r} \ge 1$
(`chain_covers.tex:122-124, 268-273`). -/
theorem exists_mem_admissibleGapVectors_eq_layeredMax {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    ∃ m ∈ admissibleGapVectors n r, Nat.multinomial univ m = layeredMax n r := by
  rw [layeredMax_def]
  rcases exists_mem_eq_sup (admissibleGapVectors n r)
    (admissibleGapVectors_nonempty hr1 hrn) (fun a ↦ Nat.multinomial univ a) with ⟨m, hm, heq⟩
  exact ⟨m, hm, heq.symm⟩

theorem layeredMax_pos {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    0 < layeredMax n r := by
  rcases exists_mem_admissibleGapVectors_eq_layeredMax hr1 hrn with ⟨m, _, hm⟩
  rw [← hm]
  exact Nat.multinomial_pos univ m

/-- The total number of admissible gap vectors in $\mathcal{A}_{n,r}$ is at most $\binom{n+1}{r}$
(and for $1 \le r$, equals $\binom{n+1}{r}$; `chain_covers.tex:422`). -/
theorem card_admissibleGapVectors_le_choose (n r : ℕ) :
    #(admissibleGapVectors n r) ≤ (n + 1).choose r := by
  have hpow : #(powersetCard r (range (n + 1))) = (n + 1).choose r := by
    rw [card_powersetCard, card_range]
  rw [← hpow]
  refine card_le_card_of_injOn
    (fun a ↦ univ.image (gapRank a))
    (fun a ha ↦ ?_)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
  · rw [mem_coe, mem_admissibleGapVectors_iff] at ha
    rw [mem_coe, mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases mem_image.mp hk with ⟨j, _, rfl⟩
      rw [mem_range, Nat.lt_succ_iff]
      exact ha.gapRank_le j
    · rw [card_image_of_injective _ ha.strictMono_gapRank.injective,
        Finset.card_univ, Fintype.card_fin]
  · rw [mem_coe, mem_admissibleGapVectors_iff] at ha₁ ha₂
    have hrange : Set.range (gapRank a₁) = Set.range (gapRank a₂) := by
      have hcoe := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) heq
      simpa [coe_image, coe_univ, Set.image_univ] using hcoe
    have hrank : gapRank a₁ = gapRank a₂ :=
      (StrictMono.range_inj_of_wellFoundedLT ha₁.strictMono_gapRank ha₂.strictMono_gapRank).mp
        hrange
    ext i
    by_cases hir : i.1 < r
    · let j : Fin r := ⟨i.1, hir⟩
      by_cases hi0 : i.1 = 0
      · have h0 : (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j.1) = {i} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, j]
          omega
        have hj₁ : gapRank a₁ j = a₁ i := by
          rw [gapRank_def, h0, sum_singleton]
        have hj₂ : gapRank a₂ j = a₂ i := by
          rw [gapRank_def, h0, sum_singleton]
        rw [← hj₁, ← hj₂, hrank]
      · let j' : Fin r := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hir⟩
        have hins : (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j.1) =
            insert i (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ j'.1) := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j, j']
          omega
        have hnotMem : i ∉ univ.filter (fun k : Fin (r + 1) ↦ k.1 ≤ j'.1) := by
          simp only [mem_filter, mem_univ, true_and, j']
          omega
        have hj₁ : gapRank a₁ j = a₁ i + gapRank a₁ j' := by
          rw [gapRank_def, gapRank_def, hins, sum_insert hnotMem]
        have hj₂ : gapRank a₂ j = a₂ i + gapRank a₂ j' := by
          rw [gapRank_def, gapRank_def, hins, sum_insert hnotMem]
        have heq₁ := congrFun hrank j
        have heq₂ := congrFun hrank j'
        omega
    · have hi_lt := i.isLt
      have hieq : i.1 = r := by omega
      by_cases hr0 : r = 0
      · subst hr0
        have h0 : (univ : Finset (Fin 1)) = {i} := by
          ext k
          simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]
          have hk := k.isLt
          omega
        have hs₁ := ha₁.sum_eq
        have hs₂ := ha₂.sum_eq
        rw [h0, sum_singleton] at hs₁ hs₂
        omega
      · let jlast : Fin r := ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.zero_lt_one⟩
        have hins : (univ : Finset (Fin (r + 1))) =
            insert i (univ.filter fun k : Fin (r + 1) ↦ k.1 ≤ jlast.1) := by
          ext k
          simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff, jlast]
          have hk := k.isLt
          omega
        have hnotMem : i ∉ univ.filter (fun k : Fin (r + 1) ↦ k.1 ≤ jlast.1) := by
          simp only [mem_filter, mem_univ, true_and, jlast]
          omega
        have hs₁ : n = a₁ i + gapRank a₁ jlast := by
          have h1 := ha₁.sum_eq.symm
          rw [hins, sum_insert hnotMem, ← gapRank_def] at h1
          exact h1
        have hs₂ : n = a₂ i + gapRank a₂ jlast := by
          have h2 := ha₂.sum_eq.symm
          rw [hins, sum_insert hnotMem, ← gapRank_def] at h2
          exact h2
        have heq_last := congrFun hrank jlast
        omega

/-- Every strict $r$-term chain in $B_n$ belongs to `chainsOfGapVector n a` for some
`a ∈ admissibleGapVectors n r`. -/
theorem strictChains_eq_biUnion_chainsOfGapVector (n r : ℕ) :
    strictChains n r = (admissibleGapVectors n r).biUnion (chainsOfGapVector n) := by
  ext D
  simp only [mem_biUnion]
  constructor
  · intro hD
    rcases mem_strictChains_iff.mp hD with ⟨hchain, hcardD⟩
    have hsub : D.image Finset.card ⊆ range (n + 1) := by
      intro k hk
      rcases mem_image.mp hk with ⟨A, _, rfl⟩
      rw [mem_range, Nat.lt_succ_iff]
      exact (card_le_univ A).trans (by simp)
    have hcard_img : #(D.image Finset.card) = r := by
      rw [Finset.card_image_of_injOn hchain.card_injOn, hcardD]
    rcases exists_mem_admissibleGapVectors_image_gapRank_eq hsub hcard_img with ⟨a, ha, himg⟩
    exact ⟨a, ha, mem_chainsOfGapVector_iff.mpr ⟨hchain, hcardD, himg.symm⟩⟩
  · rintro ⟨a, _, hD⟩
    exact chainsOfGapVector_subset_strictChains n a hD

end Papers.arxiv_2606_29385

end
