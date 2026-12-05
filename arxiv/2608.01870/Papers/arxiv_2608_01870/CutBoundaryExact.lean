module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.CutBoundary

/-!
# Exact Edge Boundary Formula for `S_n`

This module formalizes the exact boundary count and upper bound (,
, lines 714–764) of Section 4 of Xiongxin Yang,
*$0/1$-Polytopes with Exponentially Small Edge Expansion* (`arXiv:2608.01870`), in Lean with
standard axioms:

1. **`lemma_cut_boundary_exact`**: for every `n \ge 1`,
   `|\delta_{G_n}(S_n)| = \sum_{r=0}^n A_{r, r} (4(n - r) + 5r / 3)`.
2. **`lemma_cut_boundary`**: for every `n \ge 1`,
   `|\delta_{G_n}(S_n)| \le 4n \sum_{r=0}^n A_{r, r}`.

## Main declarations

- `Papers.arxiv_2608_01870.lemma_cut_boundary_exact`,
  `Papers.arxiv_2608_01870.lemma_cut_boundary`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 4,  &  (lines 714–764):
  `lemma_cut_boundary_exact`, `lemma_cut_boundary`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

section CutBoundary

private def attachFirstEmb {n : ℕ} (x : Fin (4 * n) → ℝ) :
    Fin n ↪ (Fin (4 * n) → ℝ) × Fin n :=
  ⟨fun i ↦ (x, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private def attachSecondEmb {n : ℕ} (x : Fin (4 * n) → ℝ) :
    (Fin n × (Fin 2 → ℝ)) ↪ (Fin (4 * n) → ℝ) × Fin n × (Fin 2 → ℝ) :=
  ⟨fun jw ↦ (x, jw.1, jw.2), fun _ _ h ↦
    Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2⟩

private lemma card_filter_update_eq_vec00 {n : ℕ} [DecidableEq (Fin 2 → ℝ)]
    (f : Fin n → Fin 2 → ℝ) (i : Fin n) (hi : f i ≠ vec00) :
    (Finset.univ.filter fun i' : Fin n ↦ Function.update f i vec00 i' ≠ vec00).card + 1 =
      (Finset.univ.filter fun i' : Fin n ↦ f i' ≠ vec00).card := by
  have heq : (Finset.univ.filter fun i' : Fin n ↦ Function.update f i vec00 i' ≠ vec00) =
      (Finset.univ.filter fun i' : Fin n ↦ f i' ≠ vec00).erase i := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Function.update_apply]
    by_cases h : i' = i
    · subst h; simp
    · simp [h]
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma card_filter_update_ne_vec00 {n : ℕ} [DecidableEq (Fin 2 → ℝ)]
    (g : Fin n → Fin 2 → ℝ) (j : Fin n) (hj : g j = vec00) {w : Fin 2 → ℝ} (hw : w ≠ vec00) :
    (Finset.univ.filter fun j' : Fin n ↦ Function.update g j w j' ≠ vec00).card =
      (Finset.univ.filter fun j' : Fin n ↦ g j' ≠ vec00).card + 1 := by
  have heq : (Finset.univ.filter fun j' : Fin n ↦ Function.update g j w j' ≠ vec00) =
      insert j (Finset.univ.filter fun j' : Fin n ↦ g j' ≠ vec00) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Function.update_apply]
    by_cases h : j' = j
    · subst h; simp [hw]
    · simp [h]
  rw [heq, Finset.card_insert_of_notMem]
  simp [hj]

private lemma card_activeFirstGroup_snoc (n : ℕ) (z : Fin (4 * n) → ℝ) (b : ℝ) :
    (activeFirstGroup n (Fin.snoc z b)).card =
      (Finset.univ.filter fun i' ↦ block1 n z i' ≠ vec00).card := by
  classical
  congr 1
  ext i'
  simp only [mem_activeFirstGroup_iff, Fin.init_snoc, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_activeSecondGroup_snoc (n : ℕ) (z : Fin (4 * n) → ℝ) (b : ℝ) :
    (activeSecondGroup n (Fin.snoc z b)).card =
      (Finset.univ.filter fun j' ↦ block2 n z j' ≠ vec00).card := by
  classical
  congr 1
  ext j'
  simp only [mem_activeSecondGroup_iff, Fin.init_snoc, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_diag_lower_Q_deact (n r : ℕ) :
    3 * (((finsetLowerPointsX n) ×ˢ Finset.univ).filter fun p : (Fin (4 * n) → ℝ) × Fin n ↦
      (activeFirstGroup n (Fin.snoc p.1 0)).card = r ∧
        (activeSecondGroup n (Fin.snoc p.1 0)).card = r ∧
        p.2 ∈ activeFirstGroup n (Fin.snoc p.1 0) ∧
        block1 n p.1 p.2 ≠ vec11).card =
      2 * r * profileCountA n r r := by
  classical
  let nonC3 : Finset (Fin 2 → ℝ) := {vec10, vec01, vec11}
  let nonC2 : Finset (Fin 2 → ℝ) := {vec10, vec01}
  let nonD2 : Finset (Fin 2 → ℝ) := {vec10, vec01}
  have hnonC2_card : nonC2.card = 2 := Finset.card_pair vec10_ne_vec01
  have hnonC3_card : nonC3.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair vec01_ne_vec11]
    simp [vec10_ne_vec01, vec10_ne_vec11]
  have hnonD2_card : nonD2.card = 2 := Finset.card_pair vec10_ne_vec01
  let idx := ((Finset.univ : Finset (Fin n)).powersetCard r).sigma fun K ↦
    K.attach ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard r)
  let fiber :
      (Σ K : Finset (Fin n), {x // x ∈ K} × Finset (Fin n)) →
        Finset ((Fin (4 * n) → ℝ) × Fin n) :=
    fun s ↦
      (((Fintype.piFinset fun i : Fin n ↦
          if i = s.2.1.1 then nonC2 else if i ∈ s.1 then nonC3 else {vec00}) ×ˢ
        (Fintype.piFinset fun j : Fin n ↦
          if j ∈ s.2.2 then nonD2 else {vec00})).map
        ⟨fun fg ↦ (mkBlocks n fg.1 fg.2, s.2.1.1), fun a b h ↦ by
          have h1 := congrArg (block1 n ·) (Prod.mk.inj h).1
          have h2 := congrArg (block2 n ·) (Prod.mk.inj h).1
          exact Prod.ext (funext fun i ↦ by simpa using congrFun h1 i)
            (funext fun j ↦ by simpa using congrFun h2 j)⟩)
  have hpart :
      (((finsetLowerPointsX n) ×ˢ Finset.univ).filter fun p : (Fin (4 * n) → ℝ) × Fin n ↦
        (activeFirstGroup n (Fin.snoc p.1 0)).card = r ∧
          (activeSecondGroup n (Fin.snoc p.1 0)).card = r ∧
          p.2 ∈ activeFirstGroup n (Fin.snoc p.1 0) ∧
          block1 n p.1 p.2 ≠ vec11) = idx.biUnion fiber := by
    ext ⟨x, i⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, idx,
      Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_attach, fiber, Finset.mem_map, Fintype.mem_piFinset, Prod.exists]
    constructor
    · rintro ⟨hx, hKr, hLr, hiK, hne11⟩
      have hxX : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hx
      refine ⟨⟨activeFirstGroup n (Fin.snoc x 0),
          ⟨⟨i, hiK⟩, activeSecondGroup n (Fin.snoc x 0)⟩⟩,
        ⟨hKr, hLr⟩, block1 n x, block2 n x, ⟨fun i' ↦ ?_, fun j' ↦ ?_⟩, ?_⟩
      · by_cases hi' : i' = i
        · subst hi'
          have hne00 : block1 n x i' ≠ vec00 := by simpa using hiK
          rcases mem_squareVertsC_iff.mp (hxX.1 i') with h | h | h | h
          · exact False.elim (hne00 h)
          · simp [nonC2, h]
          · simp [nonC2, h]
          · exact False.elim (hne11 h)
        · simp only [hi', ↓reduceIte]
          by_cases hm : i' ∈ activeFirstGroup n (Fin.snoc x 0)
          · simp only [hm, ↓reduceIte]
            have hne00 : block1 n x i' ≠ vec00 := by simpa using hm
            rcases mem_squareVertsC_iff.mp (hxX.1 i') with h | h | h | h
            · exact False.elim (hne00 h)
            · simp [nonC3, h]
            · simp [nonC3, h]
            · simp [nonC3, h]
          · simp only [hm, ↓reduceIte, Finset.mem_singleton]
            simpa using hm
      · by_cases hm : j' ∈ activeSecondGroup n (Fin.snoc x 0)
        · simp only [hm, ↓reduceIte]
          have hne00 : block2 n x j' ≠ vec00 := by simpa using hm
          rcases mem_simplexVertsD_iff.mp (hxX.2 j') with h | h | h
          · exact False.elim (hne00 h)
          · simp [nonD2, h]
          · simp [nonD2, h]
        · simp only [hm, ↓reduceIte, Finset.mem_singleton]
          simpa using hm
      · exact Prod.ext (mkBlocks_block1_block2 n x) rfl
    · rintro ⟨⟨K, ⟨⟨i₀, hi₀⟩, L⟩⟩, ⟨hK_card, hL_card⟩, f, g, ⟨hf, hg⟩, hpair⟩
      dsimp only at hK_card hL_card hpair
      have hx_eq : mkBlocks n f g = x := (Prod.mk.inj hpair).1
      have hi_eq : i₀ = i := (Prod.mk.inj hpair).2
      subst hx_eq; subst hi_eq
      have hI : activeFirstGroup n (Fin.snoc (mkBlocks n f g) 0) = K := by
        ext i'
        simp only [mem_activeFirstGroup_iff, Fin.init_snoc, block1_mkBlocks, ne_eq]
        have hfi := hf i'
        by_cases h1 : i' = i₀
        · subst h1
          simp only [↓reduceIte, nonC2, Finset.mem_insert, Finset.mem_singleton] at hfi
          rcases hfi with h | h <;> simp [h, hi₀, vec00_ne_vec10.symm, vec00_ne_vec01.symm]
        · simp only [h1, ↓reduceIte] at hfi
          by_cases h2 : i' ∈ K
          · simp only [h2, ↓reduceIte, nonC3, Finset.mem_insert, Finset.mem_singleton] at hfi
            rcases hfi with h | h | h <;>
              simp [h, h2, vec00_ne_vec10.symm, vec00_ne_vec01.symm, vec00_ne_vec11.symm]
          · simp only [h2, ↓reduceIte, Finset.mem_singleton] at hfi
            simp [hfi, h2]
      have hJ : activeSecondGroup n (Fin.snoc (mkBlocks n f g) 0) = L := by
        ext j'
        simp only [mem_activeSecondGroup_iff, Fin.init_snoc, block2_mkBlocks, ne_eq]
        have hgj := hg j'
        by_cases h2 : j' ∈ L
        · simp only [h2, ↓reduceIte, nonD2, Finset.mem_insert, Finset.mem_singleton] at hgj
          rcases hgj with h | h <;> simp [h, h2, vec00_ne_vec10.symm, vec00_ne_vec01.symm]
        · simp only [h2, ↓reduceIte, Finset.mem_singleton] at hgj
          simp [hgj, h2]
      have hxX : mkBlocks n f g ∈ lowerPointsX n := by
        refine ⟨fun i' ↦ ?_, fun j' ↦ ?_⟩
        · simp only [block1_mkBlocks]
          have hfi := hf i'
          split_ifs at hfi <;>
            simp only [nonC2, nonC3, Finset.mem_insert, Finset.mem_singleton] at hfi <;>
            simp only [mem_squareVertsC_iff] <;> tauto
        · simp only [block2_mkBlocks]
          have hgj := hg j'
          split_ifs at hgj <;>
            simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hgj <;>
            simp only [mem_simplexVertsD_iff] <;> tauto
      refine ⟨(Set.ext_iff.mp (coe_finsetLowerPointsX n) _).mpr hxX,
        by rw [hI]; exact hK_card, by rw [hJ]; exact hL_card, by simp [hI, hi₀], ?_⟩
      have hfi₀ := hf i₀
      simp only [↓reduceIte, nonC2, Finset.mem_insert, Finset.mem_singleton, block1_mkBlocks]
        at hfi₀ ⊢
      rcases hfi₀ with h | h <;> simp [h, vec10_ne_vec11, vec01_ne_vec11]
  have hdisj : ∀ s ∈ idx, ∀ t ∈ idx, s ≠ t → Disjoint (fiber s) (fiber t) := by
    intro s _ t _ hst
    rw [Finset.disjoint_left]
    intro p hps hpt
    simp only [fiber, Finset.mem_map, Prod.exists] at hps hpt
    obtain ⟨f1, g1, hfg1, rfl⟩ := hps
    obtain ⟨f2, g2, hfg2, hpair⟩ := hpt
    obtain ⟨hf1, hg1⟩ := Finset.mem_product.mp hfg1
    obtain ⟨hf2, hg2⟩ := Finset.mem_product.mp hfg2
    rw [Fintype.mem_piFinset] at hf1 hg1 hf2 hg2
    have hi_eq : s.2.1.1 = t.2.1.1 := (Prod.mk.inj hpair).2.symm
    have hfg : (f1, g1) = (f2, g2) := by
      have h1 := congrArg (block1 n ·) (Prod.mk.inj hpair).1.symm
      have h2 := congrArg (block2 n ·) (Prod.mk.inj hpair).1.symm
      exact Prod.ext (funext fun i ↦ by simpa using congrFun h1 i)
        (funext fun j ↦ by simpa using congrFun h2 j)
    have hf_eq : f1 = f2 := (Prod.mk.inj hfg).1
    have hg_eq : g1 = g2 := (Prod.mk.inj hfg).2
    have hK_eq : s.1 = t.1 := by
      ext i'
      by_cases h1 : i' = s.2.1.1
      · subst h1
        exact ⟨fun _ ↦ hi_eq ▸ t.2.1.2, fun _ ↦ s.2.1.2⟩
      · have h1t : i' ≠ t.2.1.1 := hi_eq ▸ h1
        have hmem1 := hf1 i'
        have hmem2 := hf_eq ▸ hf2 i'
        simp only [h1, h1t, ↓reduceIte] at hmem1 hmem2
        by_cases hm1 : i' ∈ s.1 <;> by_cases hm2 : i' ∈ t.1
        · exact ⟨fun _ ↦ hm2, fun _ ↦ hm1⟩
        · simp only [hm1, ↓reduceIte] at hmem1
          simp only [hm2, ↓reduceIte, Finset.mem_singleton] at hmem2
          rw [hmem2] at hmem1
          simp [nonC3, vec00_ne_vec10, vec00_ne_vec01, vec00_ne_vec11] at hmem1
        · simp only [hm2, ↓reduceIte] at hmem2
          simp only [hm1, ↓reduceIte, Finset.mem_singleton] at hmem1
          rw [hmem1] at hmem2
          simp [nonC3, vec00_ne_vec10, vec00_ne_vec01, vec00_ne_vec11] at hmem2
        · exact ⟨fun h ↦ False.elim (hm1 h), fun h ↦ False.elim (hm2 h)⟩
    have hL_eq : s.2.2 = t.2.2 := by
      ext j'
      have hmem1 := hg1 j'
      have hmem2 := hg_eq ▸ hg2 j'
      by_cases hm1 : j' ∈ s.2.2 <;> by_cases hm2 : j' ∈ t.2.2
      · exact ⟨fun _ ↦ hm2, fun _ ↦ hm1⟩
      · simp only [hm1, ↓reduceIte] at hmem1
        simp only [hm2, ↓reduceIte, Finset.mem_singleton] at hmem2
        rw [hmem2] at hmem1
        simp [nonD2, vec00_ne_vec10, vec00_ne_vec01] at hmem1
      · simp only [hm2, ↓reduceIte] at hmem2
        simp only [hm1, ↓reduceIte, Finset.mem_singleton] at hmem1
        rw [hmem1] at hmem2
        simp [nonD2, vec00_ne_vec10, vec00_ne_vec01] at hmem2
      · exact ⟨fun h ↦ False.elim (hm1 h), fun h ↦ False.elim (hm2 h)⟩
    rcases s with ⟨K1, ⟨i1, hi1⟩, L1⟩
    rcases t with ⟨K2, ⟨i2, hi2⟩, L2⟩
    dsimp only at hK_eq hi_eq hL_eq
    subst hK_eq; subst hi_eq; subst hL_eq
    exact hst rfl
  rw [hpart, Finset.card_biUnion hdisj]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hemp : idx = ∅ := by
      ext ⟨K, ⟨i, hi⟩, L⟩
      simp only [idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro hK _
      rw [hK.2] at hi
      exact Finset.notMem_empty i hi
    simp [hemp]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hfiber_card : ∀ s ∈ idx, (fiber s).card = 2 * 3 ^ m * 2 ^ (m + 1) := by
      intro s hs
      simp only [idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_product, Finset.mem_attach] at hs
      rcases hs with ⟨hK, hL⟩
      simp only [fiber, Finset.card_map, Finset.card_product, Fintype.card_piFinset]
      have hprod1 :
          (∏ i : Fin n,
            (if i = s.2.1.1 then nonC2 else if i ∈ s.1 then nonC3 else {vec00}).card) =
              2 * 3 ^ m := by
        have herase : (s.1.erase s.2.1.1).card = m := by
          have := Finset.card_erase_add_one s.2.1.2
          omega
        calc (∏ i : Fin n,
              (if i = s.2.1.1 then nonC2 else if i ∈ s.1 then nonC3 else {vec00}).card)
            = ∏ i : Fin n,
                (if i = s.2.1.1 then 2 else if i ∈ s.1.erase s.2.1.1 then 3 else 1) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases h1 : i = s.2.1.1
              · simp [h1, hnonC2_card]
              · by_cases hm : i ∈ s.fst
                · simp [h1, hm, hnonC3_card]
                · simp [h1, hm]
          _ = 2 * (∏ i ∈ Finset.univ.erase s.2.1.1,
                if i ∈ s.1.erase s.2.1.1 then 3 else 1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s.2.1.1)]
              simp only [↓reduceIte, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false]
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hne : i ≠ s.2.1.1 := (Finset.mem_erase.mp hi).1
              simp [hne]
          _ = 2 * 3 ^ (s.1.erase s.2.1.1).card := by
              congr 1
              have hsub : s.1.erase s.2.1.1 ⊆ Finset.univ.erase s.2.1.1 :=
                Finset.erase_subset_erase _ (Finset.subset_univ _)
              rw [← Finset.prod_subset hsub (fun i _ hi ↦ by simp [hi])]
              have hprod_const :
                  (∏ i ∈ s.1.erase s.2.1.1,
                    if i ∈ s.1.erase s.2.1.1 then (3 : ℕ) else 1) =
                    ∏ _i ∈ s.1.erase s.2.1.1, (3 : ℕ) :=
                Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
              rw [hprod_const, Finset.prod_const]
          _ = 2 * 3 ^ m := by rw [herase]
      have hprod2 :
          (∏ j : Fin n, (if j ∈ s.2.2 then nonD2 else {vec00}).card) = 2 ^ (m + 1) := by
        calc (∏ j : Fin n, (if j ∈ s.2.2 then nonD2 else {vec00}).card)
            = ∏ j : Fin n, (if j ∈ s.2.2 then 2 else 1) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              split_ifs <;> simp [hnonD2_card]
          _ = 2 ^ s.2.2.card := by simp
          _ = 2 ^ (m + 1) := by rw [hL]
      rw [hprod1, hprod2]
    have hidx_card : idx.card = n.choose (m + 1) * (m + 1) * n.choose (m + 1) := by
      simp only [idx, Finset.card_sigma, Finset.card_product, Finset.card_attach,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hsum : (∑ x ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
          x.card * n.choose (m + 1)) =
          ∑ _x ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
            (m + 1) * n.choose (m + 1) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_powersetCard.mp hx).2]
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    calc 3 * ∑ s ∈ idx, (fiber s).card
        = 3 * (idx.card * (2 * 3 ^ m * 2 ^ (m + 1))) := by
          rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
      _ = 2 * (m + 1) * profileCountA n (m + 1) (m + 1) := by
          have h6 : (6 : ℕ) ^ (m + 1) = 3 ^ (m + 1) * 2 ^ (m + 1) := by
            rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.mul_pow]
          rw [hidx_card, profileCountA_diag, h6, pow_succ' 3 m]
          ring

/-- **Lemma (`lem:cut-boundary`, exact boundary formula )**: for every
`n \ge 1`, `|\delta_{G_n}(S_n)| = \sum_{r=0}^n A_{r, r} (4(n - r) + 5r / 3)`. -/
theorem lemma_cut_boundary_exact {n : ℕ} (hn : 1 ≤ n) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (polytopeGraph (polytopeP n)).Adj] :
    (((polytopeGraph (polytopeP n)).edgeBoundaryFinset (cutSetS n)).card : ℝ) =
      ∑ r ∈ Finset.range (n + 1),
        (profileCountA n r r : ℝ) * (4 * ((n - r : ℕ) : ℝ) + 5 * (r : ℝ) / 3) := by
  classical
  have _ := hn
  let G := polytopeGraph (polytopeP n)
  let nonD2 : Finset (Fin 2 → ℝ) := {vec10, vec01}
  have hnonD2_card : nonD2.card = 2 := Finset.card_pair vec10_ne_vec01
  let outArcs := (cutSetS n ×ˢ (Finset.univ \ cutSetS n)).filter fun p ↦ G.Adj p.1 p.2
  have hbdry_eq_arcs : (G.edgeBoundaryFinset (cutSetS n)).card = outArcs.card := by
    rw [card_edgeBoundaryFinset_eq_outCutArcCount G (cutSetS n),
      Digraph.outCutArcCount_eq_card_filter]
    congr 1
    ext ⟨u, v⟩
    simp [outArcs, SimpleGraph.toDigraph_adj, and_assoc]
  let A1 := ((finsetLowerPointsX n) ×ˢ Finset.univ).filter
    fun p : (Fin (4 * n) → ℝ) × Fin n ↦
      (activeFirstGroup n (Fin.snoc p.1 0)).card = (activeSecondGroup n (Fin.snoc p.1 0)).card ∧
        p.2 ∈ activeFirstGroup n (Fin.snoc p.1 0) ∧ block1 n p.1 p.2 ≠ vec11
  let A2 := ((finsetLowerPointsX n) ×ˢ (Finset.univ ×ˢ nonD2)).filter
    fun p : (Fin (4 * n) → ℝ) × Fin n × (Fin 2 → ℝ) ↦
      (activeFirstGroup n (Fin.snoc p.1 0)).card = (activeSecondGroup n (Fin.snoc p.1 0)).card ∧
        p.2.1 ∉ activeSecondGroup n (Fin.snoc p.1 0)
  let A3 := ((finsetUpperPointsY n) ×ˢ Finset.univ).filter
    fun p : (Fin (4 * n) → ℝ) × Fin n ↦
      (activeFirstGroup n (Fin.snoc p.1 1)).card = (activeSecondGroup n (Fin.snoc p.1 1)).card ∧
        p.2 ∈ activeFirstGroup n (Fin.snoc p.1 1)
  let A4 := ((finsetUpperPointsY n) ×ˢ (Finset.univ ×ˢ nonD2)).filter
    fun p : (Fin (4 * n) → ℝ) × Fin n × (Fin 2 → ℝ) ↦
      (activeFirstGroup n (Fin.snoc p.1 1)).card = (activeSecondGroup n (Fin.snoc p.1 1)).card ∧
        p.2.1 ∉ activeSecondGroup n (Fin.snoc p.1 1)
  have hA1_lower : ∀ p ∈ A1,
      mkBlocks n (Function.update (block1 n p.1) p.2 vec00) (block2 n p.1) ∈ lowerPointsX n := by
    intro ⟨x, i⟩ hp
    simp only [A1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hxX : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hp.1
    refine ⟨fun i' ↦ ?_, fun j' ↦ by simpa using hxX.2 j'⟩
    simp only [block1_mkBlocks, Function.update_apply]
    split_ifs
    · simp
    · exact hxX.1 i'
  have hA2_lower : ∀ p ∈ A2,
      mkBlocks n (block1 n p.1) (Function.update (block2 n p.1) p.2.1 p.2.2) ∈
        lowerPointsX n := by
    intro ⟨x, j, w⟩ hp
    simp only [A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hxX : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hp.1.1
    refine ⟨fun i' ↦ by simpa using hxX.1 i', fun j' ↦ ?_⟩
    simp only [block2_mkBlocks, Function.update_apply]
    split_ifs
    · have hw := hp.1.2
      simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · exact hxX.2 j'
  have hA3_upper : ∀ p ∈ A3,
      mkBlocks n (Function.update (block1 n p.1) p.2 vec00) (block2 n p.1) ∈ upperPointsY n := by
    intro ⟨y, i⟩ hp
    simp only [A3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hyY : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hp.1
    refine ⟨fun i' ↦ ?_, fun j' ↦ by simpa using hyY.2 j'⟩
    simp only [block1_mkBlocks, Function.update_apply]
    split_ifs
    · simp
    · exact hyY.1 i'
  have hA4_upper : ∀ p ∈ A4,
      mkBlocks n (block1 n p.1) (Function.update (block2 n p.1) p.2.1 p.2.2) ∈
        upperPointsY n := by
    intro ⟨y, j, w⟩ hp
    simp only [A4, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hyY : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hp.1.1
    refine ⟨fun i' ↦ by simpa using hyY.1 i', fun j' ↦ ?_⟩
    simp only [block2_mkBlocks, Function.update_apply]
    split_ifs
    · have hw := hp.1.2
      simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp
    · exact hyY.2 j'
  let f1 : A1 → vertexSet (polytopeP n) × vertexSet (polytopeP n) := fun p ↦
    (⟨Fin.snoc (mkBlocks n (Function.update (block1 n p.1.1) p.1.2 vec00) (block2 n p.1.1)) 0,
        snoc_zero_mem_vertexSet_polytopeP_iff.mpr (hA1_lower p.1 p.2)⟩,
     ⟨Fin.snoc p.1.1 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr
        ((Set.ext_iff.mp (coe_finsetLowerPointsX n) p.1.1).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1)⟩)
  let f2 : A2 → vertexSet (polytopeP n) × vertexSet (polytopeP n) := fun p ↦
    (⟨Fin.snoc (mkBlocks n (block1 n p.1.1) (Function.update (block2 n p.1.1) p.1.2.1 p.1.2.2)) 0,
        snoc_zero_mem_vertexSet_polytopeP_iff.mpr (hA2_lower p.1 p.2)⟩,
     ⟨Fin.snoc p.1.1 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr
        ((Set.ext_iff.mp (coe_finsetLowerPointsX n) p.1.1).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1)⟩)
  let f3 : A3 → vertexSet (polytopeP n) × vertexSet (polytopeP n) := fun p ↦
    (⟨Fin.snoc (mkBlocks n (Function.update (block1 n p.1.1) p.1.2 vec00) (block2 n p.1.1)) 1,
        snoc_one_mem_vertexSet_polytopeP_iff.mpr (hA3_upper p.1 p.2)⟩,
     ⟨Fin.snoc p.1.1 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr
        ((Set.ext_iff.mp (coe_finsetUpperPointsY n) p.1.1).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1)⟩)
  let f4 : A4 → vertexSet (polytopeP n) × vertexSet (polytopeP n) := fun p ↦
    (⟨Fin.snoc (mkBlocks n (block1 n p.1.1) (Function.update (block2 n p.1.1) p.1.2.1 p.1.2.2)) 1,
        snoc_one_mem_vertexSet_polytopeP_iff.mpr (hA4_upper p.1 p.2)⟩,
     ⟨Fin.snoc p.1.1 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr
        ((Set.ext_iff.mp (coe_finsetUpperPointsY n) p.1.1).mp
          (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1)⟩)
  let S1 := Finset.univ.image f1
  let S2 := Finset.univ.image f2
  let S3 := Finset.univ.image f3
  let S4 := Finset.univ.image f4
  have hf1_inj : Function.Injective f1 := by
    rintro ⟨⟨x1, i1⟩, hp1⟩ ⟨⟨x2, i2⟩, hp2⟩ h
    have hx : x1 = x2 := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj h).2)
    subst hx
    have hu := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj h).1)
    by_cases hi : i1 = i2
    · subst hi; rfl
    · exfalso
      have hblock := congrFun (congrArg (block1 n ·) hu) i1
      simp only [block1_mkBlocks, Function.update_self, Function.update_of_ne hi] at hblock
      have hi1 := (Finset.mem_filter.mp hp1).2.2.1
      simp only [mem_activeFirstGroup_iff, Fin.init_snoc] at hi1
      exact hi1 hblock.symm
  have hf2_inj : Function.Injective f2 := by
    rintro ⟨⟨x1, j1, w1⟩, hp1⟩ ⟨⟨x2, j2, w2⟩, hp2⟩ h
    have hx : x1 = x2 := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj h).2)
    subst hx
    have hu := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj h).1)
    by_cases hj : j1 = j2
    · subst hj
      have hw := congrFun (congrArg (block2 n ·) hu) j1
      simp only [block2_mkBlocks, Function.update_self] at hw
      subst hw; rfl
    · exfalso
      have hblock := congrFun (congrArg (block2 n ·) hu) j1
      simp only [block2_mkBlocks, Function.update_self, Function.update_of_ne hj] at hblock
      have hj1 := (Finset.mem_filter.mp hp1).2.2
      simp only [mem_activeSecondGroup_iff, Fin.init_snoc, not_not] at hj1
      have hp1' := (Finset.mem_filter.mp hp1).1
      simp only [Finset.mem_product] at hp1'
      have hw1 : w1 ∈ nonD2 := hp1'.2.2
      simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw1
      rw [hj1] at hblock
      rcases hw1 with rfl | rfl
      · exact vec00_ne_vec10 hblock.symm
      · exact vec00_ne_vec01 hblock.symm
  have hf3_inj : Function.Injective f3 := by
    rintro ⟨⟨y1, i1⟩, hp1⟩ ⟨⟨y2, i2⟩, hp2⟩ h
    have hy : y1 = y2 := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj h).2)
    subst hy
    have hu := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj h).1)
    by_cases hi : i1 = i2
    · subst hi; rfl
    · exfalso
      have hblock := congrFun (congrArg (block1 n ·) hu) i1
      simp only [block1_mkBlocks, Function.update_self, Function.update_of_ne hi] at hblock
      have hi1 := (Finset.mem_filter.mp hp1).2.2
      simp only [mem_activeFirstGroup_iff, Fin.init_snoc] at hi1
      exact hi1 hblock.symm
  have hf4_inj : Function.Injective f4 := by
    rintro ⟨⟨y1, j1, w1⟩, hp1⟩ ⟨⟨y2, j2, w2⟩, hp2⟩ h
    have hy : y1 = y2 := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj h).2)
    subst hy
    have hu := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj h).1)
    by_cases hj : j1 = j2
    · subst hj
      have hw := congrFun (congrArg (block2 n ·) hu) j1
      simp only [block2_mkBlocks, Function.update_self] at hw
      subst hw; rfl
    · exfalso
      have hblock := congrFun (congrArg (block2 n ·) hu) j1
      simp only [block2_mkBlocks, Function.update_self, Function.update_of_ne hj] at hblock
      have hj1 := (Finset.mem_filter.mp hp1).2.2
      simp only [mem_activeSecondGroup_iff, Fin.init_snoc, not_not] at hj1
      have hp1' := (Finset.mem_filter.mp hp1).1
      simp only [Finset.mem_product] at hp1'
      have hw1 : w1 ∈ nonD2 := hp1'.2.2
      simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw1
      rw [hj1] at hblock
      rcases hw1 with rfl | rfl
      · exact vec00_ne_vec10 hblock.symm
      · exact vec00_ne_vec01 hblock.symm
  have hout_eq : outArcs = (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    ext ⟨u, v⟩
    simp only [outArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_cutSetS_iff, Finset.mem_union, S1, S2, S3, S4, Finset.mem_image, Subtype.exists]
    constructor
    · rintro ⟨⟨hlt, hnotlt⟩, hadj⟩
      have hsame : (sameLayerGraph n).Adj u v := by
        dsimp only [G] at hadj
        rw [polytopeGraph_eq_sup_sameLayer_crossLayer] at hadj
        rcases hadj with h | h
        · exact h
        · exfalso
          obtain ⟨hI, hJ⟩ := lemma_components_invariant h
          rw [hI, hJ] at hlt
          exact hnotlt hlt
      rcases mem_vertexSet_polytopeP_cases v.2 with ⟨x, hx, hv_eq⟩ | ⟨y, hy, hv_eq⟩
      · left
        have hv : v = ⟨Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx⟩ :=
          Subtype.ext hv_eq
        rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x', hx', hu_eq⟩ | ⟨y', _, hu_eq⟩
        · have hu : u = ⟨Fin.snoc x' 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hx'⟩ :=
            Subtype.ext hu_eq
          rw [hu, hv] at hsame
          obtain ⟨k, hdiff, hk⟩ := (sameLayerGraph_adj_snoc_zero_iff hx' hx).mp hsame
          rcases k with i | j
          · dsimp only at hk
            left
            have hJ_eq :
                activeSecondGroup n (Fin.snoc x' 0) = activeSecondGroup n (Fin.snoc x 0) := by
              ext j'
              simp only [mem_activeSecondGroup_iff, Fin.init_snoc]
              have := hdiff (Sum.inr j') (by simp)
              simp only [block_inr] at this
              rw [this]
            have hne_i : block1 n x' i ≠ block1 n x i := by
              intro heq
              have hx_eq : x' = x := ext_block
                (fun i' ↦ if h : i' = i then h ▸ heq else by
                  have := hdiff (Sum.inl i') (by simp [h]); simpa using this)
                (fun j' ↦ by have := hdiff (Sum.inr j') (by simp); simpa using this)
              subst hx_eq
              exact (sameLayerGraph n).loopless.irrefl _ hsame
            have h00_cases : block1 n x' i = vec00 ∨ block1 n x i = vec00 := by
              by_contra hneither
              push Not at hneither
              have hI_eq :
                  activeFirstGroup n (Fin.snoc x' 0) = activeFirstGroup n (Fin.snoc x 0) := by
                ext i'
                simp only [mem_activeFirstGroup_iff, Fin.init_snoc, ne_eq]
                by_cases hi' : i' = i
                · subst hi'; exact iff_of_true hneither.1 hneither.2
                · have := hdiff (Sum.inl i') (by simp [hi'])
                  simp only [block_inl] at this
                  rw [this]
              have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                rw [hu_eq, hv_eq, hI_eq]
              have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                rw [hu_eq, hv_eq, hJ_eq]
              omega
            have hI_rel :
                (activeFirstGroup n (Fin.snoc x' 0)).card + 1 =
                  (activeFirstGroup n (Fin.snoc x 0)).card ∧
                block1 n x' i = vec00 ∧ block1 n x i ≠ vec00 := by
              rcases h00_cases with h1 | h2
              · have h2 : block1 n x i ≠ vec00 := fun h ↦ hne_i (h1.trans h.symm)
                have hupd : block1 n x' = Function.update (block1 n x) i vec00 := by
                  funext i'
                  by_cases hi' : i' = i
                  · subst hi'; simp [h1]
                  · have := hdiff (Sum.inl i') (by simp [hi'])
                    simpa [hi'] using this
                have hcard := card_filter_update_eq_vec00 (block1 n x) i h2
                refine ⟨?_, h1, h2⟩
                rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc, hupd]
                exact hcard
              · exfalso
                have h1 : block1 n x' i ≠ vec00 := fun h ↦ hne_i (h.trans h2.symm)
                have hupd : block1 n x = Function.update (block1 n x') i vec00 := by
                  funext i'
                  by_cases hi' : i' = i
                  · subst hi'; simp [h2]
                  · have := (hdiff (Sum.inl i') (by simp [hi'])).symm
                    simpa [hi'] using this
                have hcard := card_filter_update_eq_vec00 (block1 n x') i h1
                have huI : (activeFirstGroup n u.1).card =
                    (Finset.univ.filter fun i' ↦ block1 n x' i' ≠ vec00).card := by
                  rw [hu_eq, card_activeFirstGroup_snoc]
                have hvI : (activeFirstGroup n v.1).card =
                    (Finset.univ.filter fun i' ↦
                      Function.update (block1 n x') i vec00 i' ≠ vec00).card := by
                  rw [hv_eq, card_activeFirstGroup_snoc, hupd]
                have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                  rw [hu_eq, hv_eq, hJ_eq]
                omega
            have hdiag : (activeFirstGroup n (Fin.snoc x 0)).card =
                (activeSecondGroup n (Fin.snoc x 0)).card := by
              have huI : (activeFirstGroup n u.1).card =
                  (activeFirstGroup n (Fin.snoc x' 0)).card := by rw [hu_eq]
              have hvI : (activeFirstGroup n v.1).card =
                  (activeFirstGroup n (Fin.snoc x 0)).card := by rw [hv_eq]
              have huJ : (activeSecondGroup n u.1).card =
                  (activeSecondGroup n (Fin.snoc x 0)).card := by rw [hu_eq, hJ_eq]
              have hvJ : (activeSecondGroup n v.1).card =
                  (activeSecondGroup n (Fin.snoc x 0)).card := by rw [hv_eq]
              omega
            have hne11 : block1 n x i ≠ vec11 := by
              intro h11
              rw [hI_rel.2.1, h11, squareAdj_def] at hk
              simp at hk
            refine ⟨(x, i), ?_, Prod.ext ?_ hv.symm⟩
            · simp only [A1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
                mem_activeFirstGroup_iff, Fin.init_snoc]
              exact ⟨(Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mpr hx, hdiag,
                hI_rel.2.2, hne11⟩
            · refine Subtype.ext ?_
              rw [hu]
              dsimp only
              refine congrArg (fun z : Fin (4 * n) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z (0 : ℝ))
                (ext_block (fun i' ↦ ?_) (fun j' ↦ ?_))
              · simp only [block1_mkBlocks, Function.update_apply]
                by_cases hi' : i' = i
                · subst hi'; simp [hI_rel.2.1]
                · have := hdiff (Sum.inl i') (by simp [hi'])
                  simpa [hi'] using this.symm
              · have := hdiff (Sum.inr j') (by simp)
                simpa using this.symm
          · dsimp only at hk
            right
            have hI_eq :
                activeFirstGroup n (Fin.snoc x' 0) = activeFirstGroup n (Fin.snoc x 0) := by
              ext i'
              simp only [mem_activeFirstGroup_iff, Fin.init_snoc]
              have := hdiff (Sum.inl i') (by simp)
              simp only [block_inl] at this
              rw [this]
            have hne_j : block2 n x' j ≠ block2 n x j := by
              intro heq
              have hx_eq : x' = x := ext_block
                (fun i' ↦ by have := hdiff (Sum.inl i') (by simp); simpa using this)
                (fun j' ↦ if h : j' = j then h ▸ heq else by
                  have := hdiff (Sum.inr j') (by simp [h]); simpa using this)
              subst hx_eq
              exact (sameLayerGraph n).loopless.irrefl _ hsame
            have h00_cases : block2 n x' j = vec00 ∨ block2 n x j = vec00 := by
              by_contra hneither
              push Not at hneither
              have hJ_eq :
                  activeSecondGroup n (Fin.snoc x' 0) = activeSecondGroup n (Fin.snoc x 0) := by
                ext j'
                simp only [mem_activeSecondGroup_iff, Fin.init_snoc, ne_eq]
                by_cases hj' : j' = j
                · subst hj'; exact iff_of_true hneither.1 hneither.2
                · have := hdiff (Sum.inr j') (by simp [hj'])
                  simp only [block_inr] at this
                  rw [this]
              have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                rw [hu_eq, hv_eq, hI_eq]
              have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                rw [hu_eq, hv_eq, hJ_eq]
              omega
            have hJ_rel :
                (activeSecondGroup n (Fin.snoc x' 0)).card =
                  (activeSecondGroup n (Fin.snoc x 0)).card + 1 ∧
                block2 n x j = vec00 ∧ block2 n x' j ≠ vec00 := by
              rcases h00_cases with h1 | h2
              · exfalso
                have h2 : block2 n x j ≠ vec00 := fun h ↦ hne_j (h1.trans h.symm)
                have hupd : block2 n x' = Function.update (block2 n x) j vec00 := by
                  funext j'
                  by_cases hj' : j' = j
                  · subst hj'; simp [h1]
                  · have := hdiff (Sum.inr j') (by simp [hj'])
                    simpa [hj'] using this
                have hcard := card_filter_update_eq_vec00 (block2 n x) j h2
                have huJ : (activeSecondGroup n u.1).card =
                    (Finset.univ.filter fun j' ↦
                      Function.update (block2 n x) j vec00 j' ≠ vec00).card := by
                  rw [hu_eq, card_activeSecondGroup_snoc, hupd]
                have hvJ : (activeSecondGroup n v.1).card =
                    (Finset.univ.filter fun j' ↦ block2 n x j' ≠ vec00).card := by
                  rw [hv_eq, card_activeSecondGroup_snoc]
                have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                  rw [hu_eq, hv_eq, hI_eq]
                omega
              · have h1 : block2 n x' j ≠ vec00 := fun h ↦ hne_j (h.trans h2.symm)
                have hupd : block2 n x' = Function.update (block2 n x) j (block2 n x' j) := by
                  funext j'
                  by_cases hj' : j' = j
                  · subst hj'; simp
                  · have := hdiff (Sum.inr j') (by simp [hj'])
                    simpa [hj'] using this
                have hcard := card_filter_update_ne_vec00 (block2 n x) j h2 h1
                refine ⟨?_, h2, h1⟩
                rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc, hupd]
                exact hcard
            have hdiag : (activeFirstGroup n (Fin.snoc x 0)).card =
                (activeSecondGroup n (Fin.snoc x 0)).card := by
              have huI : (activeFirstGroup n u.1).card =
                  (activeFirstGroup n (Fin.snoc x 0)).card := by rw [hu_eq, hI_eq]
              have hvI : (activeFirstGroup n v.1).card =
                  (activeFirstGroup n (Fin.snoc x 0)).card := by rw [hv_eq]
              have huJ : (activeSecondGroup n u.1).card =
                  (activeSecondGroup n (Fin.snoc x' 0)).card := by rw [hu_eq]
              have hvJ : (activeSecondGroup n v.1).card =
                  (activeSecondGroup n (Fin.snoc x 0)).card := by rw [hv_eq]
              omega
            have hw_mem : block2 n x' j ∈ nonD2 := by
              rcases mem_simplexVertsD_iff.mp (hx'.2 j) with h | h | h
              · exact False.elim (hJ_rel.2.2 h)
              · simp [nonD2, h]
              · simp [nonD2, h]
            refine ⟨(x, j, block2 n x' j), ?_, Prod.ext ?_ hv.symm⟩
            · simp only [A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                mem_activeSecondGroup_iff, Fin.init_snoc, not_not]
              exact ⟨⟨(Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mpr hx, hw_mem⟩, hdiag,
                hJ_rel.2.1⟩
            · refine Subtype.ext ?_
              rw [hu]
              dsimp only
              refine congrArg (fun z : Fin (4 * n) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z (0 : ℝ))
                (ext_block (fun i' ↦ ?_) (fun j' ↦ ?_))
              · have := hdiff (Sum.inl i') (by simp)
                simpa using this.symm
              · simp only [block2_mkBlocks, Function.update_apply]
                by_cases hj' : j' = j
                · subst hj'; simp
                · have := hdiff (Sum.inr j') (by simp [hj'])
                  simpa [hj'] using this.symm
        · exfalso; have := hsame.2; rw [hu_eq, hv_eq] at this; simp at this
      · right
        have hv : v = ⟨Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy⟩ :=
          Subtype.ext hv_eq
        rcases mem_vertexSet_polytopeP_cases u.2 with ⟨x', _, hu_eq⟩ | ⟨y', hy', hu_eq⟩
        · exfalso; have := hsame.2; rw [hu_eq, hv_eq] at this; simp at this
        · have hu : u = ⟨Fin.snoc y' 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hy'⟩ :=
            Subtype.ext hu_eq
          rw [hu, hv] at hsame
          obtain ⟨k, hdiff, hk⟩ := (sameLayerGraph_adj_snoc_one_iff hy' hy).mp hsame
          rcases k with i | j
          · dsimp only at hk
            left
            have hJ_eq :
                activeSecondGroup n (Fin.snoc y' 1) = activeSecondGroup n (Fin.snoc y 1) := by
              ext j'
              simp only [mem_activeSecondGroup_iff, Fin.init_snoc]
              have := hdiff (Sum.inr j') (by simp)
              simp only [block_inr] at this
              rw [this]
            have hne_i : block1 n y' i ≠ block1 n y i := by
              intro heq
              have hy_eq : y' = y := ext_block
                (fun i' ↦ if h : i' = i then h ▸ heq else by
                  have := hdiff (Sum.inl i') (by simp [h]); simpa using this)
                (fun j' ↦ by have := hdiff (Sum.inr j') (by simp); simpa using this)
              subst hy_eq
              exact (sameLayerGraph n).loopless.irrefl _ hsame
            have h00_cases : block1 n y' i = vec00 ∨ block1 n y i = vec00 := by
              by_contra hneither
              push Not at hneither
              have hI_eq :
                  activeFirstGroup n (Fin.snoc y' 1) = activeFirstGroup n (Fin.snoc y 1) := by
                ext i'
                simp only [mem_activeFirstGroup_iff, Fin.init_snoc, ne_eq]
                by_cases hi' : i' = i
                · subst hi'; exact iff_of_true hneither.1 hneither.2
                · have := hdiff (Sum.inl i') (by simp [hi'])
                  simp only [block_inl] at this
                  rw [this]
              have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                rw [hu_eq, hv_eq, hI_eq]
              have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                rw [hu_eq, hv_eq, hJ_eq]
              omega
            have hI_rel :
                (activeFirstGroup n (Fin.snoc y' 1)).card + 1 =
                  (activeFirstGroup n (Fin.snoc y 1)).card ∧
                block1 n y' i = vec00 ∧ block1 n y i ≠ vec00 := by
              rcases h00_cases with h1 | h2
              · have h2 : block1 n y i ≠ vec00 := fun h ↦ hne_i (h1.trans h.symm)
                have hupd : block1 n y' = Function.update (block1 n y) i vec00 := by
                  funext i'
                  by_cases hi' : i' = i
                  · subst hi'; simp [h1]
                  · have := hdiff (Sum.inl i') (by simp [hi'])
                    simpa [hi'] using this
                have hcard := card_filter_update_eq_vec00 (block1 n y) i h2
                refine ⟨?_, h1, h2⟩
                rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc, hupd]
                exact hcard
              · exfalso
                have h1 : block1 n y' i ≠ vec00 := fun h ↦ hne_i (h.trans h2.symm)
                have hupd : block1 n y = Function.update (block1 n y') i vec00 := by
                  funext i'
                  by_cases hi' : i' = i
                  · subst hi'; simp [h2]
                  · have := (hdiff (Sum.inl i') (by simp [hi'])).symm
                    simpa [hi'] using this
                have hcard := card_filter_update_eq_vec00 (block1 n y') i h1
                have huI : (activeFirstGroup n u.1).card =
                    (Finset.univ.filter fun i' ↦ block1 n y' i' ≠ vec00).card := by
                  rw [hu_eq, card_activeFirstGroup_snoc]
                have hvI : (activeFirstGroup n v.1).card =
                    (Finset.univ.filter fun i' ↦
                      Function.update (block1 n y') i vec00 i' ≠ vec00).card := by
                  rw [hv_eq, card_activeFirstGroup_snoc, hupd]
                have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                  rw [hu_eq, hv_eq, hJ_eq]
                omega
            have hdiag : (activeFirstGroup n (Fin.snoc y 1)).card =
                (activeSecondGroup n (Fin.snoc y 1)).card := by
              have huI : (activeFirstGroup n u.1).card =
                  (activeFirstGroup n (Fin.snoc y' 1)).card := by rw [hu_eq]
              have hvI : (activeFirstGroup n v.1).card =
                  (activeFirstGroup n (Fin.snoc y 1)).card := by rw [hv_eq]
              have huJ : (activeSecondGroup n u.1).card =
                  (activeSecondGroup n (Fin.snoc y 1)).card := by rw [hu_eq, hJ_eq]
              have hvJ : (activeSecondGroup n v.1).card =
                  (activeSecondGroup n (Fin.snoc y 1)).card := by rw [hv_eq]
              omega
            refine ⟨(y, i), ?_, Prod.ext ?_ hv.symm⟩
            · simp only [A3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
                mem_activeFirstGroup_iff, Fin.init_snoc]
              exact ⟨(Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mpr hy, hdiag, hI_rel.2.2⟩
            · refine Subtype.ext ?_
              rw [hu]
              dsimp only
              refine congrArg (fun z : Fin (4 * n) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z (1 : ℝ))
                (ext_block (fun i' ↦ ?_) (fun j' ↦ ?_))
              · simp only [block1_mkBlocks, Function.update_apply]
                by_cases hi' : i' = i
                · subst hi'; simp [hI_rel.2.1]
                · have := hdiff (Sum.inl i') (by simp [hi'])
                  simpa [hi'] using this.symm
              · have := hdiff (Sum.inr j') (by simp)
                simpa using this.symm
          · dsimp only at hk
            right
            have hI_eq :
                activeFirstGroup n (Fin.snoc y' 1) = activeFirstGroup n (Fin.snoc y 1) := by
              ext i'
              simp only [mem_activeFirstGroup_iff, Fin.init_snoc]
              have := hdiff (Sum.inl i') (by simp)
              simp only [block_inl] at this
              rw [this]
            have hne_j : block2 n y' j ≠ block2 n y j := by
              intro heq
              have hy_eq : y' = y := ext_block
                (fun i' ↦ by have := hdiff (Sum.inl i') (by simp); simpa using this)
                (fun j' ↦ if h : j' = j then h ▸ heq else by
                  have := hdiff (Sum.inr j') (by simp [h]); simpa using this)
              subst hy_eq
              exact (sameLayerGraph n).loopless.irrefl _ hsame
            have h00_cases : block2 n y' j = vec00 ∨ block2 n y j = vec00 := by
              by_contra hneither
              push Not at hneither
              have hJ_eq :
                  activeSecondGroup n (Fin.snoc y' 1) = activeSecondGroup n (Fin.snoc y 1) := by
                ext j'
                simp only [mem_activeSecondGroup_iff, Fin.init_snoc, ne_eq]
                by_cases hj' : j' = j
                · subst hj'; exact iff_of_true hneither.1 hneither.2
                · have := hdiff (Sum.inr j') (by simp [hj'])
                  simp only [block_inr] at this
                  rw [this]
              have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                rw [hu_eq, hv_eq, hI_eq]
              have huJ : (activeSecondGroup n u.1).card = (activeSecondGroup n v.1).card := by
                rw [hu_eq, hv_eq, hJ_eq]
              omega
            have hJ_rel :
                (activeSecondGroup n (Fin.snoc y' 1)).card =
                  (activeSecondGroup n (Fin.snoc y 1)).card + 1 ∧
                block2 n y j = vec00 ∧ block2 n y' j ≠ vec00 := by
              rcases h00_cases with h1 | h2
              · exfalso
                have h2 : block2 n y j ≠ vec00 := fun h ↦ hne_j (h1.trans h.symm)
                have hupd : block2 n y' = Function.update (block2 n y) j vec00 := by
                  funext j'
                  by_cases hj' : j' = j
                  · subst hj'; simp [h1]
                  · have := hdiff (Sum.inr j') (by simp [hj'])
                    simpa [hj'] using this
                have hcard := card_filter_update_eq_vec00 (block2 n y) j h2
                have huJ : (activeSecondGroup n u.1).card =
                    (Finset.univ.filter fun j' ↦
                      Function.update (block2 n y) j vec00 j' ≠ vec00).card := by
                  rw [hu_eq, card_activeSecondGroup_snoc, hupd]
                have hvJ : (activeSecondGroup n v.1).card =
                    (Finset.univ.filter fun j' ↦ block2 n y j' ≠ vec00).card := by
                  rw [hv_eq, card_activeSecondGroup_snoc]
                have huI : (activeFirstGroup n u.1).card = (activeFirstGroup n v.1).card := by
                  rw [hu_eq, hv_eq, hI_eq]
                omega
              · have h1 : block2 n y' j ≠ vec00 := fun h ↦ hne_j (h.trans h2.symm)
                have hupd : block2 n y' = Function.update (block2 n y) j (block2 n y' j) := by
                  funext j'
                  by_cases hj' : j' = j
                  · subst hj'; simp
                  · have := hdiff (Sum.inr j') (by simp [hj'])
                    simpa [hj'] using this
                have hcard := card_filter_update_ne_vec00 (block2 n y) j h2 h1
                refine ⟨?_, h2, h1⟩
                rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc, hupd]
                exact hcard
            have hdiag : (activeFirstGroup n (Fin.snoc y 1)).card =
                (activeSecondGroup n (Fin.snoc y 1)).card := by
              have huI : (activeFirstGroup n u.1).card =
                  (activeFirstGroup n (Fin.snoc y 1)).card := by rw [hu_eq, hI_eq]
              have hvI : (activeFirstGroup n v.1).card =
                  (activeFirstGroup n (Fin.snoc y 1)).card := by rw [hv_eq]
              have huJ : (activeSecondGroup n u.1).card =
                  (activeSecondGroup n (Fin.snoc y' 1)).card := by rw [hu_eq]
              have hvJ : (activeSecondGroup n v.1).card =
                  (activeSecondGroup n (Fin.snoc y 1)).card := by rw [hv_eq]
              omega
            have hw_mem : block2 n y' j ∈ nonD2 := by
              rcases mem_squareVertsC_iff.mp (hy'.2 j) with h | h | h | h
              · exact False.elim (hJ_rel.2.2 h)
              · simp [nonD2, h]
              · simp [nonD2, h]
              · rw [hJ_rel.2.1, h, squareAdj_def] at hk
                simp at hk
            refine ⟨(y, j, block2 n y' j), ?_, Prod.ext ?_ hv.symm⟩
            · simp only [A4, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                mem_activeSecondGroup_iff, Fin.init_snoc, not_not]
              exact ⟨⟨(Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mpr hy, hw_mem⟩, hdiag,
                hJ_rel.2.1⟩
            · refine Subtype.ext ?_
              rw [hu]
              dsimp only
              refine congrArg (fun z : Fin (4 * n) → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z (1 : ℝ))
                (ext_block (fun i' ↦ ?_) (fun j' ↦ ?_))
              · have := hdiff (Sum.inl i') (by simp)
                simpa using this.symm
              · simp only [block2_mkBlocks, Function.update_apply]
                by_cases hj' : j' = j
                · subst hj'; simp
                · have := hdiff (Sum.inr j') (by simp [hj'])
                  simpa [hj'] using this.symm
    · rintro ((⟨p, hp, hpair⟩ | ⟨p, hp, hpair⟩) | (⟨p, hp, hpair⟩ | ⟨p, hp, hpair⟩))
      · have hu := (Prod.mk.inj hpair).1; have hv := (Prod.mk.inj hpair).2; subst hu; subst hv
        rcases p with ⟨x, i⟩
        simp only [A1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          mem_activeFirstGroup_iff, Fin.init_snoc] at hp
        have hx : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hp.1
        have hx' := hA1_lower (x, i) (by
          simp only [A1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            mem_activeFirstGroup_iff, Fin.init_snoc]; exact hp)
        have hI_card := card_filter_update_eq_vec00 (block1 n x) i hp.2.2.1
        have hI' : (activeFirstGroup n (Fin.snoc (mkBlocks n
            (Function.update (block1 n x) i vec00) (block2 n x)) 0)).card + 1 =
            (activeFirstGroup n (Fin.snoc x 0)).card := by
          rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc]; simpa using hI_card
        have hJ' : (activeSecondGroup n (Fin.snoc (mkBlocks n
            (Function.update (block1 n x) i vec00) (block2 n x)) 0)).card =
            (activeSecondGroup n (Fin.snoc x 0)).card := by
          rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc]; simp
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [G]
        rw [polytopeGraph_eq_sup_sameLayer_crossLayer]
        left
        refine (sameLayerGraph_adj_snoc_zero_iff hx' hx).mpr ⟨Sum.inl i, fun k' hk' ↦ ?_, ?_⟩
        · rcases k' with i' | j'
          · have hne : i' ≠ i := fun h ↦ hk' (congrArg Sum.inl h)
            simp [hne]
          · simp
        · simp only [block1_mkBlocks, Function.update_self]
          rcases mem_squareVertsC_iff.mp (hx.1 i) with h | h | h | h
          · exact False.elim (hp.2.2.1 h)
          · rw [squareAdj_def]; simp [h, vec00_ne_vec10]
          · rw [squareAdj_def]; simp [h, vec00_ne_vec01]
          · exact False.elim (hp.2.2.2 h)
      · have hu := (Prod.mk.inj hpair).1; have hv := (Prod.mk.inj hpair).2; subst hu; subst hv
        rcases p with ⟨x, j, w⟩
        simp only [A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          mem_activeSecondGroup_iff, Fin.init_snoc, not_not] at hp
        have hx : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hp.1.1
        have hx' := hA2_lower (x, j, w) (by
          simp only [A2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_activeSecondGroup_iff, Fin.init_snoc, not_not]; exact hp)
        have hw_ne00 : w ≠ vec00 := by
          have hw := hp.1.2
          simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact vec00_ne_vec10.symm
          · exact vec00_ne_vec01.symm
        have hJ_card := card_filter_update_ne_vec00 (block2 n x) j hp.2.2 hw_ne00
        have hI' : (activeFirstGroup n (Fin.snoc (mkBlocks n
            (block1 n x) (Function.update (block2 n x) j w)) 0)).card =
            (activeFirstGroup n (Fin.snoc x 0)).card := by
          rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc]; simp
        have hJ' : (activeSecondGroup n (Fin.snoc (mkBlocks n
            (block1 n x) (Function.update (block2 n x) j w)) 0)).card =
            (activeSecondGroup n (Fin.snoc x 0)).card + 1 := by
          rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc]; simpa using hJ_card
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [G]
        rw [polytopeGraph_eq_sup_sameLayer_crossLayer]
        left
        refine (sameLayerGraph_adj_snoc_zero_iff hx' hx).mpr ⟨Sum.inr j, fun k' hk' ↦ ?_, ?_⟩
        · rcases k' with i' | j'
          · simp
          · have hne : j' ≠ j := fun h ↦ hk' (congrArg Sum.inr h)
            simp [hne]
        · simp only [block2_mkBlocks, Function.update_self, hp.2.2]
          have hw := hp.1.2
          simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rw [simplexAdj_def]; exact vec00_ne_vec10.symm
          · rw [simplexAdj_def]; exact vec00_ne_vec01.symm
      · have hu := (Prod.mk.inj hpair).1; have hv := (Prod.mk.inj hpair).2; subst hu; subst hv
        rcases p with ⟨y, i⟩
        simp only [A3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          mem_activeFirstGroup_iff, Fin.init_snoc] at hp
        have hy : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hp.1
        have hy' := hA3_upper (y, i) (by
          simp only [A3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            mem_activeFirstGroup_iff, Fin.init_snoc]; exact hp)
        have hI_card := card_filter_update_eq_vec00 (block1 n y) i hp.2.2
        have hI' : (activeFirstGroup n (Fin.snoc (mkBlocks n
            (Function.update (block1 n y) i vec00) (block2 n y)) 1)).card + 1 =
            (activeFirstGroup n (Fin.snoc y 1)).card := by
          rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc]; simpa using hI_card
        have hJ' : (activeSecondGroup n (Fin.snoc (mkBlocks n
            (Function.update (block1 n y) i vec00) (block2 n y)) 1)).card =
            (activeSecondGroup n (Fin.snoc y 1)).card := by
          rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc]; simp
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [G]
        rw [polytopeGraph_eq_sup_sameLayer_crossLayer]
        left
        refine (sameLayerGraph_adj_snoc_one_iff hy' hy).mpr ⟨Sum.inl i, fun k' hk' ↦ ?_, ?_⟩
        · rcases k' with i' | j'
          · have hne : i' ≠ i := fun h ↦ hk' (congrArg Sum.inl h)
            simp [hne]
          · simp
        · simp only [block1_mkBlocks, Function.update_self]
          rcases mem_simplexVertsD_iff.mp (hy.1 i) with h | h | h
          · exact False.elim (hp.2.2 h)
          · rw [simplexAdj_def]; simp [h, vec00_ne_vec10]
          · rw [simplexAdj_def]; simp [h, vec00_ne_vec01]
      · have hu := (Prod.mk.inj hpair).1; have hv := (Prod.mk.inj hpair).2; subst hu; subst hv
        rcases p with ⟨y, j, w⟩
        simp only [A4, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          mem_activeSecondGroup_iff, Fin.init_snoc, not_not] at hp
        have hy : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hp.1.1
        have hy' := hA4_upper (y, j, w) (by
          simp only [A4, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            mem_activeSecondGroup_iff, Fin.init_snoc, not_not]; exact hp)
        have hw_ne00 : w ≠ vec00 := by
          have hw := hp.1.2
          simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact vec00_ne_vec10.symm
          · exact vec00_ne_vec01.symm
        have hJ_card := card_filter_update_ne_vec00 (block2 n y) j hp.2.2 hw_ne00
        have hI' : (activeFirstGroup n (Fin.snoc (mkBlocks n
            (block1 n y) (Function.update (block2 n y) j w)) 1)).card =
            (activeFirstGroup n (Fin.snoc y 1)).card := by
          rw [card_activeFirstGroup_snoc, card_activeFirstGroup_snoc]; simp
        have hJ' : (activeSecondGroup n (Fin.snoc (mkBlocks n
            (block1 n y) (Function.update (block2 n y) j w)) 1)).card =
            (activeSecondGroup n (Fin.snoc y 1)).card + 1 := by
          rw [card_activeSecondGroup_snoc, card_activeSecondGroup_snoc]; simpa using hJ_card
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [G]
        rw [polytopeGraph_eq_sup_sameLayer_crossLayer]
        left
        refine (sameLayerGraph_adj_snoc_one_iff hy' hy).mpr ⟨Sum.inr j, fun k' hk' ↦ ?_, ?_⟩
        · rcases k' with i' | j'
          · simp
          · have hne : j' ≠ j := fun h ↦ hk' (congrArg Sum.inr h)
            simp [hne]
        · simp only [block2_mkBlocks, Function.update_self, hp.2.2]
          have hw := hp.1.2
          simp only [nonD2, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · rw [squareAdj_def]; simp [vec00_ne_vec10.symm]
          · rw [squareAdj_def]; simp [vec00_ne_vec01.symm]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at h1 h2
    obtain ⟨⟨x1, i1⟩, hp1, rfl⟩ := h1
    obtain ⟨⟨x2, j2, w2⟩, hp2, hpair⟩ := h2
    have hx : x2 = x1 := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj hpair).2)
    subst hx
    have hu := snoc_zero_inj (congrArg Subtype.val (Prod.mk.inj hpair).1)
    have hi1_mem : i1 ∈ activeFirstGroup n (Fin.snoc x2 0) := (Finset.mem_filter.mp hp1).2.2.1
    simp only [mem_activeFirstGroup_iff, Fin.init_snoc] at hi1_mem
    have hI1 := card_filter_update_eq_vec00 (block1 n x2) i1 hi1_mem
    have hblock1 : Function.update (block1 n x2) i1 vec00 = block1 n x2 := by
      funext i'
      have := congrFun (congrArg (block1 n ·) hu) i'
      simp only [block1_mkBlocks] at this
      exact this.symm
    rw [hblock1] at hI1
    omega
  have hdisj34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    rintro _ h3 h4
    simp only [S3, S4, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at h3 h4
    obtain ⟨⟨y1, i1⟩, hp3, rfl⟩ := h3
    obtain ⟨⟨y2, j2, w2⟩, hp4, hpair⟩ := h4
    have hy : y2 = y1 := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj hpair).2)
    subst hy
    have hu := snoc_one_inj (congrArg Subtype.val (Prod.mk.inj hpair).1)
    have hi1_mem : i1 ∈ activeFirstGroup n (Fin.snoc y2 1) := (Finset.mem_filter.mp hp3).2.2
    simp only [mem_activeFirstGroup_iff, Fin.init_snoc] at hi1_mem
    have hI3 := card_filter_update_eq_vec00 (block1 n y2) i1 hi1_mem
    have hblock1 : Function.update (block1 n y2) i1 vec00 = block1 n y2 := by
      funext i'
      have := congrFun (congrArg (block1 n ·) hu) i'
      simp only [block1_mkBlocks] at this
      exact this.symm
    rw [hblock1] at hI3
    omega
  have hdisj12_34 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h12 h34
    have hv0 : v.1 (Fin.last (4 * n)) = 0 := by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h1
        have hv : v = (f1 p).2 := (Prod.mk.inj hp).2.symm
        simp [hv, f1]
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h2
        have hv : v = (f2 p).2 := (Prod.mk.inj hp).2.symm
        simp [hv, f2]
    have hv1 : v.1 (Fin.last (4 * n)) = 1 := by
      rcases Finset.mem_union.mp h34 with h3 | h4
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h3
        have hv : v = (f3 p).2 := (Prod.mk.inj hp).2.symm
        simp [hv, f3]
      · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h4
        have hv : v = (f4 p).2 := (Prod.mk.inj hp).2.symm
        simp [hv, f4]
    linarith
  have hout_card : outArcs.card = A1.card + A2.card + A3.card + A4.card := by
    rw [hout_eq, Finset.card_union_of_disjoint hdisj12_34,
      Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj34,
      Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj,
      Finset.card_image_of_injective _ hf3_inj, Finset.card_image_of_injective _ hf4_inj]
    simp only [Finset.card_univ, Fintype.card_coe]
    ring
  let R := Finset.range (n + 1)
  have hA1_sum : 3 * A1.card = ∑ r ∈ R, 2 * r * profileCountA n r r := by
    have hpart : A1 = R.biUnion fun r ↦
        ((finsetLowerPointsX n) ×ˢ Finset.univ).filter fun p : (Fin (4 * n) → ℝ) × Fin n ↦
          (activeFirstGroup n (Fin.snoc p.1 0)).card = r ∧
            (activeSecondGroup n (Fin.snoc p.1 0)).card = r ∧
            p.2 ∈ activeFirstGroup n (Fin.snoc p.1 0) ∧ block1 n p.1 p.2 ≠ vec11 := by
      ext p
      simp only [A1, R, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hdiag, hi, hne⟩
        exact ⟨(activeFirstGroup n (Fin.snoc p.1 0)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
          hp, rfl, hdiag.symm, hi, hne⟩
      · rintro ⟨r, _, hp, rfl, hdiag, hi, hne⟩
        exact ⟨hp, hdiag.symm, hi, hne⟩
    rw [hpart, Finset.card_biUnion, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun r _ ↦ card_diag_lower_Q_deact n r
    · intro r1 _ r2 _ hr
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hr (hp1.2.1.symm.trans hp2.2.1)
  have hA2_sum : A2.card = ∑ r ∈ R, 2 * (n - r) * profileCountA n r r := by
    let diagLow (r : ℕ) := (lowerLayerFinset n).filter fun u ↦
      (activeFirstGroup n u.1).card = r ∧ (activeSecondGroup n u.1).card = r
    have hpart : A2 = R.biUnion fun r ↦
        (diagLow r).biUnion fun u ↦
          ((Finset.univ \ activeSecondGroup n u.1) ×ˢ nonD2).map
            (attachSecondEmb (Fin.init u.1)) := by
      ext ⟨x, j, w⟩
      simp only [A2, R, diagLow, attachSecondEmb, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, mem_lowerLayerFinset_iff, Finset.mem_map,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨hx, hw⟩, hdiag, hj⟩
        have hxX : x ∈ lowerPointsX n := (Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mp hx
        refine ⟨(activeFirstGroup n (Fin.snoc x 0)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
          Fin.snoc x 0, snoc_zero_mem_vertexSet_polytopeP_iff.mpr hxX,
          ⟨⟨x, hxX, rfl⟩, rfl, hdiag.symm⟩, (j, w), ⟨hj, hw⟩, ?_⟩
        simp
      · rintro ⟨r, _, u, hu, ⟨⟨x', hx', hu_eq⟩, hr1, hr2⟩, ⟨j', w'⟩, ⟨hj', hw'⟩, hpair⟩
        have hx_init : Fin.init u = x := (Prod.mk.inj hpair).1
        have hj_eq : j' = j := (Prod.mk.inj (Prod.mk.inj hpair).2).1
        have hw_eq : w' = w := (Prod.mk.inj (Prod.mk.inj hpair).2).2
        subst hj_eq; subst hw_eq
        have hx_eq : x = x' := by rw [← hx_init, hu_eq, Fin.init_snoc]
        subst hx_eq
        rw [hu_eq] at hr1 hr2 hj'
        exact ⟨⟨(Set.ext_iff.mp (coe_finsetLowerPointsX n) x).mpr hx', hw'⟩,
          hr1.trans hr2.symm, hj'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_biUnion]
      · calc ∑ u ∈ diagLow r,
              (((Finset.univ \ activeSecondGroup n u.1) ×ˢ nonD2).map _).card
            = ∑ u ∈ diagLow r, 2 * (n - r) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [diagLow, Finset.mem_filter] at hu
              rw [Finset.card_map, Finset.card_product, hnonD2_card,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hu.2.2]
              ring
          _ = (diagLow r).card * (2 * (n - r)) := by simp
          _ = 2 * (n - r) * profileCountA n r r := by
              rw [card_lowerLayerFinset_profile n r r, Nat.mul_comm]
      · intro u1 _ u2 _ hu
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [attachSecondEmb, Finset.mem_map, Prod.exists] at hp1 hp2
        obtain ⟨j1, w1, _, rfl⟩ := hp1
        obtain ⟨j2, w2, _, hpair⟩ := hp2
        have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
        have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
          obtain ⟨x1, _, hx1⟩ :=
            mem_lowerLayerFinset_iff.mp (Finset.mem_filter.mp ‹u1 ∈ diagLow r›).1
          obtain ⟨x2, _, hx2⟩ :=
            mem_lowerLayerFinset_iff.mp (Finset.mem_filter.mp ‹u2 ∈ diagLow r›).1
          rw [hx1, hx2]; simp
        exact hu (Subtype.ext
          (by rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast]))
    · intro r1 _ r2 _ hr
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [attachSecondEmb, Finset.mem_biUnion, Finset.mem_map, Prod.exists] at hp1 hp2
      obtain ⟨u1, hu1, j1, w1, _, rfl⟩ := hp1
      obtain ⟨u2, hu2, j2, w2, _, hpair⟩ := hp2
      have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
      have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
        obtain ⟨x1, _, hx1⟩ := mem_lowerLayerFinset_iff.mp (Finset.mem_filter.mp hu1).1
        obtain ⟨x2, _, hx2⟩ := mem_lowerLayerFinset_iff.mp (Finset.mem_filter.mp hu2).1
        rw [hx1, hx2]; simp
      have hu_eq : u1 = u2 := Subtype.ext (by
        rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast])
      subst hu_eq
      exact hr ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1)
  have hA3_sum : A3.card = ∑ r ∈ R, r * profileCountA n r r := by
    let diagUp (r : ℕ) := (upperLayerFinset n).filter fun u ↦
      (activeFirstGroup n u.1).card = r ∧ (activeSecondGroup n u.1).card = r
    have hpart : A3 = R.biUnion fun r ↦
        (diagUp r).biUnion fun u ↦
          (activeFirstGroup n u.1).map (attachFirstEmb (Fin.init u.1)) := by
      ext ⟨y, i⟩
      simp only [A3, R, diagUp, attachFirstEmb, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        mem_upperLayerFinset_iff, Finset.mem_map, Subtype.exists]
      constructor
      · rintro ⟨hy, hdiag, hi⟩
        have hyY : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hy
        refine ⟨(activeFirstGroup n (Fin.snoc y 1)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
          Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hyY,
          ⟨⟨y, hyY, rfl⟩, rfl, hdiag.symm⟩, i, hi, ?_⟩
        simp
      · rintro ⟨r, _, u, hu, ⟨⟨y', hy', hu_eq⟩, hr1, hr2⟩, i', hi', hpair⟩
        have hy_init : Fin.init u = y := (Prod.mk.inj hpair).1
        have hi_eq : i' = i := (Prod.mk.inj hpair).2
        subst hi_eq
        have hy_eq : y = y' := by rw [← hy_init, hu_eq, Fin.init_snoc]
        subst hy_eq
        rw [hu_eq] at hr1 hr2 hi'
        exact ⟨(Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mpr hy', hr1.trans hr2.symm, hi'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_biUnion]
      · calc ∑ u ∈ diagUp r, ((activeFirstGroup n u.1).map _).card
            = ∑ u ∈ diagUp r, r := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [diagUp, Finset.mem_filter] at hu
              rw [Finset.card_map, hu.2.1]
          _ = (diagUp r).card * r := by simp
          _ = r * profileCountA n r r := by
              rw [card_upperLayerFinset_profile n r r, Nat.mul_comm]
      · intro u1 _ u2 _ hu
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [attachFirstEmb, Finset.mem_map] at hp1 hp2
        obtain ⟨i1, _, rfl⟩ := hp1
        obtain ⟨i2, _, hpair⟩ := hp2
        have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
        have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
          obtain ⟨y1, _, hy1⟩ :=
            mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp ‹u1 ∈ diagUp r›).1
          obtain ⟨y2, _, hy2⟩ :=
            mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp ‹u2 ∈ diagUp r›).1
          rw [hy1, hy2]; simp
        exact hu (Subtype.ext
          (by rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast]))
    · intro r1 _ r2 _ hr
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [attachFirstEmb, Finset.mem_biUnion, Finset.mem_map] at hp1 hp2
      obtain ⟨u1, hu1, i1, _, rfl⟩ := hp1
      obtain ⟨u2, hu2, i2, _, hpair⟩ := hp2
      have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
      have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
        obtain ⟨y1, _, hy1⟩ := mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp hu1).1
        obtain ⟨y2, _, hy2⟩ := mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp hu2).1
        rw [hy1, hy2]; simp
      have hu_eq : u1 = u2 := Subtype.ext (by
        rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast])
      subst hu_eq
      exact hr ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1)
  have hA4_sum : A4.card = ∑ r ∈ R, 2 * (n - r) * profileCountA n r r := by
    let diagUp (r : ℕ) := (upperLayerFinset n).filter fun u ↦
      (activeFirstGroup n u.1).card = r ∧ (activeSecondGroup n u.1).card = r
    have hpart : A4 = R.biUnion fun r ↦
        (diagUp r).biUnion fun u ↦
          ((Finset.univ \ activeSecondGroup n u.1) ×ˢ nonD2).map
            (attachSecondEmb (Fin.init u.1)) := by
      ext ⟨y, j, w⟩
      simp only [A4, R, diagUp, attachSecondEmb, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, mem_upperLayerFinset_iff, Finset.mem_map,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨hy, hw⟩, hdiag, hj⟩
        have hyY : y ∈ upperPointsY n := (Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mp hy
        refine ⟨(activeFirstGroup n (Fin.snoc y 1)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
          Fin.snoc y 1, snoc_one_mem_vertexSet_polytopeP_iff.mpr hyY,
          ⟨⟨y, hyY, rfl⟩, rfl, hdiag.symm⟩, (j, w), ⟨hj, hw⟩, ?_⟩
        simp
      · rintro ⟨r, _, u, hu, ⟨⟨y', hy', hu_eq⟩, hr1, hr2⟩, ⟨j', w'⟩, ⟨hj', hw'⟩, hpair⟩
        have hy_init : Fin.init u = y := (Prod.mk.inj hpair).1
        have hj_eq : j' = j := (Prod.mk.inj (Prod.mk.inj hpair).2).1
        have hw_eq : w' = w := (Prod.mk.inj (Prod.mk.inj hpair).2).2
        subst hj_eq; subst hw_eq
        have hy_eq : y = y' := by rw [← hy_init, hu_eq, Fin.init_snoc]
        subst hy_eq
        rw [hu_eq] at hr1 hr2 hj'
        exact ⟨⟨(Set.ext_iff.mp (coe_finsetUpperPointsY n) y).mpr hy', hw'⟩,
          hr1.trans hr2.symm, hj'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_biUnion]
      · calc ∑ u ∈ diagUp r,
              (((Finset.univ \ activeSecondGroup n u.1) ×ˢ nonD2).map _).card
            = ∑ u ∈ diagUp r, 2 * (n - r) := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [diagUp, Finset.mem_filter] at hu
              rw [Finset.card_map, Finset.card_product, hnonD2_card,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hu.2.2]
              ring
          _ = (diagUp r).card * (2 * (n - r)) := by simp
          _ = 2 * (n - r) * profileCountA n r r := by
              rw [card_upperLayerFinset_profile n r r, Nat.mul_comm]
      · intro u1 _ u2 _ hu
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [attachSecondEmb, Finset.mem_map, Prod.exists] at hp1 hp2
        obtain ⟨j1, w1, _, rfl⟩ := hp1
        obtain ⟨j2, w2, _, hpair⟩ := hp2
        have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
        have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
          obtain ⟨y1, _, hy1⟩ :=
            mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp ‹u1 ∈ diagUp r›).1
          obtain ⟨y2, _, hy2⟩ :=
            mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp ‹u2 ∈ diagUp r›).1
          rw [hy1, hy2]; simp
        exact hu (Subtype.ext
          (by rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast]))
    · intro r1 _ r2 _ hr
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [attachSecondEmb, Finset.mem_biUnion, Finset.mem_map, Prod.exists] at hp1 hp2
      obtain ⟨u1, hu1, j1, w1, _, rfl⟩ := hp1
      obtain ⟨u2, hu2, j2, w2, _, hpair⟩ := hp2
      have hinit : Fin.init u1.1 = Fin.init u2.1 := (Prod.mk.inj hpair).1.symm
      have hlast : u1.1 (Fin.last (4 * n)) = u2.1 (Fin.last (4 * n)) := by
        obtain ⟨y1, _, hy1⟩ := mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp hu1).1
        obtain ⟨y2, _, hy2⟩ := mem_upperLayerFinset_iff.mp (Finset.mem_filter.mp hu2).1
        rw [hy1, hy2]; simp
      have hu_eq : u1 = u2 := Subtype.ext (by
        rw [← Fin.snoc_init_self u1.1, ← Fin.snoc_init_self u2.1, hinit, hlast])
      subst hu_eq
      exact hr ((Finset.mem_filter.mp hu1).2.1.symm.trans (Finset.mem_filter.mp hu2).2.1)
  have h3_nat : 3 * (G.edgeBoundaryFinset (cutSetS n)).card =
      ∑ r ∈ R, profileCountA n r r * (12 * (n - r) + 5 * r) := by
    rw [hbdry_eq_arcs, hout_card]
    have hmul : 3 * (A1.card + A2.card + A3.card + A4.card) =
        3 * A1.card + 3 * A2.card + 3 * A3.card + 3 * A4.card := by ring
    rw [hmul, hA1_sum, hA2_sum, hA3_sum, hA4_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have h3_real : (3 : ℝ) * ((G.edgeBoundaryFinset (cutSetS n)).card : ℝ) =
      (3 : ℝ) * ∑ r ∈ R,
        (profileCountA n r r : ℝ) * (4 * ((n - r : ℕ) : ℝ) + 5 * (r : ℝ) / 3) := by
    have hcast : ((3 * (G.edgeBoundaryFinset (cutSetS n)).card : ℕ) : ℝ) =
        ((∑ r ∈ R, profileCountA n r r * (12 * (n - r) + 5 * r) : ℕ) : ℝ) :=
      congrArg Nat.cast h3_nat
    push_cast at hcast
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  linarith

/-- **Lemma (`lem:cut-boundary`, upper bound)**: for every `n \ge 1`,
`|\delta_{G_n}(S_n)| \le 4n \sum_{r=0}^n A_{r, r}`. -/
theorem lemma_cut_boundary {n : ℕ} (hn : 1 ≤ n) [Fintype (vertexSet (polytopeP n))]
    [DecidableRel (polytopeGraph (polytopeP n)).Adj] :
    ((polytopeGraph (polytopeP n)).edgeBoundaryFinset (cutSetS n)).card ≤
      4 * n * ∑ r ∈ Finset.range (n + 1), profileCountA n r r := by
  have hexact := lemma_cut_boundary_exact hn
  have hle :
      (((polytopeGraph (polytopeP n)).edgeBoundaryFinset (cutSetS n)).card : ℝ) ≤
        ((4 * n * ∑ r ∈ Finset.range (n + 1), profileCountA n r r : ℕ) : ℝ) := by
    rw [hexact]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
    rw [hsub_cast]
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hA_nonneg : (0 : ℝ) ≤ (profileCountA n r r : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hle

end CutBoundary

end Papers.arxiv_2608_01870
