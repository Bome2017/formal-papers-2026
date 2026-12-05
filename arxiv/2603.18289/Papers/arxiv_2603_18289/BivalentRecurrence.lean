module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.Recurrence
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Bivalent-Neighbor Recurrence and Degree-Four Complete Reduction

Formalizes the recurrence for vertices with `2 ≤ b ≤ n / 2` bivalent neighbors
(`thm:recurrence`), the step-two degree-four specialization (`ex:degree-four-step-two`), and the
complete degree-four reduction (`main.tex:339-442`) of `arXiv:2603.18289v1`.

## Main declarations

* `Papers.arxiv_2603_18289.loCountNV_recurrence`,
  `Papers.arxiv_2603_18289.loPolyNV_recurrence`: bivalent-neighbor recurrence (`thm:recurrence`).
* `Papers.arxiv_2603_18289.loCountNV_ex_degree_four_step_two_expanded`,
  `Papers.arxiv_2603_18289.loCountNV_ex_degree_four_step_two`,
  `Papers.arxiv_2603_18289.loCountNV_ex_degree_four_step_two_of_recurrence`: expanded and
  simplified degree-four step-two formulas (`ex:degree-four-step-two`).
* `Papers.arxiv_2603_18289.loCountNV_ex_degree_four_full_expanded`,
  `Papers.arxiv_2603_18289.loCountNV_ex_degree_four_full`,
  `Papers.arxiv_2603_18289.loCount_ex_degree_four_full`,
  `Papers.arxiv_2603_18289.loPoly_ex_degree_four_full`: complete degree-four reduction
  (`main.tex:411-440`).

## Source correspondence

Corresponds to `thm:recurrence`, `ex:degree-four-step-two`, and the degree-four reduction example
in Section 3.2 (`main.tex:339-442`) of `arXiv:2603.18289v1`, matching `degree_four_recursion_2.png`
and `degree_four_full_recursion.png`. Note that `main.tex:340` states `ℓ = n - 2b + 1` in
`thm:recurrence` (confirmed by `ex:degree-four-step-two`), whereas the proof prose at
`main.tex:350` contains a harmless typo `n - 2b + 2`; `ℓ = n - 2b + 1` is sharp and formalized
faithfully.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open _root_.SimpleGraph Finset

public section

section BivalentRecurrence

private lemma bivalent_adj_color_eq_at {V : Type*} [Fintype V] {G : NVGraph V}
    [DecidableRel G.voting.Adj] {v u : V} {ℓ : ℕ} {α : Type*} [DecidableEq α] {c : V → α}
    (hc : IsLocallyOptimalWithLeaves G v ℓ c) (hdeg : G.voting.degree u = 2)
    (hadj : G.voting.Adj v u) : c u = c v := by
  by_contra hne
  have hx := ((isLocallyOptimalWithLeaves_iff G v ℓ c).mp hc).1 u hadj.ne'
  have hcv : 1 ≤ colorCount G.voting c u (c v) := by
    rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨v, mem_filter.mpr ⟨(G.voting.mem_neighborFinset u v).mpr hadj.symm, rfl⟩⟩
  have hlt := hx.2 (c v) (Ne.symm hne)
  have hsum := colorCount_add_colorCount_ne_le_degree G.voting c u (Ne.symm hne)
  rw [hdeg] at hsum
  omega

private lemma colorCount_split_bivalent {V : Type*} [Fintype V] {G : NVGraph V}
    [DecidableRel G.voting.Adj] {v : V} {ℓ : ℕ} {α : Type*} [DecidableEq α] {c : V → α}
    (hc : IsLocallyOptimalWithLeaves G v ℓ c) :
    let W := (G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w ≠ 2
    colorCount G.voting c v (c v) =
        bivalentNeighborCount G.voting v + (W.filter fun w ↦ c w = c v).card ∧
      ∀ γ : α, γ ≠ c v → colorCount G.voting c v γ = (W.filter fun w ↦ c w = γ).card := by
  classical
  intro W
  let B := (G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w = 2
  have hB : ∀ w ∈ B, c w = c v := fun w hw ↦ by
    simp only [B, mem_filter, G.voting.mem_neighborFinset] at hw
    exact bivalent_adj_color_eq_at hc hw.2 hw.1
  constructor
  · rw [colorCount_def, bivalentNeighborCount_def]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (G.voting.neighborFinset v).filter fun w ↦ c w = c v)
      (p := fun w ↦ G.voting.degree w = 2)
    have h1 : ((G.voting.neighborFinset v).filter fun w ↦ c w = c v).filter
        (fun w ↦ G.voting.degree w = 2) = B := by
      ext w; simp only [B, mem_filter, and_assoc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦
        ⟨h1, hB w (mem_filter.mpr ⟨h1, h3⟩), h3⟩⟩
    have h2 : ((G.voting.neighborFinset v).filter fun w ↦ c w = c v).filter
        (fun w ↦ ¬ G.voting.degree w = 2) = W.filter fun w ↦ c w = c v := by
      ext w; simp only [W, mem_filter]; tauto
    rw [h1, h2] at hpart
    exact hpart.symm
  · intro γ hγ; rw [colorCount_def]
    congr 1; ext w; simp only [W, mem_filter]
    refine ⟨fun ⟨hw, hcw⟩ ↦ ⟨⟨hw, fun hdeg ↦ hγ (hcw.symm.trans
      (hB w (mem_filter.mpr ⟨hw, hdeg⟩)))⟩, hcw⟩, fun ⟨⟨hw, _⟩, hcw⟩ ↦ ⟨hw, hcw⟩⟩

private lemma loSetNV_subset_loBaseSetNV {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {v : V} {k : ℕ}
    (hb : 2 ≤ bivalentNeighborCount G.voting v)
    (hbn : 2 * bivalentNeighborCount G.voting v ≤ G.voting.degree v) :
    loSetNV G k ⊆
      loBaseSetNV G v (G.voting.degree v - 2 * bivalentNeighborCount G.voting v + 1) k := by
  intro c hc
  rw [mem_loSetNV] at hc
  rw [mem_loBaseSetNV, isLocallyOptimalWithLeaves_iff]
  have hc0 : IsLocallyOptimalWithLeaves G v 0 c :=
    (isLocallyOptimalWithLeaves_zero_iff G v c).mpr hc
  have hsplit := colorCount_split_bivalent hc0
  dsimp only at hsplit
  have hnv := ((isLocallyOptimalWithLeaves_iff G v 0 c).mp hc0).2.2
  have hx := ((isLocallyOptimalWithLeaves_iff G v 0 c).mp hc0).1
  refine ⟨hx, ⟨by omega, fun γ hγ ↦ ?_⟩, hnv⟩
  have hW_card : ((G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w ≠ 2).card ≤
      G.voting.degree v - bivalentNeighborCount G.voting v := by
    rw [bivalentNeighborCount_def]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := G.voting.neighborFinset v) (p := fun w ↦ G.voting.degree w = 2)
    simp_rw [← ne_eq] at hsum
    rw [G.voting.card_neighborFinset_eq_degree] at hsum
    omega
  have hγ_le := ((hsplit.2 γ hγ).trans_le (Finset.card_filter_le _ _)).trans hW_card
  have hv_ge : bivalentNeighborCount G.voting v ≤ colorCount G.voting c v (c v) := by
    rw [hsplit.1]; omega
  rw [bivalentNeighborCount_def] at hb hbn hv_ge hγ_le ⊢
  omega

/-- Bivalent-neighbor local recurrence (`thm:recurrence`, `main.tex:340-346`) for `NVGraph`:
for a vertex `v` of degree `n` with `b` bivalent neighbors (`2 ≤ b ≤ n / 2`), letting `W` be
the non-bivalent neighbors of `v` and `ℓ = n - 2b + 1`, `loCountNV G k` is expressed as a
`ℤ`-linear combination of `loCountNV (G.modify v ℓ W' 𝒯) k` and `loCountNV (G.modify v 0 W' ∅) k`.
-/
theorem loCountNV_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V)
    (hb : 2 ≤ bivalentNeighborCount G.voting v)
    (hbn : 2 * bivalentNeighborCount G.voting v ≤ G.voting.degree v) (k : ℕ) :
    let n := G.voting.degree v
    let b := bivalentNeighborCount G.voting v
    let ℓ := n - 2 * b + 1
    let W := (G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w ≠ 2
    (loCountNV G k : ℤ) =
      (loCountNV (G.modify v ℓ ∅ ∅) k : ℤ) -
        ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), (-1 : ℤ) ^ (r + 1) *
          ∑ p ∈ (W.powerset ×ˢ (W.powersetCard b).powerset).filter
              (fun p ↦ p.1.card + p.2.card = r),
            (loCountNV (G.modify v ℓ p.1 p.2) k : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n - b), (-1 : ℤ) ^ (j + 1) *
          ∑ W' ∈ W.powersetCard j, (loCountNV (G.modify v 0 W' ∅) k : ℤ) := by
  classical
  intro n b ℓ W
  have hW_sub : W ⊆ G.voting.neighborFinset v := Finset.filter_subset _ _
  have hW_card : W.card = n - b := by
    have hb_def : b = ((G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w = 2).card :=
      bivalentNeighborCount_def G.voting v
    have hsum := Finset.card_filter_add_card_filter_not
      (s := G.voting.neighborFinset v) (p := fun w ↦ G.voting.degree w = 2)
    rw [G.voting.card_neighborFinset_eq_degree] at hsum
    change ((G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w = 2).card + W.card = n
      at hsum
    omega
  let Base := loBaseSetNV G v ℓ k
  let SubSet : V → Finset (V → Fin k) := fun w ↦ Base.filter fun c ↦ c w = c v
  let CliqueSet : Finset V → Finset (V → Fin k) :=
    fun T ↦ Base.filter fun c ↦ ∀ x ∈ T, ∀ y ∈ T, c x = c y
  let BadSet := W.biUnion SubSet ∪ (W.powersetCard b).biUnion CliqueSet
  let GoodExtra := W.biUnion fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v
  have hBase_sub : loSetNV G k ⊆ Base := loSetNV_subset_loBaseSetNV hb hbn
  have hBad_sub : BadSet ⊆ Base := by
    intro c hc; rcases mem_union.mp hc with hc1 | hc2
    · obtain ⟨w, _, hw⟩ := mem_biUnion.mp hc1; exact (mem_filter.mp hw).1
    · obtain ⟨T, _, hT⟩ := mem_biUnion.mp hc2; exact (mem_filter.mp hT).1
  have hGood_sub : GoodExtra ⊆ BadSet := by
    intro c hc; obtain ⟨w, hwW, hcw⟩ := mem_biUnion.mp hc
    rw [mem_filter] at hcw
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr
      ⟨w, hwW, mem_filter.mpr ⟨hBase_sub hcw.1, hcw.2⟩⟩))
  have hBad_eq : ∀ c ∈ Base,
      (c ∈ BadSet ↔
        (∃ w ∈ W, c w = c v) ∨ ∃ T ∈ W.powersetCard b, ∀ x ∈ T, ∀ y ∈ T, c x = c y) :=
    fun c hc ↦ by
      simp only [BadSet, mem_union, mem_biUnion, SubSet, CliqueSet, mem_filter, hc, true_and]
  have hSetEq : loSetNV G k = (Base \ BadSet) ∪ GoodExtra := by
    ext c; constructor
    · intro hc
      have hcb : c ∈ Base := hBase_sub hc
      by_cases hcBad : c ∈ BadSet
      · refine mem_union.mpr (Or.inr ?_)
        rcases (hBad_eq c hcb).mp hcBad with ⟨w, hwW, hcw⟩ | ⟨T, hT, hcT⟩
        · exact mem_biUnion.mpr ⟨w, hwW, mem_filter.mpr ⟨hc, hcw⟩⟩
        · by_cases hex : ∃ w ∈ W, c w = c v
          · obtain ⟨w, hwW, hcw⟩ := hex
            exact mem_biUnion.mpr ⟨w, hwW, mem_filter.mpr ⟨hc, hcw⟩⟩
          · exfalso
            have hTne : T.Nonempty := Finset.card_pos.mp ((mem_powersetCard.mp hT).2 ▸ by omega)
            obtain ⟨t₀, ht₀⟩ := hTne
            have ht₀W : t₀ ∈ W := (mem_powersetCard.mp hT).1 ht₀
            have hne_v : c t₀ ≠ c v := fun h ↦ hex ⟨t₀, ht₀W, h⟩
            have hsplit := colorCount_split_bivalent
              ((isLocallyOptimalWithLeaves_zero_iff G v c).mpr (mem_loSetNV.mp hc))
            dsimp only at hsplit
            have hW_zero : (W.filter fun w ↦ c w = c v).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro w hw; rw [mem_filter] at hw; exact hex ⟨w, hw.1, hw.2⟩
            have hcv_eq : colorCount G.voting c v (c v) = b := by rw [hsplit.1, hW_zero, add_zero]
            have hct₀_ge : b ≤ colorCount G.voting c v (c t₀) := by
              rw [hsplit.2 (c t₀) hne_v, ← (mem_powersetCard.mp hT).2]
              exact Finset.card_le_card fun x hx ↦
                mem_filter.mpr ⟨(mem_powersetCard.mp hT).1 hx, hcT x hx t₀ ht₀⟩
            have hlo_v := (isLocallyOptimal_iff G.voting c).mp ((isLocallyOptimalNV_iff G c).mp
              (mem_loSetNV.mp hc)).1 v
            have hlt := hlo_v.2 (c t₀) hne_v
            omega
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hcb, hcBad⟩))
    · intro hc; rcases mem_union.mp hc with hdiff | hgood
      · obtain ⟨hcb, hcBad⟩ := mem_sdiff.mp hdiff
        have hnot := (not_congr (hBad_eq c hcb)).mp hcBad
        push Not at hnot
        have hcBase := (mem_loBaseSetNV.mp hcb)
        have hsplit := colorCount_split_bivalent hcBase
        dsimp only at hsplit
        have hW_zero : (W.filter fun w ↦ c w = c v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_filter] at hw; exact hnot.1 w hw.1 hw.2
        have hcv_eq : colorCount G.voting c v (c v) = b := by rw [hsplit.1, hW_zero, add_zero]
        rw [mem_loSetNV, ← isLocallyOptimalWithLeaves_zero_iff G v, isLocallyOptimalWithLeaves_iff]
        refine ⟨((isLocallyOptimalWithLeaves_iff G v ℓ c).mp hcBase).1, ⟨by omega, fun γ hγ ↦ ?_⟩,
          ((isLocallyOptimalWithLeaves_iff G v ℓ c).mp hcBase).2.2⟩
        rw [hcv_eq, hsplit.2 γ hγ]
        by_contra hge; push Not at hge
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
        have hT : T ∈ W.powersetCard b :=
          mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩
        obtain ⟨x, hx, y, hy, hne⟩ := hnot.2 T hT
        exact hne (((mem_filter.mp (hTsub hx)).2).trans ((mem_filter.mp (hTsub hy)).2).symm)
      · obtain ⟨_, _, hcw⟩ := mem_biUnion.mp hgood
        exact (mem_filter.mp hcw).1
  have hdisj : Disjoint (Base \ BadSet) GoodExtra :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (mem_sdiff.mp hx1).2 (hGood_sub hx2)
  have hcard_eq : (loCountNV G k : ℤ) =
      (Base.card : ℤ) - (BadSet.card : ℤ) + (GoodExtra.card : ℤ) := by
    rw [loCountNV_def, hSetEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset hBad_sub]
    have hle : BadSet.card ≤ Base.card := Finset.card_le_card hBad_sub
    omega
  have hBase_card : Base.card = loCountNV (G.modify v ℓ ∅ ∅) k := by
    rw [loCountNV_modify_eq_card_filter ℓ (Finset.empty_subset _) ∅ k]
    congr 1; ext c; simp [Base]
  let Idx : Finset (V ⊕ Finset V) := W.disjSum (W.powersetCard b)
  let F : V ⊕ Finset V → Finset (V → Fin k) := Sum.elim SubSet CliqueSet
  have hBad_biUnion : BadSet = Idx.biUnion F := by
    ext c; simp only [BadSet, Idx, F, mem_union, mem_biUnion, mem_disjSum]
    constructor
    · rintro (⟨w, hw, hcw⟩ | ⟨T, hT, hcT⟩)
      · exact ⟨.inl w, Or.inl ⟨w, hw, rfl⟩, hcw⟩
      · exact ⟨.inr T, Or.inr ⟨T, hT, rfl⟩, hcT⟩
    · rintro ⟨a, (⟨w, hw, rfl⟩ | ⟨T, hT, rfl⟩), hca⟩
      · exact Or.inl ⟨w, hw, hca⟩
      · exact Or.inr ⟨T, hT, hca⟩
  have hIE_Bad := Finset.inclusion_exclusion_card_biUnion Idx F
  rw [← hBad_biUnion] at hIE_Bad
  let preL : Finset (V ⊕ Finset V) → Finset V := fun t ↦ t.preimage Sum.inl Sum.inl_injective.injOn
  let preR : Finset (V ⊕ Finset V) → Finset (Finset V) :=
    fun t ↦ t.preimage Sum.inr Sum.inr_injective.injOn
  let PSub := (W.powerset ×ˢ (W.powersetCard b).powerset).filter
    fun p : Finset V × Finset (Finset V) ↦ 1 ≤ p.1.card + p.2.card
  let eIdx : ↥({x ∈ Idx.powerset | x.Nonempty}) ≃ ↥PSub :=
    { toFun := fun t ↦ ⟨(preL t.1, preR t.1), by
        have ht := mem_filter.mp t.2
        have htIdx := mem_powerset.mp ht.1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr fun w hw ↦ ?_,
          mem_powerset.mpr fun T hT ↦ ?_⟩, ?_⟩
        · simp only [preL, mem_preimage] at hw
          rcases mem_disjSum.mp (htIdx hw) with ⟨a, ha, haeq⟩ | ⟨_, _, hbeq⟩
          · exact Sum.inl.inj haeq ▸ ha
          · cases hbeq
        · simp only [preR, mem_preimage] at hT
          rcases mem_disjSum.mp (htIdx hT) with ⟨_, _, haeq⟩ | ⟨T', hT', hTeq⟩
          · cases haeq
          · exact Sum.inr.inj hTeq ▸ hT'
        · have hdisj_sum : (preL t.1).disjSum (preR t.1) = t.1 := by
            ext x; rcases x with w | T <;> simp [preL, preR, mem_disjSum]
          have hcard := congrArg Finset.card hdisj_sum
          rw [Finset.card_disjSum] at hcard
          rw [hcard]; exact Finset.card_pos.mpr ht.2⟩
      invFun := fun p ↦ ⟨p.1.1.disjSum p.1.2, by
        have hp := mem_filter.mp p.2
        have hpProd := mem_product.mp hp.1
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx ↦ ?_,
          Finset.card_pos.mp (by rw [Finset.card_disjSum]; exact hp.2)⟩
        rcases mem_disjSum.mp hx with ⟨w, hw, rfl⟩ | ⟨T, hT, rfl⟩
        · exact mem_disjSum.mpr (Or.inl ⟨w, mem_powerset.mp hpProd.1 hw, rfl⟩)
        · exact mem_disjSum.mpr (Or.inr ⟨T, mem_powerset.mp hpProd.2 hT, rfl⟩)⟩
      left_inv := fun t ↦ Subtype.ext <| by
        ext x; rcases x with w | T <;> simp [preL, preR, mem_disjSum]
      right_inv := fun p ↦ Subtype.ext <| Prod.ext
        (by ext w; simp [preL])
        (by ext T; simp [preR]) }
  have hBad_sum : (BadSet.card : ℤ) =
      ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), (-1 : ℤ) ^ (r + 1) *
        ∑ p ∈ (W.powerset ×ˢ (W.powersetCard b).powerset).filter
            (fun p ↦ p.1.card + p.2.card = r),
          (loCountNV (G.modify v ℓ p.1 p.2) k : ℤ) := by
    rw [hIE_Bad]
    refine (Fintype.sum_equiv eIdx _ (fun p ↦ (-1 : ℤ) ^ (p.1.1.card + p.1.2.card + 1) *
        (loCountNV (G.modify v ℓ p.1.1 p.1.2) k : ℤ)) fun t ↦ ?_).trans ?_
    · have ht := (mem_filter.mp t.2).2
      have hdisj_sum : (preL t.1).disjSum (preR t.1) = t.1 := by
        ext x; rcases x with w | T <;> simp [preL, preR, mem_disjSum]
      have hcard_t : t.1.card = (preL t.1).card + (preR t.1).card := by
        conv_lhs => rw [← hdisj_sum, Finset.card_disjSum]
      have hW'_sub : preL t.1 ⊆ G.voting.neighborFinset v :=
        ((mem_powerset.mp (mem_product.mp (mem_filter.mp (eIdx t).2).1).1).trans hW_sub)
      have hinf_eq : t.1.inf' ht F = Base.filter fun c ↦
          (∀ w ∈ preL t.1, c w = c v) ∧ (∀ T ∈ preR t.1, ∀ x ∈ T, ∀ y ∈ T, c x = c y) := by
        ext c; rw [Finset.mem_inf' ht, mem_filter]
        constructor
        · intro hall
          obtain ⟨a, ha⟩ := ht
          have hcBase : c ∈ Base := by
            have hca := hall a ha
            rcases a with w | T
            · exact (mem_filter.mp hca).1
            · exact (mem_filter.mp hca).1
          refine ⟨hcBase, fun w hw ↦ ?_, fun T hT ↦ ?_⟩
          · exact (mem_filter.mp (hall (.inl w) (mem_preimage.mp hw))).2
          · exact (mem_filter.mp (hall (.inr T) (mem_preimage.mp hT))).2
        · rintro ⟨hcBase, hL, hR⟩ a ha
          rcases a with w | T
          · exact mem_filter.mpr ⟨hcBase, hL w (mem_preimage.mpr ha)⟩
          · exact mem_filter.mpr ⟨hcBase, hR T (mem_preimage.mpr ha)⟩
      rw [hcard_t, hinf_eq, ← loCountNV_modify_eq_card_filter ℓ hW'_sub (preR t.1) k]
      rfl
    · rw [Finset.sum_coe_sort PSub fun p ↦
        (-1 : ℤ) ^ (p.1.card + p.2.card + 1) * (loCountNV (G.modify v ℓ p.1 p.2) k : ℤ)]
      have hmaps : ∀ p ∈ PSub, p.1.card + p.2.card ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)) := by
        intro p hp
        have hpf := mem_filter.mp hp
        have hpProd := mem_product.mp hpf.1
        have h1 : p.1.card ≤ n - b := hW_card ▸ Finset.card_le_card (mem_powerset.mp hpProd.1)
        have hsub_pow : W.powersetCard b ⊆ W.powerset :=
          fun T hT ↦ mem_powerset.mpr (mem_powersetCard.mp hT).1
        have h2 : p.2.card ≤ 2 ^ (n - b) := by
          calc p.2.card ≤ (W.powersetCard b).card :=
                Finset.card_le_card (mem_powerset.mp hpProd.2)
            _ ≤ W.powerset.card := Finset.card_le_card hsub_pow
            _ = 2 ^ (n - b) := by rw [Finset.card_powerset, hW_card]
        exact Finset.mem_Icc.mpr ⟨hpf.2, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hfilt : PSub.filter (fun p ↦ p.1.card + p.2.card = r) =
          (W.powerset ×ˢ (W.powersetCard b).powerset).filter
            (fun p ↦ p.1.card + p.2.card = r) := by
        ext p; simp only [PSub, mem_filter]; constructor
        · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq⟩
        · rintro ⟨hp, heq⟩; exact ⟨⟨hp, heq ▸ hr1⟩, heq⟩
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(mem_filter.mp hp).2]
  have hIE_Good := Finset.inclusion_exclusion_card_biUnion W
    fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v
  rw [show (W.biUnion fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v) = GoodExtra from rfl]
    at hIE_Good
  have hGood_sum : (GoodExtra.card : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n - b), (-1 : ℤ) ^ (j + 1) *
        ∑ W' ∈ W.powersetCard j, (loCountNV (G.modify v 0 W' ∅) k : ℤ) := by
    let WSub := {x ∈ W.powerset | x.Nonempty}
    have hterm : ∀ t : ↥WSub,
        (-1 : ℤ) ^ (t.1.card + 1) *
          ((t.1.inf' (mem_filter.mp t.2).2
            fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v).card : ℤ) =
          (-1 : ℤ) ^ (t.1.card + 1) * (loCountNV (G.modify v 0 t.1 ∅) k : ℤ) := by
      intro t
      have ht := mem_filter.mp t.2
      have hW'_sub : t.1 ⊆ G.voting.neighborFinset v := (mem_powerset.mp ht.1).trans hW_sub
      have hW'_ne : t.1.Nonempty := ht.2
      have hinf_eq : t.1.inf' hW'_ne (fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v) =
          (loBaseSetNV G v 0 k).filter fun c ↦
            (∀ w ∈ t.1, c w = c v) ∧
              (∀ T ∈ (∅ : Finset (Finset V)), ∀ x ∈ T, ∀ y ∈ T, c x = c y) := by
        ext c; rw [Finset.mem_inf' hW'_ne, mem_filter, loBaseSetNV_zero]
        constructor
        · intro hall
          obtain ⟨w₀, hw₀⟩ := hW'_ne
          exact ⟨(mem_filter.mp (hall w₀ hw₀)).1,
            fun w hw ↦ (mem_filter.mp (hall w hw)).2, by simp⟩
        · rintro ⟨hc, hall, _⟩ w hw; exact mem_filter.mpr ⟨hc, hall w hw⟩
      rw [hinf_eq, ← loCountNV_modify_eq_card_filter 0 hW'_sub ∅ k]
    have hmaps : ∀ W' ∈ WSub, W'.card ∈ Finset.Icc 1 (n - b) := by
      intro W' hW'; have h := mem_filter.mp hW'
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr h.2,
        hW_card ▸ Finset.card_le_card (mem_powerset.mp h.1)⟩
    calc (GoodExtra.card : ℤ)
        = ∑ t : ↥WSub, (-1 : ℤ) ^ (t.1.card + 1) *
            ((t.1.inf' (mem_filter.mp t.2).2
              fun w ↦ (loSetNV G k).filter fun c ↦ c w = c v).card : ℤ) := hIE_Good
      _ = ∑ t : ↥WSub, (-1 : ℤ) ^ (t.1.card + 1) * (loCountNV (G.modify v 0 t.1 ∅) k : ℤ) :=
          Fintype.sum_congr _ _ hterm
      _ = ∑ W' ∈ WSub, (-1 : ℤ) ^ (W'.card + 1) * (loCountNV (G.modify v 0 W' ∅) k : ℤ) :=
          Finset.sum_coe_sort WSub fun W' ↦
            (-1 : ℤ) ^ (W'.card + 1) * (loCountNV (G.modify v 0 W' ∅) k : ℤ)
      _ = ∑ j ∈ Finset.Icc 1 (n - b),
            ∑ W' ∈ WSub.filter (fun W' ↦ W'.card = j),
              (-1 : ℤ) ^ (W'.card + 1) * (loCountNV (G.modify v 0 W' ∅) k : ℤ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ j ∈ Finset.Icc 1 (n - b), (-1 : ℤ) ^ (j + 1) *
            ∑ W' ∈ W.powersetCard j, (loCountNV (G.modify v 0 W' ∅) k : ℤ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hfilt : WSub.filter (fun W' ↦ W'.card = j) = W.powersetCard j := by
            ext W'; simp only [WSub, mem_filter, mem_powerset, mem_powersetCard]
            exact ⟨fun ⟨⟨hsub, _⟩, hcard⟩ ↦ ⟨hsub, hcard⟩,
              fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hcard⟩⟩
          rw [hfilt, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W' hW' ↦ ?_
          rw [(mem_powersetCard.mp hW').2]
  rw [hcard_eq, hBase_card, hBad_sum, hGood_sum]

/-- Polynomial form of `thm:recurrence` for `NVGraph`. -/
theorem loPolyNV_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V)
    (hb : 2 ≤ bivalentNeighborCount G.voting v)
    (hbn : 2 * bivalentNeighborCount G.voting v ≤ G.voting.degree v) :
    let n := G.voting.degree v
    let b := bivalentNeighborCount G.voting v
    let ℓ := n - 2 * b + 1
    let W := (G.voting.neighborFinset v).filter fun w ↦ G.voting.degree w ≠ 2
    loPolyNV G =
      loPolyNV (G.modify v ℓ ∅ ∅) -
        ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), Polynomial.C ((-1 : ℤ) ^ (r + 1)) *
          ∑ p ∈ (W.powerset ×ˢ (W.powersetCard b).powerset).filter
              (fun p ↦ p.1.card + p.2.card = r),
            loPolyNV (G.modify v ℓ p.1 p.2) +
        ∑ j ∈ Finset.Icc 1 (n - b), Polynomial.C ((-1 : ℤ) ^ (j + 1)) *
          ∑ W' ∈ W.powersetCard j, loPolyNV (G.modify v 0 W' ∅) := by
  intro n b ℓ W
  symm; refine eq_loPolyNV_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, loPolyNV_eval_natCast]
  exact (loCountNV_recurrence G v hb hbn k).symm

/-- `SimpleGraph` form of `thm:recurrence` (`loCount`). -/
theorem loCount_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hb : 2 ≤ bivalentNeighborCount G v) (hbn : 2 * bivalentNeighborCount G v ≤ G.degree v)
    (k : ℕ) :
    let n := G.degree v
    let b := bivalentNeighborCount G v
    let ℓ := n - 2 * b + 1
    let W := (G.neighborFinset v).filter fun w ↦ G.degree w ≠ 2
    let GNV := NVGraph.ofSimpleGraph G
    (loCount G k : ℤ) =
      (loCountNV (GNV.modify v ℓ ∅ ∅) k : ℤ) -
        ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), (-1 : ℤ) ^ (r + 1) *
          ∑ p ∈ (W.powerset ×ˢ (W.powersetCard b).powerset).filter
              (fun p ↦ p.1.card + p.2.card = r),
            (loCountNV (GNV.modify v ℓ p.1 p.2) k : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n - b), (-1 : ℤ) ^ (j + 1) *
          ∑ W' ∈ W.powersetCard j, (loCountNV (GNV.modify v 0 W' ∅) k : ℤ) := by
  simpa only [NVGraph.ofSimpleGraph_voting, loCountNV_ofSimpleGraph] using
    loCountNV_recurrence (NVGraph.ofSimpleGraph G) v hb hbn k

/-- Polynomial form of `thm:recurrence` for `SimpleGraph`. -/
theorem loPoly_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hb : 2 ≤ bivalentNeighborCount G v) (hbn : 2 * bivalentNeighborCount G v ≤ G.degree v) :
    let n := G.degree v
    let b := bivalentNeighborCount G v
    let ℓ := n - 2 * b + 1
    let W := (G.neighborFinset v).filter fun w ↦ G.degree w ≠ 2
    let GNV := NVGraph.ofSimpleGraph G
    loPoly G =
      loPolyNV (GNV.modify v ℓ ∅ ∅) -
        ∑ r ∈ Finset.Icc 1 (n - b + 2 ^ (n - b)), Polynomial.C ((-1 : ℤ) ^ (r + 1)) *
          ∑ p ∈ (W.powerset ×ˢ (W.powersetCard b).powerset).filter
              (fun p ↦ p.1.card + p.2.card = r),
            loPolyNV (GNV.modify v ℓ p.1 p.2) +
        ∑ j ∈ Finset.Icc 1 (n - b), Polynomial.C ((-1 : ℤ) ^ (j + 1)) *
          ∑ W' ∈ W.powersetCard j, loPolyNV (GNV.modify v 0 W' ∅) := by
  simpa only [NVGraph.ofSimpleGraph_voting, loPolyNV_ofSimpleGraph] using
    loPolyNV_recurrence (NVGraph.ofSimpleGraph G) v hb hbn

end BivalentRecurrence

section DegreeFourExamples

private lemma four_nbr_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c d : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) (hvd : G.Adj v d)
    {S : Finset V} (hS : S ⊆ {a, b, c, d}) : S ⊆ G.neighborFinset v := by
  intro w hw
  rcases mem_insert.mp (hS hw) with rfl | h1
  · exact (G.mem_neighborFinset _ _).mpr hva
  · rcases mem_insert.mp h1 with rfl | h2
    · exact (G.mem_neighborFinset _ _).mpr hvb
    · rcases mem_insert.mp h2 with rfl | h3
      · exact (G.mem_neighborFinset _ _).mpr hvc
      · rw [mem_singleton.mp h3]; exact (G.mem_neighborFinset _ _).mpr hvd

private lemma card_pair_sub_eq_base1_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    let Base1 := (loBaseSetNV G v 1 k).filter fun col ↦ col a = col v ∧ col b = col v
    let Ac := Base1.filter fun col ↦ col c = col v
    let Ad := Base1.filter fun col ↦ col d = col v
    let E := Base1.filter fun col ↦ col c = col d
    (loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) =
        (Base1.card : ℤ) - (E.card : ℤ) + ((Ac ∩ Ad).card : ℤ) ∧
      loCountNV (G.modify v 1 {a, b} ∅) k = Base1.card ∧
      loCountNV (G.modify v 1 {a, b, c} ∅) k = Ac.card ∧
      loCountNV (G.modify v 1 {a, b, d} ∅) k = Ad.card ∧
      loCountNV (G.modify v 1 {a, b} {{c, d}}) k = E.card ∧
      loCountNV (G.modify v 1 {a, b, c, d} ∅) k = (Ac ∩ Ad).card ∧
      loCountNV (G.modify v 1 {a, b, c} {{c, d}}) k = (Ac ∩ Ad).card ∧
      loCountNV (G.modify v 1 {a, b, d} {{c, d}}) k = (Ac ∩ Ad).card ∧
      loCountNV (G.modify v 1 {a, b, c, d} {{c, d}}) k = (Ac ∩ Ad).card ∧
      loCountNV (G.modify v 0 {a, b, c} ∅) k = Ac.card ∧
      loCountNV (G.modify v 0 {a, b, d} ∅) k = Ad.card ∧
      loCountNV (G.modify v 0 {a, b, c, d} ∅) k = (Ac ∩ Ad).card := by
  classical
  intro Base1 Ac Ad E
  have hS : ∀ {S : Finset V}, S ⊆ {a, b, c, d} → S ⊆ G.voting.neighborFinset v :=
    fun h ↦ four_nbr_sub hva hvb hvc hvd h
  have h2 : ({a, b} : Finset V) ⊆ {a, b, c, d} := by simp [Finset.subset_iff]
  have h3c : ({a, b, c} : Finset V) ⊆ {a, b, c, d} := by simp [Finset.subset_iff]
  have h3d : ({a, b, d} : Finset V) ⊆ {a, b, c, d} := by simp [Finset.subset_iff]
  have h4 : ({a, b, c, d} : Finset V) ⊆ {a, b, c, d} := Subset.rfl
  have hBase1 : loCountNV (G.modify v 1 {a, b} ∅) k = Base1.card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h2) ∅ k]
    congr 1; ext col; simp [Base1, and_assoc]
  have h1c : loCountNV (G.modify v 1 {a, b, c} ∅) k = Ac.card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h3c) ∅ k]
    congr 1; ext col; simp [Ac, Base1]; tauto
  have h1d : loCountNV (G.modify v 1 {a, b, d} ∅) k = Ad.card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h3d) ∅ k]
    congr 1; ext col; simp [Ad, Base1]; tauto
  have h1cd : loCountNV (G.modify v 1 {a, b} {{c, d}}) k = E.card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h2) {{c, d}} k]
    congr 1; ext col
    simp only [E, Base1, mem_filter]
    constructor
    · rintro ⟨hb1, hS', hT'⟩
      exact ⟨⟨hb1, hS' a (by simp), hS' b (by simp)⟩,
        hT' {c, d} (by simp) c (by simp) d (by simp)⟩
    · rintro ⟨⟨hb1, ha', hb'⟩, hcd'⟩
      refine ⟨hb1, fun w hw ↦ ?_, fun T hT x hx y hy ↦ ?_⟩
      · rcases mem_insert.mp hw with rfl | hw1
        · exact ha'
        · rw [mem_singleton.mp hw1]; exact hb'
      · rw [mem_singleton.mp hT] at hx hy
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · rfl
        · rw [mem_singleton.mp hy1]; exact hcd'
        · rw [mem_singleton.mp hx1]; exact hcd'.symm
        · rw [mem_singleton.mp hx1, mem_singleton.mp hy1]
  have h1abcd : loCountNV (G.modify v 1 {a, b, c, d} ∅) k = (Ac ∩ Ad).card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h4) ∅ k]
    congr 1; ext col; simp [Ac, Ad, Base1]; tauto
  have h1c_cd : loCountNV (G.modify v 1 {a, b, c} {{c, d}}) k = (Ac ∩ Ad).card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h3c) {{c, d}} k]
    congr 1; ext col
    simp only [Ac, Ad, Base1, mem_inter, mem_filter]
    constructor
    · rintro ⟨hb1, hS', hT'⟩
      have ha' := hS' a (by simp)
      have hb' := hS' b (by simp)
      have hc' := hS' c (by simp)
      have hcd' := hT' {c, d} (by simp) c (by simp) d (by simp)
      exact ⟨⟨⟨hb1, ha', hb'⟩, hc'⟩, ⟨⟨hb1, ha', hb'⟩, hcd'.symm.trans hc'⟩⟩
    · rintro ⟨⟨⟨hb1, ha', hb'⟩, hc'⟩, ⟨_, hd'⟩⟩
      refine ⟨hb1, fun w hw ↦ ?_, fun T hT x hx y hy ↦ ?_⟩
      · rcases mem_insert.mp hw with rfl | hw1
        · exact ha'
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact hb'
          · rw [mem_singleton.mp hw2]; exact hc'
      · rw [mem_singleton.mp hT] at hx hy
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · rfl
        · rw [mem_singleton.mp hy1]; exact hc'.trans hd'.symm
        · rw [mem_singleton.mp hx1]; exact hd'.trans hc'.symm
        · rw [mem_singleton.mp hx1, mem_singleton.mp hy1]
  have h1d_cd : loCountNV (G.modify v 1 {a, b, d} {{c, d}}) k = (Ac ∩ Ad).card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h3d) {{c, d}} k]
    congr 1; ext col
    simp only [Ac, Ad, Base1, mem_inter, mem_filter]
    constructor
    · rintro ⟨hb1, hS', hT'⟩
      have ha' := hS' a (by simp)
      have hb' := hS' b (by simp)
      have hd' := hS' d (by simp)
      have hcd' := hT' {c, d} (by simp) c (by simp) d (by simp)
      exact ⟨⟨⟨hb1, ha', hb'⟩, hcd'.trans hd'⟩, ⟨⟨hb1, ha', hb'⟩, hd'⟩⟩
    · rintro ⟨⟨⟨hb1, ha', hb'⟩, hc'⟩, ⟨_, hd'⟩⟩
      refine ⟨hb1, fun w hw ↦ ?_, fun T hT x hx y hy ↦ ?_⟩
      · rcases mem_insert.mp hw with rfl | hw1
        · exact ha'
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact hb'
          · rw [mem_singleton.mp hw2]; exact hd'
      · rw [mem_singleton.mp hT] at hx hy
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · rfl
        · rw [mem_singleton.mp hy1]; exact hc'.trans hd'.symm
        · rw [mem_singleton.mp hx1]; exact hd'.trans hc'.symm
        · rw [mem_singleton.mp hx1, mem_singleton.mp hy1]
  have h1abcd_cd : loCountNV (G.modify v 1 {a, b, c, d} {{c, d}}) k = (Ac ∩ Ad).card := by
    rw [loCountNV_modify_eq_card_filter 1 (hS h4) {{c, d}} k]
    congr 1; ext col
    simp only [Ac, Ad, Base1, mem_inter, mem_filter]
    constructor
    · rintro ⟨hb1, hS', _⟩
      exact ⟨⟨⟨hb1, hS' a (by simp), hS' b (by simp)⟩, hS' c (by simp)⟩,
        ⟨⟨hb1, hS' a (by simp), hS' b (by simp)⟩, hS' d (by simp)⟩⟩
    · rintro ⟨⟨⟨hb1, ha', hb'⟩, hc'⟩, ⟨_, hd'⟩⟩
      refine ⟨hb1, fun w hw ↦ ?_, fun T hT x hx y hy ↦ ?_⟩
      · rcases mem_insert.mp hw with rfl | hw1
        · exact ha'
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact hb'
          · rcases mem_insert.mp hw2 with rfl | hw3
            · exact hc'
            · rw [mem_singleton.mp hw3]; exact hd'
      · rw [mem_singleton.mp hT] at hx hy
        rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
        · rfl
        · rw [mem_singleton.mp hy1]; exact hc'.trans hd'.symm
        · rw [mem_singleton.mp hx1]; exact hd'.trans hc'.symm
        · rw [mem_singleton.mp hx1, mem_singleton.mp hy1]
  have hge3_lo : ∀ col : V → Fin k,
      3 ≤ colorCount G.voting col v (col v) →
      0 < colorCount G.voting col v (col v) ∧
        ∀ γ ≠ col v, colorCount G.voting col v γ < colorCount G.voting col v (col v) :=
    fun col h3 ↦ ⟨by omega, fun γ hγ ↦ by
      have hsum := colorCount_add_colorCount_ne_le_degree G.voting col v hγ
      rw [hdeg] at hsum; omega⟩
  have h3ge_c : ∀ {col : V → Fin k}, col a = col v → col b = col v → col c = col v →
      3 ≤ colorCount G.voting col v (col v) := fun ha' hb' hc' ↦ by
    rw [colorCount_def, show (3 : ℕ) = ({a, b, c} : Finset V).card from by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]]
    exact Finset.card_le_card fun w hw ↦ by
      simp only [mem_filter, G.voting.mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw1
      · exact ⟨hva, ha'⟩
      · rcases mem_insert.mp hw1 with rfl | hw2
        · exact ⟨hvb, hb'⟩
        · rw [mem_singleton.mp hw2]; exact ⟨hvc, hc'⟩
  have h3ge_d : ∀ {col : V → Fin k}, col a = col v → col b = col v → col d = col v →
      3 ≤ colorCount G.voting col v (col v) := fun ha' hb' hd' ↦ by
    rw [colorCount_def, show (3 : ℕ) = ({a, b, d} : Finset V).card from by
      rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]]
    exact Finset.card_le_card fun w hw ↦ by
      simp only [mem_filter, G.voting.mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw1
      · exact ⟨hva, ha'⟩
      · rcases mem_insert.mp hw1 with rfl | hw2
        · exact ⟨hvb, hb'⟩
        · rw [mem_singleton.mp hw2]; exact ⟨hvd, hd'⟩
  have h0c : loCountNV (G.modify v 0 {a, b, c} ∅) k = Ac.card := by
    rw [loCountNV_modify_eq_card_filter 0 (hS h3c) ∅ k]
    congr 1; ext col
    simp only [Ac, Base1, mem_filter, mem_loBaseSetNV, isLocallyOptimalWithLeaves_iff,
      add_zero, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, notMem_empty,
      false_implies, implies_true, and_true]
    constructor
    · rintro ⟨⟨hx, hv, hnv⟩, ha', hb', hc'⟩
      exact ⟨⟨⟨hx, ⟨by omega, fun γ hγ ↦ by have := hv.2 γ hγ; omega⟩, hnv⟩, ha', hb'⟩, hc'⟩
    · rintro ⟨⟨⟨hx, _, hnv⟩, ha', hb'⟩, hc'⟩
      exact ⟨⟨hx, hge3_lo col (h3ge_c ha' hb' hc'), hnv⟩, ha', hb', hc'⟩
  have h0d : loCountNV (G.modify v 0 {a, b, d} ∅) k = Ad.card := by
    rw [loCountNV_modify_eq_card_filter 0 (hS h3d) ∅ k]
    congr 1; ext col
    simp only [Ad, Base1, mem_filter, mem_loBaseSetNV, isLocallyOptimalWithLeaves_iff,
      add_zero, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, notMem_empty,
      false_implies, implies_true, and_true]
    constructor
    · rintro ⟨⟨hx, hv, hnv⟩, ha', hb', hd'⟩
      exact ⟨⟨⟨hx, ⟨by omega, fun γ hγ ↦ by have := hv.2 γ hγ; omega⟩, hnv⟩, ha', hb'⟩, hd'⟩
    · rintro ⟨⟨⟨hx, _, hnv⟩, ha', hb'⟩, hd'⟩
      exact ⟨⟨hx, hge3_lo col (h3ge_d ha' hb' hd'), hnv⟩, ha', hb', hd'⟩
  have h0abcd : loCountNV (G.modify v 0 {a, b, c, d} ∅) k = (Ac ∩ Ad).card := by
    rw [loCountNV_modify_eq_card_filter 0 (hS h4) ∅ k]
    congr 1; ext col
    simp only [Ac, Ad, Base1, mem_inter, mem_filter, mem_loBaseSetNV,
      isLocallyOptimalWithLeaves_iff, add_zero, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, notMem_empty, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨⟨hx, hv, hnv⟩, ha', hb', hc', hd'⟩
      have h1 : 0 < colorCount G.voting col v (col v) + 1 ∧
          ∀ γ ≠ col v, colorCount G.voting col v γ < colorCount G.voting col v (col v) + 1 :=
        ⟨by omega, fun γ hγ ↦ by have := hv.2 γ hγ; omega⟩
      exact ⟨⟨⟨⟨hx, h1, hnv⟩, ha', hb'⟩, hc'⟩, ⟨⟨⟨hx, h1, hnv⟩, ha', hb'⟩, hd'⟩⟩
    · rintro ⟨⟨⟨⟨hx, _, hnv⟩, ha', hb'⟩, hc'⟩, ⟨_, hd'⟩⟩
      exact ⟨⟨hx, hge3_lo col (h3ge_c ha' hb' hc'), hnv⟩, ha', hb', hc', hd'⟩
  have hnbr4 : G.voting.neighborFinset v = {a, b, c, d} := by
    refine (Finset.eq_of_subset_of_card_le (hS Subset.rfl) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd, G.voting.card_neighborFinset_eq_degree, hdeg]
  have h0ab_set : ((loBaseSetNV G v 0 k).filter fun col ↦
      (∀ w ∈ ({a, b} : Finset V), col w = col v) ∧
        (∀ T ∈ (∅ : Finset (Finset V)), ∀ x ∈ T, ∀ y ∈ T, col x = col y)) =
      Base1 \ (E \ (Ac ∩ Ad)) := by
    ext col
    simp only [Base1, E, Ac, Ad, mem_sdiff, mem_inter, mem_filter, mem_loBaseSetNV,
      isLocallyOptimalWithLeaves_iff, add_zero, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, notMem_empty, false_implies, implies_true, and_true]
    constructor
    · rintro ⟨⟨hx, hv, hnv⟩, ha', hb'⟩
      have h1 : (0 < colorCount G.voting col v (col v) + 1 ∧
          ∀ γ ≠ col v, colorCount G.voting col v γ < colorCount G.voting col v (col v) + 1) :=
        ⟨by omega, fun γ hγ ↦ by have := hv.2 γ hγ; omega⟩
      refine ⟨⟨⟨hx, h1, hnv⟩, ha', hb'⟩, fun ⟨⟨_, hcd'⟩, hnot⟩ ↦ ?_⟩
      have hcv_ne : col c ≠ col v := fun hcc ↦ hnot ⟨⟨⟨⟨hx, h1, hnv⟩, ha', hb'⟩, hcc⟩,
        ⟨⟨⟨hx, h1, hnv⟩, ha', hb'⟩, hcd'.symm.trans hcc⟩⟩
      have h2v : 2 ≤ colorCount G.voting col v (col v) := by
        rw [colorCount_def,
          show (2 : ℕ) = ({a, b} : Finset V).card from (Finset.card_pair hab).symm]
        exact Finset.card_le_card fun w hw ↦ by
          simp only [mem_filter, G.voting.mem_neighborFinset]
          rcases mem_insert.mp hw with rfl | hw1
          · exact ⟨hva, ha'⟩
          · rw [mem_singleton.mp hw1]; exact ⟨hvb, hb'⟩
      have h2c : 2 ≤ colorCount G.voting col v (col c) := by
        rw [colorCount_def,
          show (2 : ℕ) = ({c, d} : Finset V).card from (Finset.card_pair hcd).symm]
        exact Finset.card_le_card fun w hw ↦ by
          simp only [mem_filter, G.voting.mem_neighborFinset]
          rcases mem_insert.mp hw with rfl | hw1
          · exact ⟨hvc, rfl⟩
          · rw [mem_singleton.mp hw1]; exact ⟨hvd, hcd'.symm⟩
      have hsum := colorCount_add_colorCount_ne_le_degree G.voting col v hcv_ne
      rw [hdeg] at hsum
      have hlt := hv.2 (col c) hcv_ne
      omega
    · rintro ⟨⟨⟨hx, h1_lo, hnv⟩, ha', hb'⟩, hnot⟩
      have h2v : 2 ≤ colorCount G.voting col v (col v) := by
        rw [colorCount_def,
          show (2 : ℕ) = ({a, b} : Finset V).card from (Finset.card_pair hab).symm]
        exact Finset.card_le_card fun w hw ↦ by
          simp only [mem_filter, G.voting.mem_neighborFinset]
          rcases mem_insert.mp hw with rfl | hw1
          · exact ⟨hva, ha'⟩
          · rw [mem_singleton.mp hw1]; exact ⟨hvb, hb'⟩
      refine ⟨⟨hx, ⟨by omega, fun γ hγ ↦ ?_⟩, hnv⟩, ha', hb'⟩
      have hsub_pair : ((G.voting.neighborFinset v).filter fun w ↦ col w = γ) ⊆ {c, d} := by
        intro w hw; rw [mem_filter, hnbr4] at hw
        rcases mem_insert.mp hw.1 with rfl | hw1
        · exact absurd (hw.2.symm.trans ha') hγ
        · rcases mem_insert.mp hw1 with rfl | hw2
          · exact absurd (hw.2.symm.trans hb') hγ
          · exact hw2
      have hlt2 : colorCount G.voting col v γ < 2 := by
        rw [colorCount_def]
        by_contra hge; push Not at hge
        have hcard_eq : ({c, d} : Finset V).card ≤
            ((G.voting.neighborFinset v).filter fun w ↦ col w = γ).card := by
          rw [Finset.card_pair hcd]; exact hge
        have heq := Finset.eq_of_subset_of_card_le hsub_pair hcard_eq
        have hc_mem : c ∈ (G.voting.neighborFinset v).filter fun w ↦ col w = γ := by
          rw [heq]; exact mem_insert_self c {d}
        have hd_mem : d ∈ (G.voting.neighborFinset v).filter fun w ↦ col w = γ := by
          rw [heq]; exact mem_insert.mpr (Or.inr (mem_singleton_self d))
        have hcγ : col c = γ := (mem_filter.mp hc_mem).2
        have hdγ : col d = γ := (mem_filter.mp hd_mem).2
        have hcc : col c = col v := by
          by_contra hne
          exact hnot ⟨⟨⟨⟨hx, h1_lo, hnv⟩, ha', hb'⟩, hcγ.trans hdγ.symm⟩, fun h ↦ hne h.1.2⟩
        exact hγ (hcγ.symm.trans hcc)
      omega
  have h0ab : (loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) =
      (Base1.card : ℤ) - (E.card : ℤ) + ((Ac ∩ Ad).card : ℤ) := by
    rw [loCountNV_modify_eq_card_filter 0 (hS h2) ∅ k, h0ab_set]
    have hE_sub : E ⊆ Base1 := Finset.filter_subset _ _
    have hI_sub : Ac ∩ Ad ⊆ E := fun col hcol ↦ by
      rw [mem_inter] at hcol
      have h1 := mem_filter.mp hcol.1
      have h2' := mem_filter.mp hcol.2
      exact mem_filter.mpr ⟨h1.1, h1.2.trans h2'.2.symm⟩
    have hEdiff_sub : E \ (Ac ∩ Ad) ⊆ Base1 := (Finset.sdiff_subset).trans hE_sub
    rw [Finset.card_sdiff_of_subset hEdiff_sub, Finset.card_sdiff_of_subset hI_sub]
    have hle1 : (Ac ∩ Ad).card ≤ E.card := Finset.card_le_card hI_sub
    have hle2 : E.card ≤ Base1.card := Finset.card_le_card hE_sub
    omega
  exact ⟨h0ab, hBase1, h1c, h1d, h1cd, h1abcd, h1c_cd, h1d_cd, h1abcd_cd, h0c, h0d, h0abcd⟩

/-- Expanded 10-term degree-four step-two formula (`ex:degree-four-step-two`,
`main.tex:391-396`) for `NVGraph`. -/
theorem loCountNV_ex_degree_four_step_two_expanded {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) =
      (loCountNV (G.modify v 1 {a, b} ∅) k : ℤ) -
        ((loCountNV (G.modify v 1 {a, b, c} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, d} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b} {{c, d}}) k : ℤ)) +
        ((loCountNV (G.modify v 1 {a, b, c, d} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, c} {{c, d}}) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, d} {{c, d}}) k : ℤ)) -
        (loCountNV (G.modify v 1 {a, b, c, d} {{c, d}}) k : ℤ) +
        ((loCountNV (G.modify v 0 {a, b, c} ∅) k : ℤ) +
         (loCountNV (G.modify v 0 {a, b, d} ∅) k : ℤ)) -
        (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  have h := card_pair_sub_eq_base1_filter hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k
  dsimp only at h
  rcases h with ⟨h0ab, h1, h1c, h1d, h1cd, h1abcd, h1c_cd, h1d_cd, h1abcd_cd, h0c, h0d, h0abcd⟩
  rw [h0ab, h1, h1c, h1d, h1cd, h1abcd, h1c_cd, h1d_cd, h1abcd_cd, h0c, h0d, h0abcd]
  ring

/-- Simplified 3-term degree-four step-two identity (`ex:degree-four-step-two`, `main.tex:400`)
for `NVGraph`: `LO_k(G_{ab}) = LO_k(G^1_{ab}) - LO_k(G^1_{ab|cd}) + LO_k(G_{abcd})`. -/
theorem loCountNV_ex_degree_four_step_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) =
      (loCountNV (G.modify v 1 {a, b} ∅) k : ℤ) -
        (loCountNV (G.modify v 1 {a, b} {{c, d}}) k : ℤ) +
        (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  have h := card_pair_sub_eq_base1_filter hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k
  dsimp only at h
  rcases h with ⟨h0ab, h1, _, _, h1cd, _, _, _, _, _, _, h0abcd⟩
  rw [h0ab, h1, h1cd, h0abcd]

/-- Polynomial form of the simplified step-two degree-four reduction (`ex:degree-four-step-two`).
-/
theorem loPolyNV_ex_degree_four_step_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    loPolyNV (G.modify v 0 {a, b} ∅) =
      loPolyNV (G.modify v 1 {a, b} ∅) - loPolyNV (G.modify v 1 {a, b} {{c, d}}) +
        loPolyNV (G.modify v 0 {a, b, c, d} ∅) := by
  symm; refine eq_loPolyNV_of_eval_eq (G.modify v 0 {a, b} ∅) fun k ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, loPolyNV_eval_natCast]
  exact (loCountNV_ex_degree_four_step_two G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k).symm

private lemma mem_filter_lo {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    {s : Finset (W → Fin k)} {S : Finset W} {v : W} {𝒯 : Finset (Finset W)} {c : W → Fin k}
    (hc : c ∈ s.filter fun c ↦
      (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c x = c y)) :
    c ∈ s ∧ (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c x = c y) :=
  Finset.mem_filter.mp hc

private lemma mem_filter_lo_mpr {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    {s : Finset (W → Fin k)} {S : Finset W} {v : W} {𝒯 : Finset (Finset W)} {c : W → Fin k}
    (hc : c ∈ s ∧ (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c x = c y)) :
    c ∈ s.filter fun c ↦
      (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c x = c y) :=
  Finset.mem_filter.mpr hc

private lemma loCountNV_modify_pair_modify {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ℓ' : ℕ) {S' : Finset V} (hS' : S' ⊆ {c, d})
    (𝒯' : Finset (Finset V)) (k : ℕ) :
    loCountNV ((G.modify v 0 {a, b} ∅).modify (.inl v) ℓ'
        (S'.image Sum.inl) (𝒯'.image (Finset.image Sum.inl))) k =
      loCountNV (G.modify v ℓ' ({a, b} ∪ S') 𝒯') k := by
  let G' := G.modify v 0 {a, b} ∅
  have hab_sub : ({a, b} : Finset V) ⊆ G.voting.neighborFinset v :=
    four_nbr_sub hva hvb hvc hvd (by simp [Finset.subset_iff])
  have hS_sub : {a, b} ∪ S' ⊆ G.voting.neighborFinset v :=
    Finset.union_subset hab_sub (four_nbr_sub hva hvb hvc hvd
      (hS'.trans (by simp [Finset.subset_iff])))
  have hS'_sub : S'.image Sum.inl ⊆ G'.voting.neighborFinset (.inl v) := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    have hnot : x ∉ ({a, b} : Finset V) := by
      rcases mem_insert.mp (hS' hx) with rfl | hx2
      · simp [hac.symm, hbc.symm]
      · rw [mem_singleton.mp hx2]; simp [had.symm, hbd.symm]
    have hvx : G.voting.Adj v x := by
      rcases mem_insert.mp (hS' hx) with rfl | hx2
      · exact hvc
      · rw [mem_singleton.mp hx2]; exact hvd
    rw [G'.voting.mem_neighborFinset]
    exact (NVGraph.modify_voting_adj_inl_inl G v 0 {a, b} ∅ v x).mpr
      ⟨hvx, fun h ↦ h.elim (fun h1 ↦ hnot h1.2) (fun h2 ↦ hvx.ne.symm h2.1)⟩
  rw [loCountNV_modify_eq_card_filter ℓ' hS'_sub _ k,
    loCountNV_modify_eq_card_filter ℓ' hS_sub 𝒯' k]
  refine Finset.card_bij (fun col' _ ↦ col' ∘ Sum.inl) ?_ ?_ ?_
  · intro col' hcol'
    have hcol'_f := mem_filter_lo hcol'
    have hbase' := mem_loBaseSetNV.mp hcol'_f.1
    have hS_ab : ∀ w : ↥({a, b} : Finset V),
        col' (.inr (.inl w)) = col' (.inl v) ∧ col' (.inl w.1) = col' (.inl v) := fun w ↦ by
      have hdeg_w : G'.voting.degree (.inr (.inl w)) = 2 :=
        modify_voting_degree_inr_inl G 0 hab_sub ∅ w
      have h1 : col' (.inr (.inl w)) = col' (.inl v) :=
        bivalent_adj_color_eq_at hbase' hdeg_w (by simp [G'])
      have hne_wv : (Sum.inr (Sum.inl w) : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0) ≠ .inl v := by simp
      have hlo_w := ((isLocallyOptimalWithLeaves_iff G' (.inl v) ℓ' col').mp hbase').1
        (.inr (.inl w)) hne_wv
      have h2 : col' (.inl w.1) = col' (.inr (.inl w)) := by
        by_contra hne
        have hcv : 1 ≤ colorCount G'.voting col' (.inr (.inl w)) (col' (.inl w.1)) := by
          rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
          exact ⟨.inl w.1,
            mem_filter.mpr ⟨(G'.voting.mem_neighborFinset _ _).mpr (by simp [G']), rfl⟩⟩
        have hlt := hlo_w.2 (col' (.inl w.1)) hne
        have hsum := colorCount_add_colorCount_ne_le_degree G'.voting col' (.inr (.inl w)) hne
        rw [hdeg_w] at hsum; omega
      exact ⟨h1, h2.trans h1⟩
    have hL_empty : ∀ i : Fin 0, col' (.inr (.inr i)) = col' (.inl v) := fun i ↦ i.elim0
    have hcc_v : ∀ γ : Fin k,
        colorCount G'.voting col' (.inl v) γ =
          colorCount G.voting (col' ∘ .inl) v γ + if γ = col' (.inl v) then 0 else 0 :=
      fun γ ↦ colorCount_modify_inl_v G 0 hab_sub ∅ hS_ab hL_empty γ
    have hcc_ne : ∀ {x : V}, x ≠ v → ∀ γ : Fin k,
        colorCount G'.voting col' (.inl x) γ = colorCount G.voting (col' ∘ .inl) x γ :=
      fun hx γ ↦ colorCount_modify_inl_ne G 0 hab_sub ∅ (fun w ↦ (hS_ab w).1) hx γ
    have hbase : IsLocallyOptimalWithLeaves G v ℓ' (col' ∘ Sum.inl) := by
      rw [isLocallyOptimalWithLeaves_iff]
      refine ⟨fun x hx ↦ ?_, ?_, fun x y hxy ↦ ?_⟩
      · have hx' := ((isLocallyOptimalWithLeaves_iff G' (.inl v) ℓ' col').mp hbase').1
          (.inl x) (by simp [hx])
        simpa only [hcc_ne hx, Function.comp_apply] using hx'
      · have hv' := ((isLocallyOptimalWithLeaves_iff G' (.inl v) ℓ' col').mp hbase').2.1
        simpa only [hcc_v, ite_self, add_zero, Function.comp_apply] using hv'
      · exact ((isLocallyOptimalWithLeaves_iff G' (.inl v) ℓ' col').mp hbase').2.2
          (.inl x) (.inl y) (by simp [G', hxy])
    refine (@Finset.mem_filter _ _ _ _ _).mpr
      ⟨mem_loBaseSetNV.mpr hbase, fun w hw ↦ ?_, fun T hT x hx y hy ↦ ?_⟩
    · rcases mem_union.mp hw with hwab | hwS'
      · rcases mem_insert.mp hwab with ha | hwab1
        · rw [ha]; exact (hS_ab ⟨a, by simp⟩).2
        · rw [mem_singleton.mp hwab1]; exact (hS_ab ⟨b, by simp⟩).2
      · exact hcol'_f.2.1 (.inl w) (mem_image.mpr ⟨w, hwS', rfl⟩)
    · exact hcol'_f.2.2 (T.image Sum.inl) (mem_image.mpr ⟨T, hT, rfl⟩)
        (.inl x) (mem_image.mpr ⟨x, hx, rfl⟩) (.inl y) (mem_image.mpr ⟨y, hy, rfl⟩)
  · intro col₁ hcol₁ col₂ hcol₂ heq
    have h1_base := mem_loBaseSetNV.mp (mem_filter_lo hcol₁).1
    have h2_base := mem_loBaseSetNV.mp (mem_filter_lo hcol₂).1
    have h1 : ∀ w : ↥({a, b} : Finset V), col₁ (.inr (.inl w)) = col₁ (.inl v) := fun w ↦
      bivalent_adj_color_eq_at h1_base (modify_voting_degree_inr_inl G 0 hab_sub ∅ w) (by simp [G'])
    have h2 : ∀ w : ↥({a, b} : Finset V), col₂ (.inr (.inl w)) = col₂ (.inl v) := fun w ↦
      bivalent_adj_color_eq_at h2_base (modify_voting_degree_inr_inl G 0 hab_sub ∅ w) (by simp [G'])
    ext z; rcases z with x | (w | i)
    · exact congrArg Fin.val (congrFun heq x)
    · exact congrArg Fin.val ((h1 w).trans ((congrFun heq v).trans (h2 w).symm))
    · exact i.elim0
  · intro col hcol
    have hcol_f := mem_filter_lo hcol
    have hcol_base := mem_loBaseSetNV.mp hcol_f.1
    let col' : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0 → Fin k :=
      Sum.elim col (Sum.elim (fun _ ↦ col v) (fun i ↦ i.elim0))
    have hS_ab : ∀ w : ↥({a, b} : Finset V),
        col' (.inr (.inl w)) = col' (.inl v) ∧ col' (.inl w.1) = col' (.inl v) := fun w ↦
      ⟨rfl, hcol_f.2.1 w.1 (mem_union.mpr (Or.inl w.2))⟩
    have hL_empty : ∀ i : Fin 0, col' (.inr (.inr i)) = col' (.inl v) := fun i ↦ i.elim0
    have hcc_v : ∀ γ : Fin k,
        colorCount G'.voting col' (.inl v) γ =
          colorCount G.voting (col' ∘ .inl) v γ + if γ = col' (.inl v) then 0 else 0 :=
      fun γ ↦ colorCount_modify_inl_v G 0 hab_sub ∅ hS_ab hL_empty γ
    have hcc_ne : ∀ {x : V}, x ≠ v → ∀ γ : Fin k,
        colorCount G'.voting col' (.inl x) γ = colorCount G.voting (col' ∘ .inl) x γ :=
      fun hx γ ↦ colorCount_modify_inl_ne G 0 hab_sub ∅ (fun w ↦ (hS_ab w).1) hx γ
    have hbase' : IsLocallyOptimalWithLeaves G' (.inl v) ℓ' col' := by
      rw [isLocallyOptimalWithLeaves_iff]
      have hcol_b := (isLocallyOptimalWithLeaves_iff G v ℓ' col).mp hcol_base
      refine ⟨fun z hz ↦ ?_, ?_, fun z₁ z₂ hz ↦ ?_⟩
      · rcases z with x | (w | i)
        · have hxv : x ≠ v := fun h ↦ hz (h ▸ rfl)
          have hcomp : col' ∘ Sum.inl = col := rfl
          have hx_eq : col' (.inl x) = col x := rfl
          simpa only [hcc_ne hxv, hcomp, hx_eq] using hcol_b.1 x hxv
        · refine lo_at_of_const_nbrs _ (by rw [modify_voting_neighborFinset_inr_inl]; simp)
            fun u hu ↦ ?_
          rw [modify_voting_neighborFinset_inr_inl, mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact (hS_ab w).1.symm
          · exact (hS_ab w).2.trans (hS_ab w).1.symm
        · exact i.elim0
      · have hcomp : col' ∘ Sum.inl = col := rfl
        have hv_eq : col' (.inl v) = col v := rfl
        have hv' : ∀ γ : Fin k, colorCount G'.voting col' (.inl v) γ =
            colorCount G.voting col v γ + if γ = col v then 0 else 0 := by
          intro γ; rw [hcc_v γ, hcomp]; rfl
        simpa only [hv', ite_self, add_zero, hv_eq] using hcol_b.2.1
      · rcases z₁ with x | _ <;> rcases z₂ with y | _
        · rw [NVGraph.modify_nonVoting_adj_inl_inl] at hz
          rcases hz with hxy | ⟨_, _, hT, _⟩
          · exact hcol_b.2.2 x y hxy
          · exact absurd hT (notMem_empty _)
        all_goals simp [G'] at hz
    refine ⟨col', mem_filter_lo_mpr ⟨mem_loBaseSetNV.mpr hbase', fun w hw ↦ ?_,
        fun T' hT' x hx y hy ↦ ?_⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact hcol_f.2.1 x (mem_union.mpr (Or.inr hx))
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hy
      exact hcol_f.2.2 T hT x₀ hx₀ y₀ hy₀

/-- Specialization of `thm:recurrence` (`loCountNV_recurrence`) to `G_{ab} = G.modify v 0 {a, b} ∅`
when `c` and `d` are non-bivalent neighbors of `v` (`ex:degree-four-step-two`, `main.tex:389-396`).
-/
theorem loCountNV_ex_degree_four_step_two_of_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hc2 : G.voting.degree c ≠ 2) (hd2 : G.voting.degree d ≠ 2) (k : ℕ) :
    (loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) =
      (loCountNV (G.modify v 1 {a, b} ∅) k : ℤ) -
        ((loCountNV (G.modify v 1 {a, b, c} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, d} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b} {{c, d}}) k : ℤ)) +
        ((loCountNV (G.modify v 1 {a, b, c, d} ∅) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, c} {{c, d}}) k : ℤ) +
         (loCountNV (G.modify v 1 {a, b, d} {{c, d}}) k : ℤ)) -
        (loCountNV (G.modify v 1 {a, b, c, d} {{c, d}}) k : ℤ) +
        ((loCountNV (G.modify v 0 {a, b, c} ∅) k : ℤ) +
         (loCountNV (G.modify v 0 {a, b, d} ∅) k : ℤ)) -
        (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  classical
  let G' := G.modify v 0 {a, b} ∅
  have hab_sub : ({a, b} : Finset V) ⊆ G.voting.neighborFinset v :=
    four_nbr_sub hva hvb hvc hvd (by simp [Finset.subset_iff])
  have hdeg' : G'.voting.degree (.inl v) = 4 := by
    simpa [G'] using (modify_voting_degree_inl_v G 0 hab_sub ∅).trans (by rw [hdeg])
  have haS : a ∈ ({a, b} : Finset V) := by simp
  have hbS : b ∈ ({a, b} : Finset V) := by simp
  let a' : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0 := .inr (.inl ⟨a, haS⟩)
  let b' : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0 := .inr (.inl ⟨b, hbS⟩)
  let c' : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0 := .inl c
  let d' : V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0 := .inl d
  have hnbr_G : G.voting.neighborFinset v = {a, b, c, d} := by
    refine (Finset.eq_of_subset_of_card_le
      (four_nbr_sub hva hvb hvc hvd Subset.rfl) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd, G.voting.card_neighborFinset_eq_degree, hdeg]
  have hnbr' : G'.voting.neighborFinset (.inl v) = {a', b', c', d'} := by
    ext z; rw [G'.voting.mem_neighborFinset]
    rcases z with y | (w | i)
    · simp only [G', NVGraph.modify_voting_adj_inl_inl, mem_insert, mem_singleton, reduceCtorEq]
      constructor
      · rintro ⟨hvy, hnot⟩
        have hy : y ∈ ({a, b, c, d} : Finset V) :=
          hnbr_G ▸ (G.voting.mem_neighborFinset v y).mpr hvy
        rcases mem_insert.mp hy with rfl | hy1
        · exact absurd (Or.inl ⟨trivial, Or.inl rfl⟩) hnot
        · rcases mem_insert.mp hy1 with rfl | hy2
          · exact absurd (Or.inl ⟨trivial, Or.inr rfl⟩) hnot
          · rcases mem_insert.mp hy2 with rfl | hy3
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inl (mem_singleton.mp hy3))))
      · rintro (h | h | h | h)
        · exact False.elim h
        · exact False.elim h
        · rcases Sum.inl.inj h with rfl
          refine ⟨hvc, fun h' ↦ ?_⟩
          rcases h' with ⟨_, hmem⟩ | ⟨hcv, _⟩
          · rcases hmem with rfl | rfl
            · exact hac.symm rfl
            · exact hbc.symm rfl
          · exact hvc.ne.symm hcv
        · rcases Sum.inl.inj h with rfl
          refine ⟨hvd, fun h' ↦ ?_⟩
          rcases h' with ⟨_, hmem⟩ | ⟨hdv, _⟩
          · rcases hmem with rfl | rfl
            · exact had.symm rfl
            · exact hbd.symm rfl
          · exact hvd.ne.symm hdv
    · refine ⟨fun _ ↦ ?_, fun _ ↦ by simp [G']⟩
      rcases mem_insert.mp w.2 with hw | hw
      · exact mem_insert.mpr (Or.inl (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hw)))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
          (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (mem_singleton.mp hw))))))
    · exact i.elim0
  have ha'b' : a' ≠ b' := by simp [a', b', hab]
  have ha'c' : a' ≠ c' := by simp [a', c']
  have ha'd' : a' ≠ d' := by simp [a', d']
  have hb'c' : b' ≠ c' := by simp [b', c']
  have hb'd' : b' ≠ d' := by simp [b', d']
  have hc'd' : c' ≠ d' := by simp [c', d', hcd]
  have hda' : G'.voting.degree a' = 2 := modify_voting_degree_inr_inl G 0 hab_sub ∅ ⟨a, haS⟩
  have hdb' : G'.voting.degree b' = 2 := modify_voting_degree_inr_inl G 0 hab_sub ∅ ⟨b, hbS⟩
  have hdc' : G'.voting.degree c' ≠ 2 := by
    rw [modify_voting_degree_inl_ne G 0 hab_sub ∅ hvc.ne.symm]; exact hc2
  have hdd' : G'.voting.degree d' ≠ 2 := by
    rw [modify_voting_degree_inl_ne G 0 hab_sub ∅ hvd.ne.symm]; exact hd2
  have hW_eq : (G'.voting.neighborFinset (.inl v)).filter (fun w ↦ G'.voting.degree w ≠ 2) =
      {c', d'} := by
    rw [hnbr']; ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
      · exact absurd hda' hw
      · exact absurd hdb' hw
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hdc'⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hdd'⟩
  have hb_eq : bivalentNeighborCount G'.voting (.inl v) = 2 := by
    rw [bivalentNeighborCount_def, hnbr']
    have hflt : ({a', b', c', d'} : Finset _).filter (fun w ↦ G'.voting.degree w = 2) =
        {a', b'} := by
      ext w; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hw hdc'
        · exact absurd hw hdd'
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hda'⟩
        · exact ⟨Or.inr (Or.inl rfl), hdb'⟩
    rw [hflt, Finset.card_pair ha'b']
  have hrec := loCountNV_recurrence G' (.inl v) hb_eq.ge (by rw [hdeg', hb_eq]) k
  dsimp only at hrec
  rw [hdeg', hb_eq, hW_eq] at hrec
  simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceAdd] at hrec
  have hP2 : ({c', d'} : Finset _).powersetCard 2 = {{c', d'}} := by
    rw [← Finset.card_pair hc'd', Finset.powersetCard_self]
  have hP1 : ({c', d'} : Finset _).powersetCard 1 = {{c'}, {d'}} := by
    rw [Finset.powersetCard_one]; ext s
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_insert, mem_singleton]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> [left; right] <;> rfl,
      by rintro (rfl | rfl) <;> [exact ⟨c', Or.inl rfl, rfl⟩; exact ⟨d', Or.inr rfl, rfl⟩]⟩
  let P0 := ({c', d'} : Finset _).powerset ×ˢ ({{c', d'}} : Finset (Finset _)).powerset
  have hsum_r : ∑ r ∈ Finset.Icc 1 6, (-1 : ℤ) ^ (r + 1) *
      ∑ p ∈ P0.filter (fun p ↦ p.1.card + p.2.card = r),
        (loCountNV (G'.modify (.inl v) 1 p.1 p.2) k : ℤ) =
      ∑ p ∈ P0.erase (∅, ∅), (-1 : ℤ) ^ (p.1.card + p.2.card + 1) *
        (loCountNV (G'.modify (.inl v) 1 p.1 p.2) k : ℤ) := by
    have hmaps : ∀ p ∈ P0.erase (∅, ∅), p.1.card + p.2.card ∈ Finset.Icc 1 6 := fun p hp ↦ by
      rw [mem_erase, mem_product, mem_powerset, mem_powerset] at hp
      have h1 : p.1.card ≤ 2 :=
        (Finset.card_le_card hp.2.1).trans_eq (Finset.card_pair hc'd')
      have h2 : p.2.card ≤ 1 :=
        (Finset.card_le_card hp.2.2).trans_eq (Finset.card_singleton _)
      have hpos : 1 ≤ p.1.card + p.2.card := by
        by_contra h0; push Not at h0
        have h10 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have h20 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
        exact hp.1 (Prod.ext h10 h20)
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hfilt : (P0.erase (∅, ∅)).filter (fun p ↦ p.1.card + p.2.card = r) =
        P0.filter (fun p ↦ p.1.card + p.2.card = r) := by
      ext p; simp only [mem_filter, mem_erase]
      refine ⟨fun ⟨⟨_, hp⟩, heq⟩ ↦ ⟨hp, heq⟩, fun ⟨hp, heq⟩ ↦ ⟨⟨fun h ↦ ?_, hp⟩, heq⟩⟩
      rw [h] at heq; simp at heq; omega
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(mem_filter.mp hp).2]
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hsum_pair : ∀ (f : Finset _ → ℤ),
      ∑ S ∈ ({{c'}, {d'}} : Finset (Finset _)), f S = f {c'} + f {d'} := fun f ↦ by
    have hne : ({c'} : Finset _) ∉ ({{d'}} : Finset (Finset _)) := by
      simp only [mem_singleton, Finset.singleton_inj]; exact hc'd'
    rw [Finset.sum_insert hne, Finset.sum_singleton]
  rw [hP2] at hrec
  rw [hsum_r, hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, hP1, hP2, hsum_pair,
    Finset.sum_singleton] at hrec
  have hP0_pow1 : ({c', d'} : Finset _).powerset = {∅, {c'}, {d'}, {c', d'}} := by
    ext S; rw [mem_powerset, Finset.subset_iff]; simp only [mem_insert, mem_singleton]
    constructor
    · intro hS
      by_cases hc : c' ∈ S <;> by_cases hd : d' ∈ S
      · right; right; right; ext x
        refine ⟨fun hx ↦ mem_insert.mpr ((hS hx).imp id mem_singleton.mpr), fun hx ↦ ?_⟩
        rcases mem_insert.mp hx with rfl | hxd
        · exact hc
        · rw [mem_singleton.mp hxd]; exact hd
      · right; left; ext x
        exact ⟨fun hx ↦ mem_singleton.mpr ((hS hx).resolve_right (fun h ↦ hd (h ▸ hx))),
          fun hx ↦ mem_singleton.mp hx ▸ hc⟩
      · right; right; left; ext x
        exact ⟨fun hx ↦ mem_singleton.mpr ((hS hx).resolve_left (fun h ↦ hc (h ▸ hx))),
          fun hx ↦ mem_singleton.mp hx ▸ hd⟩
      · left; ext x
        exact ⟨fun hx ↦ False.elim ((hS hx).elim (fun h ↦ hc (h ▸ hx)) (fun h ↦ hd (h ▸ hx))),
          fun hx ↦ False.elim (Finset.notMem_empty x hx)⟩
    · rintro (rfl | rfl | rfl | rfl) x hx
      · exact False.elim (Finset.notMem_empty x hx)
      · exact Or.inl (mem_singleton.mp hx)
      · exact Or.inr (mem_singleton.mp hx)
      · exact (mem_insert.mp hx).imp id mem_singleton.mp
  have hP0_pow2 : ({{c', d'}} : Finset (Finset _)).powerset = {∅, {{c', d'}}} := by
    ext S
    simp only [mem_powerset, Finset.subset_iff, mem_insert, mem_singleton]
    constructor
    · intro hS
      by_cases h : {c', d'} ∈ S
      · right; exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h, fun y hy ↦ hS hy⟩
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ h (hS hy ▸ hy)
    · rintro (rfl | rfl) y hy
      · exact False.elim (Finset.notMem_empty y hy)
      · exact mem_singleton.mp hy
  have hP0_sum :
      ∑ p ∈ P0.erase (∅, ∅), (-1 : ℤ) ^ (p.1.card + p.2.card + 1) *
          (loCountNV (G'.modify (.inl v) 1 p.1 p.2) k : ℤ) =
        ((loCountNV (G'.modify (.inl v) 1 {c'} ∅) k : ℤ) +
         (loCountNV (G'.modify (.inl v) 1 {d'} ∅) k : ℤ) +
         (loCountNV (G'.modify (.inl v) 1 ∅ {{c', d'}}) k : ℤ)) -
        ((loCountNV (G'.modify (.inl v) 1 {c', d'} ∅) k : ℤ) +
         (loCountNV (G'.modify (.inl v) 1 {c'} {{c', d'}}) k : ℤ) +
         (loCountNV (G'.modify (.inl v) 1 {d'} {{c', d'}}) k : ℤ)) +
        (loCountNV (G'.modify (.inl v) 1 {c', d'} {{c', d'}}) k : ℤ) := by
    let g : Finset (V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0) ×
        Finset (Finset (V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0)) → ℤ :=
      fun p ↦ (-1 : ℤ) ^ (p.1.card + p.2.card + 1) *
        (loCountNV (G'.modify (.inl v) 1 p.1 p.2) k : ℤ)
    have h00 : (∅, ∅) ∈ P0 := by simp [P0]
    have hadd := Finset.add_sum_erase P0 g h00
    have hg00 : g (∅, ∅) = -(loCountNV (G'.modify (.inl v) 1 ∅ ∅) k : ℤ) := by
      simp [g]
    have hP0_prod : ∑ p ∈ P0, g p =
        ∑ S ∈ ({∅, {c'}, {d'}, {c', d'}} : Finset (Finset _)),
          ∑ 𝒯 ∈ ({∅, {{c', d'}}} : Finset (Finset (Finset _))), g (S, 𝒯) := by
      dsimp only [P0]; rw [hP0_pow1, hP0_pow2, Finset.sum_product]
    have h1 : (∅ : Finset _) ∉ ({{c'}, {d'}, {c', d'}} : Finset (Finset _)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty _).symm, (Finset.singleton_ne_empty _).symm,
        (Finset.insert_ne_empty _ _).symm⟩
    have h2 : ({c'} : Finset _) ∉ ({{d'}, {c', d'}} : Finset (Finset _)) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨by simp [hc'd'], fun h ↦ hc'd' ?_⟩
      have hmem := h ▸ mem_insert.mpr (Or.inr (mem_singleton_self d'))
      simp at hmem
      exact hmem.symm
    have h3 : ({d'} : Finset _) ∉ ({{c', d'}} : Finset (Finset _)) := by
      simp only [mem_singleton]
      refine fun h ↦ hc'd' ?_
      have hmem : c' ∈ ({d'} : Finset _) := by rw [h]; exact mem_insert_self c' {d'}
      exact mem_singleton.mp hmem
    have hT0 : (∅ : Finset (Finset _)) ∉ ({{{c', d'}}} : Finset (Finset (Finset _))) := by
      simp only [mem_singleton]; exact (Finset.singleton_ne_empty _).symm
    rw [hP0_prod, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton] at hadd
    simp only [Finset.sum_insert hT0, Finset.sum_singleton, hg00] at hadd
    have hc_card : ({c'} : Finset _).card = 1 := Finset.card_singleton _
    have hd_card : ({d'} : Finset _).card = 1 := Finset.card_singleton _
    have hcd_card : ({c', d'} : Finset _).card = 2 := Finset.card_pair hc'd'
    have hT_card : ({{c', d'}} : Finset (Finset _)).card = 1 := Finset.card_singleton _
    simp only [g, Finset.card_empty, hc_card, hd_card, hcd_card, hT_card] at hadd
    norm_num at hadd
    linarith
  rw [hP0_sum] at hrec
  have hm := fun ℓ' {S' : Finset V} (hS' : S' ⊆ {c, d})
      {S_lhs : Finset _} (hS_lhs : S'.image Sum.inl = S_lhs)
      {𝒯' : Finset (Finset V)}
      {𝒯_lhs : Finset (Finset _)} (h𝒯_lhs : 𝒯'.image (Finset.image Sum.inl) = 𝒯_lhs)
      {S_rhs : Finset V} (hS_rhs : {a, b} ∪ S' = S_rhs) ↦
    show loCountNV (G'.modify (.inl v) ℓ' S_lhs 𝒯_lhs) k =
        loCountNV (G.modify v ℓ' S_rhs 𝒯') k from by
      subst hS_lhs; subst h𝒯_lhs; subst hS_rhs
      exact loCountNV_modify_pair_modify G hva hvb hvc hvd hac had hbc hbd ℓ' hS' 𝒯' k
  have u_empty : ({a, b} ∪ ∅ : Finset V) = {a, b} := by
    ext x; simp only [mem_union, notMem_empty, or_false]
  have u_c : ({a, b} ∪ {c} : Finset V) = {a, b, c} := by
    ext x; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
  have u_d : ({a, b} ∪ {d} : Finset V) = {a, b, d} := by
    ext x; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
  have u_cd : ({a, b} ∪ {c, d} : Finset V) = {a, b, c, d} := by
    ext x; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
  have iS_e := Finset.image_empty (Sum.inl : V → V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0)
  have iS_c : ({c} : Finset V).image Sum.inl = {c'} := Finset.image_singleton Sum.inl c
  have iS_d : ({d} : Finset V).image Sum.inl = {d'} := Finset.image_singleton Sum.inl d
  have iS_cd : ({c, d} : Finset V).image Sum.inl = {c', d'} := by
    simp only [Finset.image_insert, Finset.image_singleton]; rfl
  have iT_e := Finset.image_empty
    (Finset.image (Sum.inl : V → V ⊕ ↥({a, b} : Finset V) ⊕ Fin 0))
  have iT_cd : ({{c, d}} : Finset (Finset V)).image (Finset.image Sum.inl) = {{c', d'}} := by
    simp only [Finset.image_singleton, Finset.image_insert]; rfl
  have h_empty := hm 1 (Finset.empty_subset _) iS_e iT_e u_empty
  have h_c1 := hm 1 (by simp : ({c} : Finset V) ⊆ {c, d}) iS_c iT_e u_c
  have h_d1 := hm 1 (by simp : ({d} : Finset V) ⊆ {c, d}) iS_d iT_e u_d
  have h_T1 := hm 1 (Finset.empty_subset _) iS_e iT_cd u_empty
  have h_cd1 := hm 1 (by simp : ({c, d} : Finset V) ⊆ {c, d}) iS_cd iT_e u_cd
  have h_cT1 := hm 1 (by simp : ({c} : Finset V) ⊆ {c, d}) iS_c iT_cd u_c
  have h_dT1 := hm 1 (by simp : ({d} : Finset V) ⊆ {c, d}) iS_d iT_cd u_d
  have h_cdT1 := hm 1 (by simp : ({c, d} : Finset V) ⊆ {c, d}) iS_cd iT_cd u_cd
  have h_c0 := hm 0 (by simp : ({c} : Finset V) ⊆ {c, d}) iS_c iT_e u_c
  have h_d0 := hm 0 (by simp : ({d} : Finset V) ⊆ {c, d}) iS_d iT_e u_d
  have h_cd0 := hm 0 (by simp : ({c, d} : Finset V) ⊆ {c, d}) iS_cd iT_e u_cd
  rw [h_empty, h_c1, h_d1, h_T1, h_cd1, h_cT1, h_dT1, h_cdT1, h_c0, h_d0, h_cd0] at hrec
  norm_num at hrec
  rw [hrec]; ring

private lemma loCountNV_modify_finset_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) {S₁ S₂ : Finset V}
    (hS : S₁ = S₂) (𝒯 : Finset (Finset V)) (k : ℕ) :
    loCountNV (G.modify v ℓ S₁ 𝒯) k = loCountNV (G.modify v ℓ S₂ 𝒯) k := by
  subst hS; rfl

/-- Expanded complete degree-four reduction (`main.tex:413-426`) for `NVGraph`. -/
theorem loCountNV_ex_degree_four_full_expanded {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCountNV G k : ℤ) =
      ((loCountNV (G.modify v 1 {a, b} ∅) k : ℤ) + (loCountNV (G.modify v 1 {a, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 1 {a, d} ∅) k : ℤ) + (loCountNV (G.modify v 1 {b, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 1 {b, d} ∅) k : ℤ) + (loCountNV (G.modify v 1 {c, d} ∅) k : ℤ)) -
      ((loCountNV (G.modify v 1 {a, b} {{c, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {a, c} {{b, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {a, d} {{b, c}}) k : ℤ) +
       (loCountNV (G.modify v 1 {b, c} {{a, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {b, d} {{a, c}}) k : ℤ) +
       (loCountNV (G.modify v 1 {c, d} {{a, b}}) k : ℤ)) +
      6 * (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) -
      2 * ((loCountNV (G.modify v 0 {a, b, c} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, b, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, c, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {b, c, d} ∅) k : ℤ)) +
      3 * (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  have hmain := loCountNV_ex_degree_four G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k
  have hab_s := loCountNV_ex_degree_four_step_two G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k
  have hac_s := loCountNV_ex_degree_four_step_two G hdeg hva hvc hvb hvd hac hab had hbc.symm hcd
    hbd k
  have had_s := loCountNV_ex_degree_four_step_two G hdeg hva hvd hvb hvc had hab hac hbd.symm
    hcd.symm hbc k
  have hbc_s := loCountNV_ex_degree_four_step_two G hdeg hvb hvc hva hvd hbc hab.symm hbd hac.symm
    hcd had k
  have hbd_s := loCountNV_ex_degree_four_step_two G hdeg hvb hvd hva hvc hbd hab.symm hbc had.symm
    hcd.symm hac k
  have hcd_s := loCountNV_ex_degree_four_step_two G hdeg hvc hvd hva hvb hcd hac.symm hbc.symm
    had.symm hbd.symm hab k
  have e_ac : ({a, c, b, d} : Finset V) = {a, b, c, d} := by ext x; simp; tauto
  have e_ad : ({a, d, b, c} : Finset V) = {a, b, c, d} := by ext x; simp; tauto
  have e_bc : ({b, c, a, d} : Finset V) = {a, b, c, d} := by ext x; simp; tauto
  have e_bd : ({b, d, a, c} : Finset V) = {a, b, c, d} := by ext x; simp; tauto
  have e_cd : ({c, d, a, b} : Finset V) = {a, b, c, d} := by ext x; simp; tauto
  rw [loCountNV_modify_finset_congr G v 0 e_ac ∅ k] at hac_s
  rw [loCountNV_modify_finset_congr G v 0 e_ad ∅ k] at had_s
  rw [loCountNV_modify_finset_congr G v 0 e_bc ∅ k] at hbc_s
  rw [loCountNV_modify_finset_congr G v 0 e_bd ∅ k] at hbd_s
  rw [loCountNV_modify_finset_congr G v 0 e_cd ∅ k] at hcd_s
  rw [hab_s, hac_s, had_s, hbc_s, hbd_s, hcd_s] at hmain
  rw [hmain]; ring

/-- Simplified complete degree-four reduction (`main.tex:428-440`) for `NVGraph`. -/
theorem loCountNV_ex_degree_four_full {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCountNV G k : ℤ) =
      ((loCountNV (G.modify v 1 {a, b} ∅) k : ℤ) + (loCountNV (G.modify v 1 {a, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 1 {a, d} ∅) k : ℤ) + (loCountNV (G.modify v 1 {b, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 1 {b, d} ∅) k : ℤ) + (loCountNV (G.modify v 1 {c, d} ∅) k : ℤ)) -
      ((loCountNV (G.modify v 1 {a, b} {{c, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {a, c} {{b, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {a, d} {{b, c}}) k : ℤ) +
       (loCountNV (G.modify v 1 {b, c} {{a, d}}) k : ℤ) +
       (loCountNV (G.modify v 1 {b, d} {{a, c}}) k : ℤ) +
       (loCountNV (G.modify v 1 {c, d} {{a, b}}) k : ℤ)) -
      2 * ((loCountNV (G.modify v 0 {a, b, c} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, b, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, c, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {b, c, d} ∅) k : ℤ)) +
      9 * (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  rw [loCountNV_ex_degree_four_full_expanded G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k]
  ring

/-- Complete degree-four reduction (`main.tex:428-440`) for `SimpleGraph` (`loCount`). -/
theorem loCount_ex_degree_four_full {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c d : V}
    (hdeg : G.degree v = 4) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hvd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    let GNV := NVGraph.ofSimpleGraph G
    (loCount G k : ℤ) =
      ((loCountNV (GNV.modify v 1 {a, b} ∅) k : ℤ) +
       (loCountNV (GNV.modify v 1 {a, c} ∅) k : ℤ) +
       (loCountNV (GNV.modify v 1 {a, d} ∅) k : ℤ) +
       (loCountNV (GNV.modify v 1 {b, c} ∅) k : ℤ) +
       (loCountNV (GNV.modify v 1 {b, d} ∅) k : ℤ) +
       (loCountNV (GNV.modify v 1 {c, d} ∅) k : ℤ)) -
      ((loCountNV (GNV.modify v 1 {a, b} {{c, d}}) k : ℤ) +
       (loCountNV (GNV.modify v 1 {a, c} {{b, d}}) k : ℤ) +
       (loCountNV (GNV.modify v 1 {a, d} {{b, c}}) k : ℤ) +
       (loCountNV (GNV.modify v 1 {b, c} {{a, d}}) k : ℤ) +
       (loCountNV (GNV.modify v 1 {b, d} {{a, c}}) k : ℤ) +
       (loCountNV (GNV.modify v 1 {c, d} {{a, b}}) k : ℤ)) -
      2 * ((loCount (SimpleGraph.subdivideAt G v {a, b, c}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {a, b, d}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {a, c, d}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {b, c, d}) k : ℤ)) +
      9 * (loCount (SimpleGraph.subdivideAt G v {a, b, c, d}) k : ℤ) := by
  have h := loCountNV_ex_degree_four_full (NVGraph.ofSimpleGraph G) hdeg hva hvb hvc hvd
    hab hac had hbc hbd hcd k
  simpa only [NVGraph.ofSimpleGraph_voting, loCountNV_ofSimpleGraph,
    loCountNV_modify_eq_loCount_subdivideAt] using h

/-- Polynomial form of the complete degree-four reduction (`main.tex:428-440`). -/
theorem loPoly_ex_degree_four_full {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c d : V}
    (hdeg : G.degree v = 4) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hvd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let GNV := NVGraph.ofSimpleGraph G
    loPoly G =
      (loPolyNV (GNV.modify v 1 {a, b} ∅) + loPolyNV (GNV.modify v 1 {a, c} ∅) +
       loPolyNV (GNV.modify v 1 {a, d} ∅) + loPolyNV (GNV.modify v 1 {b, c} ∅) +
       loPolyNV (GNV.modify v 1 {b, d} ∅) + loPolyNV (GNV.modify v 1 {c, d} ∅)) -
      (loPolyNV (GNV.modify v 1 {a, b} {{c, d}}) + loPolyNV (GNV.modify v 1 {a, c} {{b, d}}) +
       loPolyNV (GNV.modify v 1 {a, d} {{b, c}}) + loPolyNV (GNV.modify v 1 {b, c} {{a, d}}) +
       loPolyNV (GNV.modify v 1 {b, d} {{a, c}}) + loPolyNV (GNV.modify v 1 {c, d} {{a, b}})) -
      2 * (loPoly (SimpleGraph.subdivideAt G v {a, b, c}) +
           loPoly (SimpleGraph.subdivideAt G v {a, b, d}) +
           loPoly (SimpleGraph.subdivideAt G v {a, c, d}) +
           loPoly (SimpleGraph.subdivideAt G v {b, c, d})) +
      9 * loPoly (SimpleGraph.subdivideAt G v {a, b, c, d}) := by
  intro GNV
  symm; refine eq_loPoly_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    loPoly_eval_natCast, loPolyNV_eval_natCast]
  exact (loCount_ex_degree_four_full G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k).symm

end DegreeFourExamples

end

end Papers.arxiv_2603_18289
