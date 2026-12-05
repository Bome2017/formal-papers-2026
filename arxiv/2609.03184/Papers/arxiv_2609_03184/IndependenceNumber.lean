module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03184.InducedStructure

/-!
# Independence Number, Extremal Mixed Sets, and Maximum Independent Set Uniqueness of $G_p$

Formalizes Lemma 3.3 (`\label{lem:alpha-Gp}`) and Figure 3.1 (`\label{fig:extremal-bound}`) of
Milan Bašić, *"On uniquely colorable Cayley graphs"*, `arXiv:2609.03184v1` (`arXiv:2609.03184`),
under standard Lean axioms:

1. **Layer rules on `K_r ⊗ (C_4 □ K_p)` (`r ∈ {2, 3}`)**: tight `3p` two-class bound and witness,
   Figure 3.1's `3p + 1` three-class configuration `figExtremalConfig`, matching bound
   `tensorProd_fin_three_boxProd_indep_card_le`, and full extremal equality characterizations
   `eq_extremal_of_tensorProd_boxProd_indep_card_eq`,
   `tensorProd_fin_three_boxProd_eq_extremal_of_card_eq`, and
   `gpGraph_two_classes_eq_extremal_of_card_eq`.
2. **Two-class mixed independent sets in `gpGraph p`**: sharp `3p` bound and witness via
   `gpGraphInducePrincipalClassIso`.
3. **Three-class mixed sets, `3p + 1` counterexample, and sharp `3p + 3` bound**: explicit `3p + 3`
   witness `threeClassExtremalSet`, refutation
   `not_forall_threeClass_indep_card_le_three_mul_add_one` (and `p = 5` instance `18 > 16`), and
   sharp bound `gpGraph_indep_card_le_three_mul_add_three_of_mixed`.
4. **Independence number `α(G_p) = 4p` and maximum-set uniqueness**: `gpGraph_indepNum`,
   `gpGraph_indep_card_eq_four_mul_iff`, singleton non-sufficiency witness `{0} ⊆ C_0`,
   literal subset-containment refutation `not_forall_indep_card_eq_four_mul_iff_subset`, and
   maximal-set repair `gpGraph_maximal_indep_card_eq_four_mul_iff`.

## Main declarations

* `Papers.«arxiv-2609.03184».tensorProd_fin_two_boxProd_indep_card_le`,
  `Papers.«arxiv-2609.03184».exists_tensorProd_fin_two_boxProd_indep_card_eq`,
  `Papers.«arxiv-2609.03184».figExtremalConfig`,
  `Papers.«arxiv-2609.03184».figExtremalConfig_card_eq_three_mul_add_one`,
  `Papers.«arxiv-2609.03184».tensorProd_fin_three_boxProd_indep_card_le`,
  `Papers.«arxiv-2609.03184».eq_extremal_of_tensorProd_boxProd_indep_card_eq`,
  `Papers.«arxiv-2609.03184».tensorProd_boxProd_indep_card_eq_iff`,
  `Papers.«arxiv-2609.03184».tensorProd_fin_three_boxProd_eq_extremal_of_card_eq`,
  `Papers.«arxiv-2609.03184».gpGraph_two_classes_eq_extremal_of_card_eq`
* `Papers.«arxiv-2609.03184».gpGraph_indep_card_le_three_mul_of_two_classes`,
  `Papers.«arxiv-2609.03184».exists_gpGraph_indep_card_eq_three_mul_two_classes`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_card_le_three_mul_of_filter_card_eq_two`,
  `Papers.«arxiv-2609.03184».exists_gpGraph_indep_card_eq_three_mul_of_filter_card_eq_two`
* `Papers.«arxiv-2609.03184».threeClassExtremalSet`,
  `Papers.«arxiv-2609.03184».card_threeClassExtremalSet`,
  `Papers.«arxiv-2609.03184».not_forall_threeClass_indep_card_le_three_mul_add_one`,
  `Papers.«arxiv-2609.03184».gpGraph_five_threeClass_counterexample`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_card_le_three_mul_add_three_of_mixed`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_card_le_three_mul_add_three_of_three_classes`
* `Papers.«arxiv-2609.03184».gpGraph_indep_card_le_four_mul`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_card_lt_four_mul_of_mixed`,
  `Papers.«arxiv-2609.03184».gpGraph_indepNum`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_card_eq_four_mul_iff`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_set_card_eq_four_mul_iff`,
  `Papers.«arxiv-2609.03184».gpGraph_indep_mem_range_principalClass`,
  `Papers.«arxiv-2609.03184».gpGraph_singleton_zero_subset_principalClass_card_ne`,
  `Papers.«arxiv-2609.03184».not_forall_indep_card_eq_four_mul_iff_subset`,
  `Papers.«arxiv-2609.03184».gpGraph_maximal_indep_card_eq_four_mul_iff`

## Source correspondence

Corresponds to `DML-Template.tex` (`arXiv:2609.03184v1`):
* Lemma 3.3 (`\label{lem:alpha-Gp}`, `DML-Template.tex:311-353`) and Figure 3.1
  (`\label{fig:extremal-bound}`, `DML-Template.tex:355-413`).

## Formalization notes

Two minor statement discrepancies in Lemma 3.3 (`DML-Template.tex:312`):
1. Any 3-class mixed independent set in `gpGraph p` actually satisfies the sharp bound
   `A.card ≤ 3 * p + 3` (`threeClassExtremalSet`), refuting `3p + 1` on `gpGraph p` while
   preserving `3p + 1` on `K_3 ⊗ (C_4 □ K_p)` (`figExtremalConfig`) and `α(gpGraph p) = 4p`.
2. Literal containment in a single `principalClass` requires equality (`A = C_i`) or inclusion
   maximality, not mere containment (`{0} ⊆ C_0` has cardinality `1 ≠ 4p`).
See `Papers/arxiv-2609.03184/README.md` under `## Formalization Notes`.
-/

public section

open scoped BigOperators
namespace Papers.arxiv_2609_03184
open SimpleGraph

/-! ### 1. Layer Capacity Rules and Extremal Configurations on `K_r ⊗ (C_4 □ K_p)` -/

private abbrev layerGraph (r p : ℕ) : SimpleGraph (Fin r × (Fin 4 × Fin p)) :=
  (⊤ : SimpleGraph (Fin r)).tensorProd ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))
private def layerSlice {r p : ℕ} (B : Finset (Fin r × (Fin 4 × Fin p))) (c : Fin r) (k : Fin 4) :
    Finset (Fin p) := Finset.univ.filter fun b : Fin p ↦ (c, (k, b)) ∈ B
private def layerTotal {r p : ℕ} (B : Finset (Fin r × (Fin 4 × Fin p))) (k : Fin 4) : ℕ :=
  ∑ c : Fin r, (layerSlice B c k).card
private theorem card_eq_sum_layerTotal {r p : ℕ} (B : Finset (Fin r × (Fin 4 × Fin p))) :
    B.card = ∑ k : Fin 4, layerTotal B k := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w ↦ (w.2.1, w.1)) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.card_bij (fun w _ ↦ w.2.2) (fun w hw ↦ ?_) (fun u hu v hv h ↦ ?_) fun b hb ↦
      ⟨(c, (k, b)), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩, rfl⟩
  · obtain ⟨hwB, hkc⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Prod.mk.inj hkc).2 ▸ (Prod.mk.inj hkc).1 ▸ hwB⟩
  · obtain ⟨_, ukc⟩ := Finset.mem_filter.mp hu; obtain ⟨_, vkc⟩ := Finset.mem_filter.mp hv
    exact Prod.ext ((Prod.mk.inj ukc).2.trans (Prod.mk.inj vkc).2.symm)
      (Prod.ext ((Prod.mk.inj ukc).1.trans (Prod.mk.inj vkc).1.symm) h)
private theorem intra_layer_eq {r p : ℕ} {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _)) {c₁ c₂ : Fin r} (hc : c₁ ≠ c₂) {k : Fin 4}
    {b₁ b₂ : Fin p} (hb₁ : b₁ ∈ layerSlice B c₁ k) (hb₂ : b₂ ∈ layerSlice B c₂ k) : b₁ = b₂ := by
  by_contra hne
  exact hB (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2 (hc ∘ congrArg Prod.fst)
    (by rw [tensorProd_adj, top_adj, boxProd_adj, top_adj]; exact ⟨hc, Or.inr ⟨hne, rfl⟩⟩)
private theorem dominated_layer_other_empty {r p : ℕ} {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _)) {c₀ c : Fin r} {k : Fin 4}
    (hdom : 2 ≤ (layerSlice B c₀ k).card) (hc : c ≠ c₀) : layerSlice B c k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
  obtain ⟨b₁, b₂, hb₁, hb₂, hne⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (layerSlice B c₀ k).card)
  exact hne ((intra_layer_eq hB hc hb hb₁).symm.trans (intra_layer_eq hB hc hb hb₂))
private theorem dominated_layerTotal_eq {r p : ℕ} {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _)) {c₀ : Fin r} {k : Fin 4}
    (hdom : 2 ≤ (layerSlice B c₀ k).card) : layerTotal B k = (layerSlice B c₀ k).card := by
  rw [layerTotal, Finset.sum_eq_single c₀
    (fun c _ hc ↦ by rw [dominated_layer_other_empty hB hdom hc, Finset.card_empty]) (by simp)]
private theorem mixed_layerTotal_le {r p : ℕ} (B : Finset (Fin r × (Fin 4 × Fin p))) {k : Fin 4}
    (hmix : ¬ ∃ c : Fin r, 2 ≤ (layerSlice B c k).card) : layerTotal B k ≤ r :=
  (Finset.sum_le_sum (g := fun _ ↦ 1) fun c _ ↦ by
    by_contra hgt; exact hmix ⟨c, by omega⟩).trans (by simp)
private theorem inter_layer_card_add_le {r p : ℕ} {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _)) {c₁ c₂ : Fin r} (hc : c₁ ≠ c₂)
    {k₁ k₂ : Fin 4} (hk : (cycleGraph 4).Adj k₁ k₂) :
    (layerSlice B c₁ k₁).card + (layerSlice B c₂ k₂).card ≤ p := by
  have hdisj : Disjoint (layerSlice B c₁ k₁) (layerSlice B c₂ k₂) := Finset.disjoint_left.mpr
    fun b hb₁ hb₂ ↦ hB (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
      (hc ∘ congrArg Prod.fst)
      (by rw [tensorProd_adj, top_adj, boxProd_adj]; exact ⟨hc, Or.inl ⟨hk, rfl⟩⟩)
  exact (Finset.card_union_of_disjoint hdisj).symm.trans_le
    ((Finset.card_le_univ _).trans (by simp))
private theorem sum_fin_four_shift (g : Fin 4 → ℕ) (k : Fin 4) :
    ∑ m : Fin 4, g m = g (k + 0) + g (k + 1) + g (k + 2) + g (k + 3) := by
  fin_cases k <;> simp [Fin.sum_univ_four] <;> omega
private theorem fin_four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
private theorem disjoint_prod_left {α β : Type*} {s₁ s₂ : Finset α} {t₁ t₂ : Finset β}
    (h : Disjoint s₁ s₂) : Disjoint (s₁ ×ˢ t₁) (s₂ ×ˢ t₂) := by
  classical exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp h (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
private theorem disjoint_prod_right {α β : Type*} {s₁ s₂ : Finset α} {t₁ t₂ : Finset β}
    (h : Disjoint t₁ t₂) : Disjoint (s₁ ×ˢ t₁) (s₂ ×ˢ t₂) := by
  classical exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp h (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
private theorem tensorProd_boxProd_indep_card_le {r p : ℕ} (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hp5 : 5 ≤ p) {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _))
    (hmix : ¬ ∃ c₀ : Fin r, ∀ w ∈ B, w.1 = c₀) : B.card ≤ 3 * p + (r - 2) := by
  classical
  let dom : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∃ c : Fin r, 2 ≤ (layerSlice B c k).card
  have hdom_le : ∀ k ∈ dom, layerTotal B k ≤ p := fun k hk ↦ by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hk).2
    rw [dominated_layerTotal_eq hB hc]; exact (Finset.card_le_univ _).trans (by simp)
  have hmix_le : ∀ k ∈ Finset.univ \ dom, layerTotal B k ≤ r := fun k hk ↦
    mixed_layerTotal_le B fun h ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have hcard_dom : dom.card ≤ 4 := (Finset.card_le_univ dom).trans (by simp)
  have hcdiff_eq : (Finset.univ \ dom).card = 4 - dom.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ dom),
      Finset.card_univ, Fintype.card_fin]
  rcases (by omega : dom.card ≤ 2 ∨ dom.card = 4 ∨ dom.card = 3) with hd2 | hd4 | hd3
  · rw [card_eq_sum_layerTotal B, ← Finset.sum_sdiff (Finset.subset_univ dom)]
    have hs1 := (Finset.sum_le_sum hmix_le).trans (by rw [Finset.sum_const, hcdiff_eq, smul_eq_mul])
    have hs2 := (Finset.sum_le_sum hdom_le).trans (by rw [Finset.sum_const, smul_eq_mul])
    rcases (by omega : dom.card = 0 ∨ dom.card = 1 ∨ dom.card = 2) with h0 | h1 | h2 <;>
      [rw [h0] at hs1 hs2; rw [h1] at hs1 hs2; rw [h2] at hs1 hs2] <;> omega
  · have huniv : dom = Finset.univ := Finset.eq_univ_of_card dom (by simpa using hd4)
    choose f hf using fun k : Fin 4 ↦
      (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ k : k ∈ dom)).2
    obtain ⟨k, hk_ne⟩ : ∃ k : Fin 4, f (k + 0) ≠ f (k + 1) := by
      by_contra hno; push Not at hno
      have hconst : ∀ k : Fin 4, f k = f 0 := fun k ↦ by
        have h0 : f 0 = f 1 := by simpa using hno 0
        have h1 : f 1 = f 2 := by simpa using hno 1
        have h2 : f 2 = f 3 := by simpa using hno 2
        rcases fin_four_cases k with rfl | rfl | rfl | rfl
        exacts [rfl, h0.symm, (h0.trans h1).symm, ((h0.trans h1).trans h2).symm]
      refine hmix ⟨f 0, fun w hw ↦ ?_⟩; by_contra hne
      have hmem : w.2.2 ∈ layerSlice B w.1 w.2.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [dominated_layer_other_empty hB (hf w.2.1) (by rwa [hconst w.2.1])] at hmem; cases hmem
    rw [card_eq_sum_layerTotal B, sum_fin_four_shift _ k]
    have hl01 : layerTotal B (k + 0) + layerTotal B (k + 1) ≤ p :=
      dominated_layerTotal_eq hB (hf (k + 0)) ▸ dominated_layerTotal_eq hB (hf (k + 1)) ▸
        inter_layer_card_add_le hB hk_ne (by fin_cases k <;> decide)
    have := hdom_le (k + 2) (huniv ▸ Finset.mem_univ _)
    have := hdom_le (k + 3) (huniv ▸ Finset.mem_univ _); omega
  · obtain ⟨k₂, hk₂_eq⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ dom).card = 1)
    have hk₂_not : k₂ ∉ dom := (Finset.mem_sdiff.mp (hk₂_eq ▸ Finset.mem_singleton_self k₂)).2
    have hdom_shift : ∀ i : Fin 4, i ≠ 0 → k₂ + i ∈ dom := fun i hi ↦ by
      by_contra hnot
      have hm : k₂ + i ∈ Finset.univ \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      exact hi (add_left_cancel ((Finset.mem_singleton.mp (hk₂_eq ▸ hm)).trans (add_zero k₂).symm))
    obtain ⟨c₁, hc₁⟩ := (Finset.mem_filter.mp (hdom_shift 1 (by decide))).2
    obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp (hdom_shift 2 (by decide))).2
    obtain ⟨c₃, hc₃⟩ := (Finset.mem_filter.mp (hdom_shift 3 (by decide))).2
    have hl_mix : layerTotal B (k₂ + 0) ≤ r := (add_zero k₂).symm ▸
      mixed_layerTotal_le B fun h ↦ hk₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [card_eq_sum_layerTotal B, sum_fin_four_shift _ k₂]
    by_cases hsame_dom : c₁ = c₀ ∧ c₀ = c₃
    · rcases hsame_dom with ⟨rfl, rfl⟩
      obtain ⟨w, hwB, hw_ne⟩ : ∃ w ∈ B, w.1 ≠ c₁ := by
        by_contra hno; push Not at hno; exact hmix ⟨c₁, hno⟩
      have hmem : w.2.2 ∈ layerSlice B w.1 (k₂ + (w.2.1 - k₂)) := by
        rw [add_sub_cancel]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩
      have hw_k₂ : w.2.1 = k₂ := by
        rcases fin_four_cases (w.2.1 - k₂) with h0 | h1 | h2 | h3
        · exact sub_eq_zero.mp h0
        · rw [h1, dominated_layer_other_empty hB hc₁ hw_ne] at hmem; cases hmem
        · rw [h2, dominated_layer_other_empty hB hc₀ hw_ne] at hmem; cases hmem
        · rw [h3, dominated_layer_other_empty hB hc₃ hw_ne] at hmem; cases hmem
      have hw_pos : 1 ≤ (layerSlice B w.1 k₂).card :=
        Finset.card_pos.mpr ⟨w.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_k₂ ▸ hwB⟩⟩
      have hl1 : layerTotal B (k₂ + 1) + (layerSlice B w.1 k₂).card ≤ p :=
        dominated_layerTotal_eq hB hc₁ ▸
          inter_layer_card_add_le hB hw_ne.symm (by fin_cases k₂ <;> decide)
      have hl3 : layerTotal B (k₂ + 3) + (layerSlice B w.1 k₂).card ≤ p :=
        dominated_layerTotal_eq hB hc₃ ▸
          inter_layer_card_add_le hB hw_ne.symm (by fin_cases k₂ <;> decide)
      have := hdom_le (k₂ + 2) (hdom_shift 2 (by decide)); omega
    · rcases not_and_or.mp hsame_dom with h10 | h03
      · have := dominated_layerTotal_eq hB hc₁ ▸ dominated_layerTotal_eq hB hc₀ ▸
          inter_layer_card_add_le hB h10 (by fin_cases k₂ <;> decide)
        have := hdom_le (k₂ + 3) (hdom_shift 3 (by decide)); omega
      · have := dominated_layerTotal_eq hB hc₀ ▸ dominated_layerTotal_eq hB hc₃ ▸
          inter_layer_card_add_le hB h03 (by fin_cases k₂ <;> decide)
        have := hdom_le (k₂ + 1) (hdom_shift 1 (by decide)); omega
private def modelTag (zc : Bool) (k : Fin 4) (zb : Bool) : Bool :=
  (zc && (decide (k = 0) || ((decide (k = 1) || decide (k = 3)) && !zb) ||
    (decide (k = 2) && zb))) || (!zc && decide (k = 2) && zb)
private theorem modelTag_no_adj :
    ∀ (zc₁ zc₂ : Bool) (k₁ k₂ : Fin 4) (zb₁ zb₂ : Bool),
      modelTag zc₁ k₁ zb₁ = true → modelTag zc₂ k₂ zb₂ = true → ¬ (zc₁ = true ∧ zc₂ = true) →
      (zb₁ = zb₂ → ¬ (cycleGraph 4).Adj k₁ k₂) ∧
        (¬ (zb₁ = true ∧ zb₂ = true) → k₁ ≠ k₂) := by decide
private theorem modelTag_iff (zc : Bool) (k : Fin 4) (zb : Bool) :
    modelTag zc k zb = true ↔
      (zc = true ∧ (k = 0 ∨ ((k = 1 ∨ k = 3) ∧ zb = false) ∨ (k = 2 ∧ zb = true))) ∨
        (zc = false ∧ k = 2 ∧ zb = true) := by revert zc k zb; decide
private def extremalModelConfig (r p : ℕ) [NeZero r] (hp5 : 5 ≤ p) :
    Finset (Fin r × (Fin 4 × Fin p)) :=
  Finset.univ.filter fun w ↦ modelTag (decide (w.1 = 0)) w.2.1 (decide (w.2.2 = ⟨0, by omega⟩))
private theorem isIndepSet_extremalModelConfig {r p : ℕ} [NeZero r] (hp5 : 5 ≤ p) :
    (layerGraph r p).IsIndepSet (extremalModelConfig r p hp5 : Set _) := by
  intro u hu v hv _ hadj; rw [tensorProd_adj, top_adj, boxProd_adj, top_adj] at hadj
  have hok := modelTag_no_adj _ _ _ _ _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    fun ⟨h1, h2⟩ ↦ hadj.1 ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
  exact hadj.2.elim (fun ⟨hk, hb⟩ ↦ hok.1 (by rw [hb]) hk) fun ⟨hb, hk⟩ ↦
    hok.2 (fun ⟨h1, h2⟩ ↦ hb ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)) hk
private theorem card_extremalModelConfig {r p : ℕ} [NeZero r] (hr : 2 ≤ r) (hp5 : 5 ≤ p) :
    (extremalModelConfig r p hp5).card = 3 * p + (r - 2) := by
  let v₀ : Fin p := ⟨0, by omega⟩
  let P₁ : Finset (Fin 4 × Fin p) := ({0} : Finset (Fin 4)) ×ˢ Finset.univ
  let P₂ : Finset (Fin 4 × Fin p) := ({1, 3} : Finset (Fin 4)) ×ˢ Finset.univ.erase v₀
  let P₃ : Finset (Fin 4 × Fin p) := ({2} : Finset (Fin 4)) ×ˢ ({v₀} : Finset (Fin p))
  have hEq : extremalModelConfig r p hp5 = ({0} ×ˢ (P₁ ∪ P₂)) ∪ (Finset.univ ×ˢ P₃) := by
    ext ⟨c, k, b⟩; simp only [extremalModelConfig, Finset.mem_filter, Finset.mem_univ, true_and,
      modelTag_iff, decide_eq_true_eq, decide_eq_false_iff_not, P₁, P₂, P₃, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase, and_true]
    by_cases hc : c = 0 <;> fin_cases k <;> simp [hc, v₀, and_comm]
  have hd0 : Disjoint (({0} : Finset (Fin r)) ×ˢ (P₁ ∪ P₂)) (Finset.univ ×ˢ P₃) :=
    disjoint_prod_right (Finset.disjoint_union_left.mpr
      ⟨disjoint_prod_left (by decide), disjoint_prod_left (by decide)⟩)
  rw [hEq, Finset.card_union_of_disjoint hd0, Finset.card_product,
    Finset.card_union_of_disjoint (disjoint_prod_left (by decide))]
  simp only [P₃, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin,
    (by decide : ({1, 3} : Finset (Fin 4)).card = 2)]; omega

/-- Any independent set in `K_2 ⊗ (C_4 □ K_p)` (`5 ≤ p`) hitting both fibers has card `≤ 3 * p`. -/
theorem tensorProd_fin_two_boxProd_indep_card_le {p : ℕ} (hp5 : 5 ≤ p)
    {B : Finset (Fin 2 × (Fin 4 × Fin p))}
    (hB : ((⊤ : SimpleGraph (Fin 2)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _))
    (h0 : ∃ w ∈ B, w.1 = 0) (h1 : ∃ w ∈ B, w.1 = 1) : B.card ≤ 3 * p := by
  refine (tensorProd_boxProd_indep_card_le (by decide) (by decide) hp5 hB ?_).trans_eq (by simp)
  rintro ⟨c₀, hc₀⟩; obtain ⟨w₀, hw₀, e₀⟩ := h0; obtain ⟨w₁, hw₁, e₁⟩ := h1; fin_cases c₀
  · exact absurd ((hc₀ w₁ hw₁).symm.trans e₁) (by decide)
  · exact absurd ((hc₀ w₀ hw₀).symm.trans e₀) (by decide)

/-- Explicit `3 * p`-vertex two-class independent set on `K_2 ⊗ (C_4 □ K_p)` (`5 ≤ p`). -/
theorem exists_tensorProd_fin_two_boxProd_indep_card_eq {p : ℕ} (hp5 : 5 ≤ p) :
    ∃ B : Finset (Fin 2 × (Fin 4 × Fin p)),
      ((⊤ : SimpleGraph (Fin 2)).tensorProd
        ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _) ∧
      (∃ w ∈ B, w.1 = 0) ∧ (∃ w ∈ B, w.1 = 1) ∧ B.card = 3 * p :=
  ⟨extremalModelConfig 2 p hp5, isIndepSet_extremalModelConfig hp5,
    ⟨(0, (2, ⟨0, by omega⟩)), by simp [extremalModelConfig, modelTag], rfl⟩,
    ⟨(1, (2, ⟨0, by omega⟩)), by simp [extremalModelConfig, modelTag], rfl⟩,
    card_extremalModelConfig (by decide) hp5⟩

/-- Extremal three-fiber independent set configuration on `K_3 ⊗ (C_4 □ K_p)`. -/
def figExtremalConfig (p : ℕ) (hp5 : 5 ≤ p) : Finset (Fin 3 × (Fin 4 × Fin p)) :=
  let v₀ : Fin p := ⟨0, by omega⟩
  Finset.univ.filter fun w ↦
    (w.1 = 0 ∧ (w.2.1 = 0 ∨ ((w.2.1 = 1 ∨ w.2.1 = 3) ∧ w.2.2 ≠ v₀) ∨
      (w.2.1 = 2 ∧ w.2.2 = v₀))) ∨ ((w.1 = 1 ∨ w.1 = 2) ∧ w.2.1 = 2 ∧ w.2.2 = v₀)
/-- Definitional expansion of `figExtremalConfig`. -/
theorem figExtremalConfig_def (p : ℕ) (hp5 : 5 ≤ p) :
    figExtremalConfig p hp5 =
      Finset.univ.filter fun w : Fin 3 × (Fin 4 × Fin p) ↦
        (w.1 = 0 ∧ (w.2.1 = 0 ∨ ((w.2.1 = 1 ∨ w.2.1 = 3) ∧ w.2.2 ≠ ⟨0, by omega⟩) ∨
          (w.2.1 = 2 ∧ w.2.2 = ⟨0, by omega⟩))) ∨
          ((w.1 = 1 ∨ w.1 = 2) ∧ w.2.1 = 2 ∧ w.2.2 = ⟨0, by omega⟩) := by rfl
/-- Membership characterization for `figExtremalConfig`. -/
@[simp, grind =]
theorem mem_figExtremalConfig_iff {p : ℕ} (hp5 : 5 ≤ p) {w : Fin 3 × (Fin 4 × Fin p)} :
    w ∈ figExtremalConfig p hp5 ↔
      (w.1 = 0 ∧ (w.2.1 = 0 ∨ ((w.2.1 = 1 ∨ w.2.1 = 3) ∧ w.2.2 ≠ ⟨0, by omega⟩) ∨
        (w.2.1 = 2 ∧ w.2.2 = ⟨0, by omega⟩))) ∨
        ((w.1 = 1 ∨ w.1 = 2) ∧ w.2.1 = 2 ∧ w.2.2 = ⟨0, by omega⟩) := by
  rw [figExtremalConfig_def, Finset.mem_filter]; simp
private theorem figExtremalConfig_eq_model {p : ℕ} (hp5 : 5 ≤ p) :
    figExtremalConfig p hp5 = extremalModelConfig 3 p hp5 := by
  ext ⟨c, k, b⟩; fin_cases c <;> simp [extremalModelConfig, modelTag_iff]
/-- `figExtremalConfig p hp5` is an independent set in `K_3 ⊗ (C_4 □ K_p)`. -/
theorem isIndepSet_figExtremalConfig {p : ℕ} (hp5 : 5 ≤ p) :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (figExtremalConfig p hp5 : Set _) :=
  figExtremalConfig_eq_model hp5 ▸ isIndepSet_extremalModelConfig hp5
/-- `figExtremalConfig p hp5` intersects all three fibers `c : Fin 3`. -/
theorem figExtremalConfig_hits_all_classes {p : ℕ} (hp5 : 5 ≤ p) (c : Fin 3) :
    ∃ w ∈ figExtremalConfig p hp5, w.1 = c :=
  ⟨(c, (2, ⟨0, by omega⟩)), by fin_cases c <;> simp, rfl⟩
/-- The extremal three-fiber set `figExtremalConfig p hp5` has exact cardinality `3 * p + 1`. -/
theorem figExtremalConfig_card_eq_three_mul_add_one {p : ℕ} (hp5 : 5 ≤ p) :
    (figExtremalConfig p hp5).card = 3 * p + 1 := by
  rw [figExtremalConfig_eq_model, card_extremalModelConfig (by decide) hp5]
/-- On `K_3 ⊗ (C_4 □ K_p)` (`5 ≤ p`), any 3-class independent set has card `≤ 3 * p + 1`. -/
theorem tensorProd_fin_three_boxProd_indep_card_le {p : ℕ} (hp5 : 5 ≤ p)
    {B : Finset (Fin 3 × (Fin 4 × Fin p))}
    (hB : ((⊤ : SimpleGraph (Fin 3)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _))
    (hall : ∀ c : Fin 3, ∃ w ∈ B, w.1 = c) : B.card ≤ 3 * p + 1 := by
  refine tensorProd_boxProd_indep_card_le (by decide) (by decide) hp5 hB fun ⟨c₀, hc₀⟩ ↦ ?_
  obtain ⟨w, hw, hw_eq⟩ := hall (c₀ + 1)
  have h := (hc₀ w hw).symm.trans hw_eq; fin_cases c₀ <;> exact absurd h (by decide)

private theorem exists_other_fin {r : ℕ} (hr2 : 2 ≤ r) (c₀ : Fin r) : ∃ c : Fin r, c ≠ c₀ := by
  let cₐ : Fin r := ⟨0, by omega⟩
  let c_b : Fin r := ⟨1, by omega⟩
  have hab : cₐ ≠ c_b := by simp [cₐ, c_b, Fin.ext_iff]
  by_cases h : c₀ = cₐ
  · exact ⟨c_b, h ▸ hab.symm⟩
  · exact ⟨cₐ, Ne.symm h⟩

private theorem dom_card_two_lt {r p : ℕ} (hr2 : 2 ≤ r)
    {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _))
    (hdom2 : (Finset.univ.filter fun k : Fin 4 ↦
      ∃ c : Fin r, 2 ≤ (layerSlice B c k).card).card = 2) :
    B.card ≤ 2 * p + 2 * r - 1 := by
  classical
  let dom : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∃ c : Fin r, 2 ≤ (layerSlice B c k).card
  have hdom_le : ∀ k ∈ dom, layerTotal B k ≤ p := fun k hk ↦ by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hk).2
    rw [dominated_layerTotal_eq hB hc]
    exact (Finset.card_le_univ _).trans (by simp)
  have hmix_le : ∀ k ∈ Finset.univ \ dom, layerTotal B k ≤ r := fun k hk ↦
    mixed_layerTotal_le B fun h ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have hcdiff_eq : (Finset.univ \ dom).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ dom),
      Finset.card_univ, Fintype.card_fin, hdom2]
  obtain ⟨k, hk_dom, hk1_not⟩ : ∃ k ∈ dom, k + 1 ∉ dom := by
    by_contra hno
    push Not at hno
    obtain ⟨kₐ, hkₐ⟩ := Finset.card_pos.mp (by rw [hdom2]; decide : 0 < dom.card)
    have h1 := hno kₐ hkₐ
    have h2 := hno (kₐ + 1) h1
    have h3 := hno ((kₐ + 1) + 1) h2
    have huniv : Finset.univ ⊆ dom := fun j _ ↦ by
      rcases fin_four_cases kₐ with rfl | rfl | rfl | rfl <;>
        rcases fin_four_cases j with rfl | rfl | rfl | rfl <;> simp_all
    have h4 := Finset.card_le_card huniv
    simp at h4
    change dom.card = 2 at hdom2
    omega
  obtain ⟨c₁, hc₁⟩ := (Finset.mem_filter.mp hk_dom).2
  have hp2 : 2 ≤ p := hc₁.trans ((Finset.card_le_univ _).trans (by simp))
  obtain ⟨c₂, hc₂⟩ := exists_other_fin hr2 c₁
  have hk1_mem : k + 1 ∈ Finset.univ \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk1_not⟩
  rw [card_eq_sum_layerTotal B, ← Finset.sum_sdiff (Finset.subset_univ dom)]
  by_cases hlt_r : layerTotal B (k + 1) ≤ r - 1
  · have hs_dom : ∑ j ∈ dom, layerTotal B j ≤ 2 * p :=
      (Finset.sum_le_sum hdom_le).trans (by rw [Finset.sum_const, hdom2, smul_eq_mul])
    have hs_mix : ∑ j ∈ Finset.univ \ dom, layerTotal B j ≤ 2 * r - 1 := by
      rw [← Finset.add_sum_erase (Finset.univ \ dom) (fun j ↦ layerTotal B j) hk1_mem]
      have her : ∑ j ∈ (Finset.univ \ dom).erase (k + 1), layerTotal B j ≤ 1 * r :=
        (Finset.sum_le_sum fun j hj ↦ hmix_le j (Finset.mem_of_mem_erase hj)).trans
          (by rw [Finset.sum_const, Finset.card_erase_of_mem hk1_mem, hcdiff_eq, smul_eq_mul])
      omega
    omega
  · have hc₂_pos : 1 ≤ (layerSlice B c₂ (k + 1)).card := by
      by_contra h0
      have hc₂_zero : (layerSlice B c₂ (k + 1)).card = 0 := by omega
      have htot_le : layerTotal B (k + 1) ≤ r - 1 := by
        rw [layerTotal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₂), hc₂_zero,
          zero_add]
        refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun c _ ↦ ?_).trans (by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₂), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one])
        by_contra hgt
        exact hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, by omega⟩⟩)
      omega
    have hk_le : layerTotal B k ≤ p - 1 := by
      have hadj : (cycleGraph 4).Adj k (k + 1) := by fin_cases k <;> decide
      have hsum_le := inter_layer_card_add_le hB hc₂.symm hadj
      rw [dominated_layerTotal_eq hB hc₁]
      omega
    have hs_dom : ∑ j ∈ dom, layerTotal B j ≤ 2 * p - 1 := by
      rw [← Finset.add_sum_erase dom (fun j ↦ layerTotal B j) hk_dom]
      have her : ∑ j ∈ dom.erase k, layerTotal B j ≤ 1 * p :=
        (Finset.sum_le_sum fun j hj ↦ hdom_le j (Finset.mem_of_mem_erase hj)).trans
          (by rw [Finset.sum_const, Finset.card_erase_of_mem hk_dom, hdom2, smul_eq_mul])
      omega
    have hs_mix : ∑ j ∈ Finset.univ \ dom, layerTotal B j ≤ 2 * r :=
      (Finset.sum_le_sum hmix_le).trans (by rw [Finset.sum_const, hcdiff_eq, smul_eq_mul])
    omega

private theorem dom_card_four_lt {r p : ℕ}
    {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : (layerGraph r p).IsIndepSet (B : Set _))
    (hmix : ¬ ∃ c₀ : Fin r, ∀ w ∈ B, w.1 = c₀)
    (hdom4 : (Finset.univ.filter fun k : Fin 4 ↦
      ∃ c : Fin r, 2 ≤ (layerSlice B c k).card).card = 4) :
    B.card ≤ 3 * p - 2 := by
  classical
  let dom : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∃ c : Fin r, 2 ≤ (layerSlice B c k).card
  have huniv : dom = Finset.univ := Finset.eq_univ_of_card dom (by simpa using hdom4)
  choose f hf using fun k : Fin 4 ↦
    (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ k : k ∈ dom)).2
  have hdom_bound : ∀ k : Fin 4, 2 ≤ layerTotal B k ∧ layerTotal B k ≤ p := fun k ↦ by
    rw [dominated_layerTotal_eq hB (hf k)]
    exact ⟨hf k, (Finset.card_le_univ _).trans (by simp)⟩
  obtain ⟨k, hk01⟩ : ∃ k : Fin 4, f (k + 0) ≠ f (k + 1) := by
    by_contra hno
    push Not at hno
    have hconst : ∀ k : Fin 4, f k = f 0 := fun k ↦ by
      have h0 : f 0 = f 1 := by simpa using hno 0
      have h1 : f 1 = f 2 := by simpa using hno 1
      have h2 : f 2 = f 3 := by simpa using hno 2
      rcases fin_four_cases k with rfl | rfl | rfl | rfl
      exacts [rfl, h0.symm, (h0.trans h1).symm, ((h0.trans h1).trans h2).symm]
    refine hmix ⟨f 0, fun w hw ↦ ?_⟩
    by_contra hne
    have hmem : w.2.2 ∈ layerSlice B w.1 w.2.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    rw [dominated_layer_other_empty hB (hf w.2.1) (by rwa [hconst w.2.1])] at hmem
    cases hmem
  have hl01 : layerTotal B (k + 0) + layerTotal B (k + 1) ≤ p :=
    dominated_layerTotal_eq hB (hf (k + 0)) ▸ dominated_layerTotal_eq hB (hf (k + 1)) ▸
      inter_layer_card_add_le hB hk01 (by fin_cases k <;> decide)
  rw [card_eq_sum_layerTotal B, sum_fin_four_shift _ k]
  by_cases hk23 : f (k + 2) = f (k + 3)
  · by_cases hk12 : f (k + 1) = f (k + 2)
    · have hk03 : f (k + 0) ≠ f (k + 3) := fun h ↦ hk01 (h.trans (hk23.symm.trans hk12.symm))
      have hl03 : layerTotal B (k + 0) + layerTotal B (k + 3) ≤ p :=
        dominated_layerTotal_eq hB (hf (k + 0)) ▸ dominated_layerTotal_eq hB (hf (k + 3)) ▸
          inter_layer_card_add_le hB hk03 (by fin_cases k <;> decide)
      have := hdom_bound (k + 0)
      have := hdom_bound (k + 2)
      omega
    · have hl12 : layerTotal B (k + 1) + layerTotal B (k + 2) ≤ p :=
        dominated_layerTotal_eq hB (hf (k + 1)) ▸ dominated_layerTotal_eq hB (hf (k + 2)) ▸
          inter_layer_card_add_le hB hk12 (by fin_cases k <;> decide)
      have := hdom_bound (k + 1)
      have := hdom_bound (k + 3)
      omega
  · have hl23 : layerTotal B (k + 2) + layerTotal B (k + 3) ≤ p :=
      dominated_layerTotal_eq hB (hf (k + 2)) ▸ dominated_layerTotal_eq hB (hf (k + 3)) ▸
        inter_layer_card_add_le hB hk23 (by fin_cases k <;> decide)
    have := hdom_bound (k + 0)
    omega

/-- **Equality characterization for extremal mixed independent sets (`DML-Template.tex:349-350`,
Figure 3.1)**: for `r ∈ {2, 3}` and `p ≥ 5`, any mixed independent set `B` in
`K_r ⊗ (C_4 □ K_p)` attaining `B.card = 3 * p + (r - 2)` has a unique dominant fiber
`c₀ : Fin r` saturating some layer `k₀ : Fin 4`, omitting a single coordinate `v : Fin p` in
the adjacent layers `k₀ + 1` and `k₀ + 3`, and selecting `(c, (k₀ + 2, v))` in the
opposite mixed layer `k₀ + 2` for every fiber `c : Fin r`. -/
theorem eq_extremal_of_tensorProd_boxProd_indep_card_eq {r p : ℕ} (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hp5 : 5 ≤ p) {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : ((⊤ : SimpleGraph (Fin r)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _))
    (hmix : ¬ ∃ c₀ : Fin r, ∀ w ∈ B, w.1 = c₀) (hcard : B.card = 3 * p + (r - 2)) :
    ∃ (c₀ : Fin r) (k₀ : Fin 4) (v : Fin p),
      ∀ w : Fin r × (Fin 4 × Fin p),
        w ∈ B ↔
          (w.1 = c₀ ∧ (w.2.1 = k₀ ∨ ((w.2.1 = k₀ + 1 ∨ w.2.1 = k₀ + 3) ∧ w.2.2 ≠ v))) ∨
            (w.2.1 = k₀ + 2 ∧ w.2.2 = v) := by
  classical
  let dom : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∃ c : Fin r, 2 ≤ (layerSlice B c k).card
  have hdom_le : ∀ k ∈ dom, layerTotal B k ≤ p := fun k hk ↦ by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hk).2
    rw [dominated_layerTotal_eq hB hc]
    exact (Finset.card_le_univ _).trans (by simp)
  have hmix_le : ∀ k ∈ Finset.univ \ dom, layerTotal B k ≤ r := fun k hk ↦
    mixed_layerTotal_le B fun h ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have hcard_dom : dom.card ≤ 4 := (Finset.card_le_univ dom).trans (by simp)
  have hcdiff_eq : (Finset.univ \ dom).card = 4 - dom.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ dom),
      Finset.card_univ, Fintype.card_fin]
  have hdom3 : dom.card = 3 := by
    rcases (by omega : dom.card ≤ 1 ∨ dom.card = 2 ∨ dom.card = 4 ∨ dom.card = 3) with
      hd1 | hd2 | hd4 | hd3
    · exfalso
      rw [card_eq_sum_layerTotal B, ← Finset.sum_sdiff (Finset.subset_univ dom)] at hcard
      have hs1 := (Finset.sum_le_sum hmix_le).trans (by rw [Finset.sum_const, hcdiff_eq,
        smul_eq_mul])
      have hs2 := (Finset.sum_le_sum hdom_le).trans (by rw [Finset.sum_const, smul_eq_mul])
      rcases (by omega : dom.card = 0 ∨ dom.card = 1) with h0 | h1 <;>
        [rw [h0] at hs1 hs2; rw [h1] at hs1 hs2] <;> omega
    · have := dom_card_two_lt hr2 hB hd2; omega
    · have := dom_card_four_lt hB hmix hd4; omega
    · exact hd3
  obtain ⟨k₂, hk₂_eq⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ dom).card = 1)
  have hk₂_not : k₂ ∉ dom := (Finset.mem_sdiff.mp (hk₂_eq ▸ Finset.mem_singleton_self k₂)).2
  have hdom_shift : ∀ i : Fin 4, i ≠ 0 → k₂ + i ∈ dom := fun i hi ↦ by
    by_contra hnot
    have hm : k₂ + i ∈ Finset.univ \ dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    exact hi (add_left_cancel ((Finset.mem_singleton.mp (hk₂_eq ▸ hm)).trans (add_zero k₂).symm))
  obtain ⟨c₁, hc₁⟩ := (Finset.mem_filter.mp (hdom_shift 1 (by decide))).2
  obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp (hdom_shift 2 (by decide))).2
  obtain ⟨c₃, hc₃⟩ := (Finset.mem_filter.mp (hdom_shift 3 (by decide))).2
  have hsame_dom : c₁ = c₀ ∧ c₀ = c₃ := by
    by_contra hneq
    have hl_mix : layerTotal B (k₂ + 0) ≤ r := (add_zero k₂).symm ▸
      mixed_layerTotal_le B fun h ↦ hk₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [card_eq_sum_layerTotal B, sum_fin_four_shift _ k₂] at hcard
    rcases not_and_or.mp hneq with h10 | h03
    · have := dominated_layerTotal_eq hB hc₁ ▸ dominated_layerTotal_eq hB hc₀ ▸
        inter_layer_card_add_le hB h10 (by fin_cases k₂ <;> decide)
      have := hdom_le (k₂ + 3) (hdom_shift 3 (by decide))
      omega
    · have := dominated_layerTotal_eq hB hc₀ ▸ dominated_layerTotal_eq hB hc₃ ▸
        inter_layer_card_add_le hB h03 (by fin_cases k₂ <;> decide)
      have := hdom_le (k₂ + 1) (hdom_shift 1 (by decide))
      omega
  rcases hsame_dom with ⟨rfl, rfl⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀ : Fin 4, k₂ = k₀ + 2 := ⟨k₂ + 2, by fin_cases k₂ <;> decide⟩
  have hk₀_0 : k₀ + 2 + 2 = k₀ := by fin_cases k₀ <;> decide
  have hk₀_1 : k₀ + 1 = k₀ + 2 + 3 := by fin_cases k₀ <;> decide
  have hk₀_3 : k₀ + 3 = k₀ + 2 + 1 := by fin_cases k₀ <;> decide
  have hc₀_0 : 2 ≤ (layerSlice B c₁ k₀).card := hk₀_0 ▸ hc₀
  have hc₀_1 : 2 ≤ (layerSlice B c₁ (k₀ + 1)).card := hk₀_1 ▸ hc₃
  have hc₀_3 : 2 ≤ (layerSlice B c₁ (k₀ + 3)).card := hk₀_3 ▸ hc₁
  have hk₀2_not : k₀ + 2 ∉ dom := hk₂_not
  obtain ⟨w_out, hw_outB, hw_out_ne⟩ : ∃ w ∈ B, w.1 ≠ c₁ := by
    by_contra hno
    push Not at hno
    exact hmix ⟨c₁, hno⟩
  have hw_out_k : w_out.2.1 = k₀ + 2 := by
    have hmem : w_out.2.2 ∈ layerSlice B w_out.1 (k₀ + (w_out.2.1 - k₀)) := by
      rw [add_sub_cancel]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_outB⟩
    rcases fin_four_cases (w_out.2.1 - k₀) with h0 | h1 | h2 | h3
    · rw [h0, add_zero, dominated_layer_other_empty hB hc₀_0 hw_out_ne] at hmem
      cases hmem
    · rw [h1, dominated_layer_other_empty hB hc₀_1 hw_out_ne] at hmem
      cases hmem
    · rw [← h2, add_sub_cancel]
    · rw [h3, dominated_layer_other_empty hB hc₀_3 hw_out_ne] at hmem
      cases hmem
  let c' : Fin r := w_out.1
  have hc'_ne : c' ≠ c₁ := hw_out_ne
  have hc'_pos : 1 ≤ (layerSlice B c' (k₀ + 2)).card :=
    Finset.card_pos.mpr ⟨w_out.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_out_k ▸ hw_outB⟩⟩
  have hadj12 : (cycleGraph 4).Adj (k₀ + 1) (k₀ + 2) := by fin_cases k₀ <;> decide
  have hadj32 : (cycleGraph 4).Adj (k₀ + 3) (k₀ + 2) := by fin_cases k₀ <;> decide
  have hs0_le : (layerSlice B c₁ k₀).card ≤ p := (Finset.card_le_univ _).trans (by simp)
  have hs1_le : (layerSlice B c₁ (k₀ + 1)).card ≤ p - 1 := by
    have := inter_layer_card_add_le hB hc'_ne.symm hadj12
    omega
  have hs3_le : (layerSlice B c₁ (k₀ + 3)).card ≤ p - 1 := by
    have := inter_layer_card_add_le hB hc'_ne.symm hadj32
    omega
  have hl2_le : layerTotal B (k₀ + 2) ≤ r :=
    mixed_layerTotal_le B fun h ↦ hk₀2_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsum_eq : B.card = (layerSlice B c₁ k₀).card + (layerSlice B c₁ (k₀ + 1)).card +
      layerTotal B (k₀ + 2) + (layerSlice B c₁ (k₀ + 3)).card := by
    rw [card_eq_sum_layerTotal B, sum_fin_four_shift _ k₀, add_zero,
      dominated_layerTotal_eq hB hc₀_0, dominated_layerTotal_eq hB hc₀_1,
      dominated_layerTotal_eq hB hc₀_3]
  have hs0_eq : (layerSlice B c₁ k₀).card = p := by omega
  have hs1_eq : (layerSlice B c₁ (k₀ + 1)).card = p - 1 := by omega
  have hs3_eq : (layerSlice B c₁ (k₀ + 3)).card = p - 1 := by omega
  have hl2_eq : layerTotal B (k₀ + 2) = r := by omega
  have hslice2_card : ∀ c : Fin r, (layerSlice B c (k₀ + 2)).card = 1 := fun c ↦ by
    have hle1 : ∀ d : Fin r, (layerSlice B d (k₀ + 2)).card ≤ 1 := fun d ↦ by
      by_contra hgt
      exact hk₀2_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, by omega⟩⟩)
    by_contra hne1
    have h0 : (layerSlice B c (k₀ + 2)).card = 0 := by have := hle1 c; omega
    have htot : layerTotal B (k₀ + 2) ≤ r - 1 := by
      rw [layerTotal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c), h0, zero_add]
      exact (Finset.sum_le_sum fun d _ ↦ hle1 d).trans (by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one])
    omega
  obtain ⟨v, hv_c₁⟩ := Finset.card_eq_one.mp (hslice2_card c₁)
  have hv_mem_c₁ : v ∈ layerSlice B c₁ (k₀ + 2) := hv_c₁ ▸ Finset.mem_singleton_self v
  have hslice2_all : ∀ c : Fin r, layerSlice B c (k₀ + 2) = {v} := fun c ↦ by
    by_cases hc : c = c₁
    · exact hc ▸ hv_c₁
    · obtain ⟨vc, hvc⟩ := Finset.card_eq_one.mp (hslice2_card c)
      have heq : vc = v := intra_layer_eq hB hc (hvc ▸ Finset.mem_singleton_self vc) hv_mem_c₁
      exact heq ▸ hvc
  have hs0_univ : layerSlice B c₁ k₀ = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hs0_eq)
  have hv_c' : (c', (k₀ + 2, v)) ∈ B := by
    have hmem : v ∈ layerSlice B c' (k₀ + 2) := hslice2_all c' ▸ Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp hmem).2
  have hs1_erase : layerSlice B c₁ (k₀ + 1) = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ Finset.mem_erase.mpr ⟨fun hbv ↦ ?_,
      Finset.mem_univ _⟩) (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin, hs1_eq])
    subst hbv
    refine hB (Finset.mem_filter.mp hb).2 hv_c' (fun h ↦ hc'_ne.symm (congrArg Prod.fst h)) ?_
    rw [tensorProd_adj, top_adj, boxProd_adj]
    exact ⟨hc'_ne.symm, Or.inl ⟨hadj12, rfl⟩⟩
  have hs3_erase : layerSlice B c₁ (k₀ + 3) = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ Finset.mem_erase.mpr ⟨fun hbv ↦ ?_,
      Finset.mem_univ _⟩) (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin, hs3_eq])
    subst hbv
    refine hB (Finset.mem_filter.mp hb).2 hv_c' (fun h ↦ hc'_ne.symm (congrArg Prod.fst h)) ?_
    rw [tensorProd_adj, top_adj, boxProd_adj]
    exact ⟨hc'_ne.symm, Or.inl ⟨hadj32, rfl⟩⟩
  have hk_cases : ∀ k : Fin 4, k = k₀ ∨ k = k₀ + 1 ∨ k = k₀ + 2 ∨ k = k₀ + 3 := by
    fin_cases k₀ <;> intro k <;> fin_cases k <;> decide
  refine ⟨c₁, k₀, v, fun ⟨c, k, b⟩ ↦ ?_⟩
  have hmem_slice : (c, (k, b)) ∈ B ↔ b ∈ layerSlice B c k :=
    ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
  rw [hmem_slice]
  rcases hk_cases k with hk | hk | hk | hk
  · rw [hk]
    have hrhs : ((c = c₁ ∧ (k₀ = k₀ ∨ ((k₀ = k₀ + 1 ∨ k₀ = k₀ + 3) ∧ b ≠ v))) ∨
        (k₀ = k₀ + 2 ∧ b = v)) ↔ c = c₁ := by fin_cases k₀ <;> simp
    rw [hrhs]
    by_cases hc : c = c₁
    · subst hc; rw [hs0_univ]; simp
    · rw [dominated_layer_other_empty hB hc₀_0 hc]; simp [hc]
  · rw [hk]
    have hrhs : ((c = c₁ ∧ (k₀ + 1 = k₀ ∨ ((k₀ + 1 = k₀ + 1 ∨ k₀ + 1 = k₀ + 3) ∧ b ≠ v))) ∨
        (k₀ + 1 = k₀ + 2 ∧ b = v)) ↔ c = c₁ ∧ b ≠ v := by fin_cases k₀ <;> simp
    rw [hrhs]
    by_cases hc : c = c₁
    · subst hc; rw [hs1_erase]; simp
    · rw [dominated_layer_other_empty hB hc₀_1 hc]; simp [hc]
  · rw [hk]
    have hrhs : ((c = c₁ ∧ (k₀ + 2 = k₀ ∨ ((k₀ + 2 = k₀ + 1 ∨ k₀ + 2 = k₀ + 3) ∧ b ≠ v))) ∨
        (k₀ + 2 = k₀ + 2 ∧ b = v)) ↔ b = v := by fin_cases k₀ <;> simp
    rw [hrhs, hslice2_all c, Finset.mem_singleton]
  · rw [hk]
    have hrhs : ((c = c₁ ∧ (k₀ + 3 = k₀ ∨ ((k₀ + 3 = k₀ + 1 ∨ k₀ + 3 = k₀ + 3) ∧ b ≠ v))) ∨
        (k₀ + 3 = k₀ + 2 ∧ b = v)) ↔ c = c₁ ∧ b ≠ v := by fin_cases k₀ <;> simp
    rw [hrhs]
    by_cases hc : c = c₁
    · subst hc; rw [hs3_erase]; simp
    · rw [dominated_layer_other_empty hB hc₀_3 hc]; simp [hc]

/-- Bidirectional equality characterization for extremal mixed independent sets on
`K_r ⊗ (C_4 □ K_p)` (`2 ≤ r ≤ 3`, `5 ≤ p`): a mixed independent set `B` satisfies
`B.card = 3 * p + (r - 2)` if and only if some dominant fiber `c₀ : Fin r` saturates a layer
`k₀ : Fin 4`, omits a single coordinate `v : Fin p` in `k₀ + 1` and `k₀ + 3`, and every fiber
selects `v` in layer `k₀ + 2`. -/
theorem tensorProd_boxProd_indep_card_eq_iff {r p : ℕ} (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hp5 : 5 ≤ p) {B : Finset (Fin r × (Fin 4 × Fin p))}
    (hB : ((⊤ : SimpleGraph (Fin r)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _))
    (hmix : ¬ ∃ c₀ : Fin r, ∀ w ∈ B, w.1 = c₀) :
    B.card = 3 * p + (r - 2) ↔
      ∃ (c₀ : Fin r) (k₀ : Fin 4) (v : Fin p),
        ∀ w : Fin r × (Fin 4 × Fin p),
          w ∈ B ↔
            (w.1 = c₀ ∧ (w.2.1 = k₀ ∨ ((w.2.1 = k₀ + 1 ∨ w.2.1 = k₀ + 3) ∧ w.2.2 ≠ v))) ∨
              (w.2.1 = k₀ + 2 ∧ w.2.2 = v) := by
  refine ⟨eq_extremal_of_tensorProd_boxProd_indep_card_eq hr2 hr3 hp5 hB hmix, ?_⟩
  rintro ⟨c₀, k₀, v, hspec⟩
  let P₁ : Finset (Fin 4 × Fin p) := ({k₀} : Finset (Fin 4)) ×ˢ Finset.univ
  let P₂ : Finset (Fin 4 × Fin p) := ({k₀ + 1, k₀ + 3} : Finset (Fin 4)) ×ˢ Finset.univ.erase v
  let P₃ : Finset (Fin 4 × Fin p) := ({k₀ + 2} : Finset (Fin 4)) ×ˢ ({v} : Finset (Fin p))
  have hEq : B = ({c₀} ×ˢ (P₁ ∪ P₂)) ∪ (Finset.univ ×ˢ P₃) := by
    ext ⟨c, k, b⟩
    rw [hspec]
    simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  have hdisj12 : Disjoint ({k₀} : Finset (Fin 4)) {k₀ + 1, k₀ + 3} := by
    fin_cases k₀ <;> decide
  have hdisj13 : Disjoint ({k₀} : Finset (Fin 4)) {k₀ + 2} := by
    fin_cases k₀ <;> decide
  have hdisj23 : Disjoint ({k₀ + 1, k₀ + 3} : Finset (Fin 4)) {k₀ + 2} := by
    fin_cases k₀ <;> decide
  have hpair_card : ({k₀ + 1, k₀ + 3} : Finset (Fin 4)).card = 2 := by
    fin_cases k₀ <;> decide
  have hd0 : Disjoint (({c₀} : Finset (Fin r)) ×ˢ (P₁ ∪ P₂)) (Finset.univ ×ˢ P₃) :=
    disjoint_prod_right (Finset.disjoint_union_left.mpr
      ⟨disjoint_prod_left hdisj13, disjoint_prod_left hdisj23⟩)
  rw [hEq, Finset.card_union_of_disjoint hd0, Finset.card_product,
    Finset.card_union_of_disjoint (disjoint_prod_left hdisj12)]
  simp only [P₃, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hpair_card]
  omega

/-- **Equality characterization on `K_3 ⊗ (C_4 □ K_p)` (`5 ≤ p`)**: any three-fiber
independent set `B` of cardinality `3 * p + 1` has a unique dominant fiber `c₀ : Fin 3`
saturating some layer `k₀ : Fin 4`, omitting a single coordinate `v : Fin p` in `k₀ + 1` and
`k₀ + 3`, and selecting `(c, (k₀ + 2, v))` in layer `k₀ + 2` for every `c : Fin 3`. -/
theorem tensorProd_fin_three_boxProd_eq_extremal_of_card_eq {p : ℕ} (hp5 : 5 ≤ p)
    {B : Finset (Fin 3 × (Fin 4 × Fin p))}
    (hB : ((⊤ : SimpleGraph (Fin 3)).tensorProd
      ((cycleGraph 4) □ (⊤ : SimpleGraph (Fin p)))).IsIndepSet (B : Set _))
    (hall : ∀ c : Fin 3, ∃ w ∈ B, w.1 = c) (hcard : B.card = 3 * p + 1) :
    ∃ (c₀ : Fin 3) (k₀ : Fin 4) (v : Fin p),
      ∀ w : Fin 3 × (Fin 4 × Fin p),
        w ∈ B ↔
          (w.1 = c₀ ∧ (w.2.1 = k₀ ∨ ((w.2.1 = k₀ + 1 ∨ w.2.1 = k₀ + 3) ∧ w.2.2 ≠ v))) ∨
            (w.2.1 = k₀ + 2 ∧ w.2.2 = v) := by
  refine eq_extremal_of_tensorProd_boxProd_indep_card_eq (by decide) (by decide) hp5 hB ?_ hcard
  rintro ⟨c₀, hc₀⟩
  obtain ⟨w, hw, hw_eq⟩ := hall (c₀ + 1)
  have h := (hc₀ w hw).symm.trans hw_eq
  fin_cases c₀ <;> exact absurd h (by decide)

/-- **Equality characterization for extremal two-class mixed independent sets
(`DML-Template.tex:349-350`)**: on the induced subgraph
`(gpGraph p).induce (principalClass p i ∪ principalClass p j)` (`p ≥ 5` prime, `i ≠ j`), any
independent set `A` meeting both `principalClass p i` and `principalClass p j` with
`A.card = 3 * p` has a unique dominant fiber `c₀ : Fin 2` saturating some layer `k₀ : Fin 4`
under `gpGraphInducePrincipalClassIso`, omitting a single coordinate `v : Fin p` in `k₀ + 1`
and `k₀ + 3`, and selecting `(c, (k₀ + 2, v))` in layer `k₀ + 2` for both `c : Fin 2`. -/
theorem gpGraph_two_classes_eq_extremal_of_card_eq {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j)
    {A : Finset ↑(principalClass p i ∪ principalClass p j)}
    (hA : ((gpGraph p).induce (principalClass p i ∪ principalClass p j)).IsIndepSet (A : Set _))
    (hi : ∃ u ∈ A, (u : ZMod (12 * p)) ∈ principalClass p i)
    (hj : ∃ u ∈ A, (u : ZMod (12 * p)) ∈ principalClass p j)
    (hcard : A.card = 3 * p) :
    ∃ (c₀ : Fin 2) (k₀ : Fin 4) (v : Fin p),
      ∀ u : ↑(principalClass p i ∪ principalClass p j),
        u ∈ A ↔
          let w := gpGraphInducePrincipalClassIso hp hp5 hij u
          (w.1 = c₀ ∧ (w.2.1 = k₀ ∨ ((w.2.1 = k₀ + 1 ∨ w.2.1 = k₀ + 3) ∧ w.2.2 ≠ v))) ∨
            (w.2.1 = k₀ + 2 ∧ w.2.2 = v) := by
  let e := gpGraphInducePrincipalClassIso hp hp5 hij
  let emb : ↑(principalClass p i ∪ principalClass p j) ↪ Fin 2 × (Fin 4 × Fin p) :=
    e.toEquiv.toEmbedding
  let B : Finset (Fin 2 × (Fin 4 × Fin p)) := A.map emb
  have hB : (layerGraph 2 p).IsIndepSet (B : Set _) := by
    intro w₁ hw₁ w₂ hw₂ hne hadj
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hw₂
    exact hA hu₁ hu₂ (fun h ↦ hne (congrArg emb h)) (e.map_rel_iff.mp hadj)
  have hmix : ¬ ∃ c₀ : Fin 2, ∀ w ∈ B, w.1 = c₀ := by
    rintro ⟨c₀, hc₀⟩
    obtain ⟨uᵢ, huᵢ, hxi⟩ := hi
    obtain ⟨uⱼ, huⱼ, hxj⟩ := hj
    have h0 : (e uᵢ).1 = 0 := (gpGraphInducePrincipalClassIso_fst_eq_zero_iff hp hp5 hij uᵢ).mpr hxi
    have h1 : (e uⱼ).1 = 1 := (gpGraphInducePrincipalClassIso_fst_eq_one_iff hp hp5 hij uⱼ).mpr hxj
    have hcᵢ := (hc₀ (emb uᵢ) (Finset.mem_map_of_mem emb huᵢ)).symm.trans h0
    have hcⱼ := (hc₀ (emb uⱼ) (Finset.mem_map_of_mem emb huⱼ)).symm.trans h1
    fin_cases c₀
    · exact absurd hcⱼ (by decide)
    · exact absurd hcᵢ (by decide)
  obtain ⟨c₀, k₀, v, hspec⟩ :=
    eq_extremal_of_tensorProd_boxProd_indep_card_eq (by decide) (by decide) hp5 hB hmix
      (by rw [Finset.card_map, hcard, Nat.sub_self, Nat.add_zero])
  refine ⟨c₀, k₀, v, fun u ↦ ?_⟩
  have hmem : u ∈ A ↔ emb u ∈ B :=
    ⟨fun hu ↦ Finset.mem_map_of_mem emb hu, fun h ↦ by
      obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp h
      exact e.injective heq ▸ hu'⟩
  exact hmem.trans (hspec (emb u))

/-! ### 2. Two-Class Mixed Independent Sets in `gpGraph p` -/

/-- Any independent set `A` of `gpGraph p` (`p ≥ 5` prime) in `C_i ∪ C_j` (`i ≠ j`) meeting both
`C_i` and `C_j` satisfies `A.card ≤ 3 * p`. -/
theorem gpGraph_indep_card_le_three_mul_of_two_classes {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))))
    (hsub : (A : Set (ZMod (12 * p))) ⊆ principalClass p i ∪ principalClass p j)
    (hi : ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty)
    (hj : ((A : Set (ZMod (12 * p))) ∩ principalClass p j).Nonempty) : A.card ≤ 3 * p := by
  let e := gpGraphInducePrincipalClassIso hp hp5 hij
  let B : Finset (Fin 2 × (Fin 4 × Fin p)) :=
    Finset.univ.filter fun w ↦ (e.symm w : ZMod (12 * p)) ∈ A
  have hcard : A.card = B.card := (Finset.card_bij (fun w _ ↦ (e.symm w : ZMod (12 * p)))
    (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ heq ↦ e.symm.injective (Subtype.ext heq)) fun x hx ↦
      ⟨e ⟨x, hsub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩,
        by simp⟩).symm
  have hB_indep : (layerGraph 2 p).IsIndepSet (B : Set _) :=
    fun _ hw₁ _ hw₂ hne hadj ↦ hA (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
      (fun h ↦ hne (e.symm.injective (Subtype.ext h))) (e.symm.map_rel_iff.mpr hadj)
  obtain ⟨x, hxA, hxi⟩ := hi; obtain ⟨y, hyA, hyj⟩ := hj; rw [hcard]
  exact tensorProd_fin_two_boxProd_indep_card_le hp5 hB_indep
    ⟨e ⟨x, Or.inl hxi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxA⟩,
      (gpGraphInducePrincipalClassIso_fst_eq_zero_iff hp hp5 hij ⟨x, Or.inl hxi⟩).mpr hxi⟩
    ⟨e ⟨y, Or.inr hyj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyA⟩,
      (gpGraphInducePrincipalClassIso_fst_eq_one_iff hp hp5 hij ⟨y, Or.inr hyj⟩).mpr hyj⟩

/-- Sharpness of the two-class bound in `gpGraph p` (`p ≥ 5` prime, `i ≠ j`). -/
theorem exists_gpGraph_indep_card_eq_three_mul_two_classes {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) {i j : Fin 3} (hij : i ≠ j) :
    ∃ A : Finset (ZMod (12 * p)), (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))) ∧
      (A : Set (ZMod (12 * p))) ⊆ principalClass p i ∪ principalClass p j ∧
      ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty ∧
      ((A : Set (ZMod (12 * p))) ∩ principalClass p j).Nonempty ∧ A.card = 3 * p := by
  let e := gpGraphInducePrincipalClassIso hp hp5 hij
  let emb : (Fin 2 × (Fin 4 × Fin p)) ↪ ZMod (12 * p) :=
    ⟨fun w ↦ (e.symm w : ZMod (12 * p)), Subtype.val_injective.comp e.symm.injective⟩
  obtain ⟨B₀, hB₀, ⟨w₀, hw₀, e₀⟩, ⟨w₁, hw₁, e₁⟩, hcard⟩ :=
    exists_tensorProd_fin_two_boxProd_indep_card_eq hp5
  refine ⟨B₀.map emb, fun x hx y hy hne hadj ↦ ?_, fun x hx ↦ ?_, ?_, ?_,
    by rw [Finset.card_map, hcard]⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hy
    exact hB₀ hu₁ hu₂ (fun h ↦ hne (congrArg emb h)) (e.symm.map_rel_iff.mp hadj)
  · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx; exact (e.symm w).2
  · exact ⟨emb w₀, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb hw₀),
      (gpGraphInducePrincipalClassIso_fst_eq_zero_iff hp hp5 hij (e.symm w₀)).mp (by simp [e, e₀])⟩
  · exact ⟨emb w₁, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb hw₁),
      (gpGraphInducePrincipalClassIso_fst_eq_one_iff hp hp5 hij (e.symm w₁)).mp (by simp [e, e₁])⟩

/-- Computable decidability of `((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty`. -/
scoped instance instDecidableNonemptyInterPrincipalClass {p : ℕ} (A : Finset (ZMod (12 * p)))
    (i : Fin 3) : Decidable (((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty) :=
  decidable_of_iff (∃ x ∈ A, x.val % 3 = i.val) (by simp [Set.Nonempty])

/-- Any independent set `A` of `gpGraph p` (`p ≥ 5` prime) intersecting exactly two principal
classes satisfies `A.card ≤ 3 * p`. -/
theorem gpGraph_indep_card_le_three_mul_of_filter_card_eq_two {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))))
    (h2 : (Finset.univ.filter fun i : Fin 3 ↦
      ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty).card = 2) :
    A.card ≤ 3 * p := by
  let S : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦
    ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty
  obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp h2
  have hi : ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty := by
    have hmem : i ∈ S := by rw [show S = {i, j} from hSij]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hj : ((A : Set (ZMod (12 * p))) ∩ principalClass p j).Nonempty := by
    have hmem : j ∈ S := by rw [show S = {i, j} from hSij]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hsub : (A : Set (ZMod (12 * p))) ⊆ principalClass p i ∪ principalClass p j := by
    intro x hx
    let k : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
    have hxk : x ∈ principalClass p k := mem_principalClass_mod p x
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hx, hxk⟩⟩
    rw [show S = {i, j} from hSij, Finset.mem_insert, Finset.mem_singleton] at hkS
    rcases hkS with rfl | rfl
    · exact Or.inl hxk
    · exact Or.inr hxk
  exact gpGraph_indep_card_le_three_mul_of_two_classes hp hp5 hij hA hsub hi hj

/-- Sharpness of the two-class bound in `gpGraph p` (`p ≥ 5` prime): there exists an independent
set `A` intersecting exactly two principal classes with `A.card = 3 * p`. -/
theorem exists_gpGraph_indep_card_eq_three_mul_of_filter_card_eq_two {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ A : Finset (ZMod (12 * p)),
      (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))) ∧
      (Finset.univ.filter fun i : Fin 3 ↦
        ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty).card = 2 ∧
      A.card = 3 * p := by
  obtain ⟨A, hA, hsub, h0, h1, hcard⟩ :=
    exists_gpGraph_indep_card_eq_three_mul_two_classes hp hp5 (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨A, hA, ?_, hcard⟩
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
      ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ h1⟩
    · constructor
      · rintro ⟨x, hxA, hx2⟩
        rcases hsub hxA with hx0 | hx1
        · exact False.elim (Set.disjoint_left.mp
            (disjoint_principalClass (by decide : (2 : Fin 3) ≠ 0)) hx2 hx0)
        · exact False.elim (Set.disjoint_left.mp
            (disjoint_principalClass (by decide : (2 : Fin 3) ≠ 1)) hx2 hx1)
      · rintro (h | h) <;> exact absurd h (by decide)
  rw [hfilt]
  decide

/-! ### 3. Three-Class Counterexample to `3p + 1` and Sharp `3p + 3` Bound on `gpGraph p` -/

/-- Explicit `3p + 3`-vertex three-class independent set in `gpGraph p` (`p ≥ 5` prime). -/
def threeClassExtremalSet {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    Finset (ZMod (12 * p)) :=
  Finset.univ.filter fun x : ZMod (12 * p) ↦
    ((gpGraphCrtIso hp hp5 x).2.1 = 0 ∧ (gpGraphCrtIso hp hp5 x).2.2 ≠ 0) ∨
      (((gpGraphCrtIso hp hp5 x).2.1 = 1 ∨ (gpGraphCrtIso hp hp5 x).2.1 = 3) ∧
        (gpGraphCrtIso hp hp5 x).2.2 = 0)
/-- Definitional expansion of `threeClassExtremalSet`. -/
theorem threeClassExtremalSet_def {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    threeClassExtremalSet hp hp5 =
      Finset.univ.filter fun x : ZMod (12 * p) ↦
        ((gpGraphCrtIso hp hp5 x).2.1 = 0 ∧ (gpGraphCrtIso hp hp5 x).2.2 ≠ 0) ∨
          (((gpGraphCrtIso hp hp5 x).2.1 = 1 ∨ (gpGraphCrtIso hp hp5 x).2.1 = 3) ∧
            (gpGraphCrtIso hp hp5 x).2.2 = 0) := by rfl
/-- Membership characterization for `threeClassExtremalSet`. -/
@[simp, grind =]
theorem mem_threeClassExtremalSet_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {x : ZMod (12 * p)} :
    x ∈ threeClassExtremalSet hp hp5 ↔
      ((gpGraphCrtIso hp hp5 x).2.1 = 0 ∧ (gpGraphCrtIso hp hp5 x).2.2 ≠ 0) ∨
        (((gpGraphCrtIso hp hp5 x).2.1 = 1 ∨ (gpGraphCrtIso hp hp5 x).2.1 = 3) ∧
          (gpGraphCrtIso hp hp5 x).2.2 = 0) := by
  rw [threeClassExtremalSet_def, Finset.mem_filter]; simp
private def crtExtTag (a : ZMod 4) (zb : Bool) : Bool :=
  (decide (a = 0) && !zb) || ((decide (a = 1) || decide (a = 3)) && zb)
private theorem crtExtTag_iff (a : ZMod 4) (zb : Bool) :
    crtExtTag a zb = true ↔ (a = 0 ∧ zb = false) ∨ ((a = 1 ∨ a = 3) ∧ zb = true) := by
  revert a zb; decide
private theorem crtExtTag_no_adj :
    ∀ (a₁ a₂ : ZMod 4) (z₁ z₂ : Bool), crtExtTag a₁ z₁ = true → crtExtTag a₂ z₂ = true →
      (¬ (z₁ = true ∧ z₂ = true) → a₁ - a₂ ≠ 2) ∧
        (z₁ = z₂ → ¬ (a₁ - a₂ = 1 ∨ a₁ - a₂ = 3)) := by decide
/-- `threeClassExtremalSet hp hp5` is an independent set in `gpGraph p`. -/
theorem isIndepSet_threeClassExtremalSet {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).IsIndepSet (threeClassExtremalSet hp hp5 : Set (ZMod (12 * p))) := by
  intro x hx y hy _ hadj; let u := gpGraphCrtIso hp hp5 x; let v := gpGraphCrtIso hp hp5 y
  have hu : crtExtTag u.2.1 (decide (u.2.2 = 0)) = true := by
    rw [crtExtTag_iff]; simpa [u] using (mem_threeClassExtremalSet_iff hp hp5).mp hx
  have hv : crtExtTag v.2.1 (decide (v.2.2 = 0)) = true := by
    rw [crtExtTag_iff]; simpa [v] using (mem_threeClassExtremalSet_iff hp hp5).mp hy
  have hok := crtExtTag_no_adj _ _ _ _ hu hv
  exact (gpCrtGraph_adj.mp ((gpGraphCrtIso hp hp5).map_rel_iff.mpr hadj)).2.elim
    (fun ⟨ha, hb⟩ ↦
      hok.1 (fun ⟨h1, h2⟩ ↦ hb ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)) ha)
    fun ⟨ha, hb⟩ ↦ hok.2 (by dsimp [u, v]; rw [hb]) ha
/-- `threeClassExtremalSet hp hp5` intersects every principal class `principalClass p i`. -/
theorem nonempty_inter_principalClass_threeClassExtremalSet {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (i : Fin 3) :
    ((threeClassExtremalSet hp hp5 : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty :=
  ⟨(gpGraphCrtIso hp hp5).symm ((i.val : ZMod 3), 1, 0),
    by rw [Finset.mem_coe, mem_threeClassExtremalSet_iff]; simp,
    by rw [mem_principalClass_iff_gpGraphCrtIso_fst hp hp5]; simp⟩
/-- `threeClassExtremalSet hp hp5` has exact cardinality `3 * p + 3`. -/
theorem card_threeClassExtremalSet {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (threeClassExtremalSet hp hp5).card = 3 * p + 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := gpGraphCrtIso hp hp5
  let S₁ : Finset (ZMod 4 × ZMod p) := ({0} : Finset (ZMod 4)) ×ˢ Finset.univ.erase 0
  let S₂ : Finset (ZMod 4 × ZMod p) := ({1, 3} : Finset (ZMod 4)) ×ˢ ({0} : Finset (ZMod p))
  have hmemS : ∀ u : ZMod 4 × ZMod p,
      u ∈ S₁ ∪ S₂ ↔ (u.1 = 0 ∧ u.2 ≠ 0) ∨ ((u.1 = 1 ∨ u.1 = 3) ∧ u.2 = 0) := fun ⟨a, b⟩ ↦ by
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
  have hbij : (threeClassExtremalSet hp hp5).card =
      ((Finset.univ : Finset (ZMod 3)) ×ˢ (S₁ ∪ S₂)).card :=
    Finset.card_bij (fun x _ ↦ φ x)
      (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (hmemS (φ x).2).mpr ((mem_threeClassExtremalSet_iff hp hp5).mp hx)⟩)
      (fun _ _ _ _ h ↦ φ.injective h) fun v hv ↦
      ⟨φ.symm v, (mem_threeClassExtremalSet_iff hp hp5).mpr
        (by rw [φ.apply_symm_apply]; exact (hmemS v.2).mp (Finset.mem_product.mp hv).2),
        φ.apply_symm_apply v⟩
  rw [hbij, Finset.card_product, Finset.card_union_of_disjoint (disjoint_prod_left (by decide))]
  simp only [Finset.card_product, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
    (by decide : ({1, 3} : Finset (ZMod 4)).card = 2)]; omega

/-- Counterexample to the literal `3p + 1` three-class bound on `gpGraph p` for primes `p ≥ 5`. -/
theorem not_forall_threeClass_indep_card_le_three_mul_add_one {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∀ A : Finset (ZMod (12 * p)), (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))) →
      (∀ i : Fin 3, ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty) →
      A.card ≤ 3 * p + 1 := fun hall ↦ by
  have hle := hall (threeClassExtremalSet hp hp5) (isIndepSet_threeClassExtremalSet hp hp5)
    (nonempty_inter_principalClass_threeClassExtremalSet hp hp5)
  rw [card_threeClassExtremalSet hp hp5] at hle; omega

/-- Concrete `p = 5` counterexample on `gpGraph 5` (`18 > 3 * 5 + 1 = 16`). -/
theorem gpGraph_five_threeClass_counterexample :
    ∃ A : Finset (ZMod (12 * 5)), (gpGraph 5).IsIndepSet (A : Set (ZMod (12 * 5))) ∧
      (∀ i : Fin 3, ((A : Set (ZMod (12 * 5))) ∩ principalClass 5 i).Nonempty) ∧
      A.card = 18 ∧ 3 * 5 + 1 < A.card := by
  have hp : Nat.Prime 5 := by decide
  exact ⟨threeClassExtremalSet hp le_rfl, isIndepSet_threeClassExtremalSet hp le_rfl,
    nonempty_inter_principalClass_threeClassExtremalSet hp le_rfl,
    by simpa using card_threeClassExtremalSet hp le_rfl,
    by rw [card_threeClassExtremalSet hp le_rfl]; omega⟩

private def crtSameAdj (q₁ q₂ : ZMod 3 × ZMod 4) : Prop :=
  q₁.1 ≠ q₂.1 ∧ (q₁.2 - q₂.2 = 1 ∨ q₁.2 - q₂.2 = 3)
private def crtDiffAdj (q₁ q₂ : ZMod 3 × ZMod 4) : Prop := q₁.1 ≠ q₂.1 ∧ q₁.2 - q₂.2 = 2
private theorem zmod_four_even_or_odd :
    ∀ a : ZMod 4, a ∈ ({0, 2} : Finset (ZMod 4)) ∨ a ∈ ({1, 3} : Finset (ZMod 4)) := by decide
private theorem zmod_four_sub_odd_of_odd_even :
    ∀ a₁ a₂ : ZMod 4, a₁ ∈ ({1, 3} : Finset (ZMod 4)) → a₂ ∈ ({0, 2} : Finset (ZMod 4)) →
      a₁ - a₂ = 1 ∨ a₁ - a₂ = 3 := by decide
private theorem crt_fiber_structure {S : Finset (ZMod 3 × ZMod 4)}
    (hS : ∀ q₁ ∈ S, ∀ q₂ ∈ S, ¬ crtSameAdj q₁ q₂) :
    S.card ≤ 6 ∧ (4 ≤ S.card → (∃ r₀ : ZMod 3, S = {r₀} ×ˢ Finset.univ) ∨
      ((S ⊆ Finset.univ ×ˢ {0, 2} ∨ S ⊆ Finset.univ ×ˢ {1, 3}) ∧
        ∀ r₀ : ZMod 3, ¬ (S ⊆ {r₀} ×ˢ Finset.univ))) := by
  have hrow_c : ∀ r₀ : ZMod 3,
      (({r₀} : Finset (ZMod 3)) ×ˢ (Finset.univ : Finset (ZMod 4))).card = 4 := by decide
  by_cases hpar : S ⊆ Finset.univ ×ˢ {0, 2} ∨ S ⊆ Finset.univ ×ˢ {1, 3}
  · refine ⟨hpar.elim (fun h ↦ (Finset.card_le_card h).trans (by decide))
        (fun h ↦ (Finset.card_le_card h).trans (by decide)), fun h4 ↦ ?_⟩
    by_cases hrow : ∃ r₀ : ZMod 3, S ⊆ {r₀} ×ˢ Finset.univ
    · obtain ⟨r₀, hr₀⟩ := hrow
      exact Or.inl ⟨r₀, Finset.eq_of_subset_of_card_le hr₀ ((hrow_c r₀).trans_le h4)⟩
    · push Not at hrow; exact Or.inr ⟨hpar, hrow⟩
  · obtain ⟨q₁, hq₁S, hq₁E⟩ := Finset.not_subset.mp (not_or.mp hpar).1
    obtain ⟨q₂, hq₂S, hq₂O⟩ := Finset.not_subset.mp (not_or.mp hpar).2
    have hq₁_odd := (zmod_four_even_or_odd q₁.2).resolve_left fun h ↦
      hq₁E (Finset.mem_product.mpr ⟨by simp, h⟩)
    have hq₂_even := (zmod_four_even_or_odd q₂.2).resolve_right fun h ↦
      hq₂O (Finset.mem_product.mpr ⟨by simp, h⟩)
    have hq₁₂_eq : q₁.1 = q₂.1 := by
      by_contra hne
      exact hS q₁ hq₁S q₂ hq₂S ⟨hne, zmod_four_sub_odd_of_odd_even q₁.2 q₂.2 hq₁_odd hq₂_even⟩
    have hsub_row : S ⊆ {q₁.1} ×ˢ Finset.univ := fun q hq ↦
      Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr <| (zmod_four_even_or_odd q.2).elim
        (fun hqe ↦ by
          by_contra hne
          exact hS q₁ hq₁S q hq ⟨Ne.symm hne, zmod_four_sub_odd_of_odd_even q₁.2 q.2 hq₁_odd hqe⟩)
        (fun hqo ↦ by
          by_contra hne; exact hS q hq q₂ hq₂S ⟨fun h ↦ hne (h.trans hq₁₂_eq.symm),
            zmod_four_sub_odd_of_odd_even q.2 q₂.2 hqo hq₂_even⟩), Finset.mem_univ _⟩
    exact ⟨(Finset.card_le_card hsub_row).trans (by rw [hrow_c]; decide), fun h4 ↦
      Or.inl ⟨q₁.1, Finset.eq_of_subset_of_card_le hsub_row ((hrow_c q₁.1).trans_le h4)⟩⟩
private theorem crt_cross_parity_cap_le_one {P : Finset (ZMod 4)}
    (hP : P = {0, 2} ∨ P = {1, 3}) {S T : Finset (ZMod 3 × ZMod 4)} (h4 : 4 ≤ S.card)
    (hSP : S ⊆ Finset.univ ×ˢ P) (hnorow : ∀ r₀ : ZMod 3, ¬ (S ⊆ {r₀} ×ˢ Finset.univ))
    (hdiff : ∀ q₁ ∈ S, ∀ q₂ ∈ T, ¬ crtDiffAdj q₁ q₂) :
    (T ∩ (Finset.univ ×ˢ P)).card ≤ 1 := by
  have hP_add2 : ∀ a ∈ P, a + 2 ∈ P := by rcases hP with rfl | rfl <;> decide
  have hP_pair : ∀ a₁ ∈ P, ∀ a ∈ P, a₁ - a ≠ 2 → a = a₁ := by rcases hP with rfl | rfl <;> decide
  have hrowP_c : ∀ r : ZMod 3, (({r} : Finset (ZMod 3)) ×ˢ P).card = 2 := by
    rcases hP with rfl | rfl <;> decide
  obtain ⟨r₀, hr₀_full⟩ : ∃ r₀ : ZMod 3, ∀ a ∈ P, (r₀, a) ∈ S := by
    by_contra hno; push Not at hno
    have hle1 : ∀ r ∈ (Finset.univ : Finset (ZMod 3)), (S.filter fun q ↦ q.1 = r).card ≤ 1 :=
      fun r _ ↦ by
        obtain ⟨a, haP, haS⟩ := hno r
        refine (Finset.card_le_card (t := (({r} : Finset (ZMod 3)) ×ˢ P).erase (r, a))
          fun q hq ↦ ?_).trans_eq
          (by rw [Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨by simp, haP⟩), hrowP_c])
        rw [Finset.mem_filter] at hq
        exact Finset.mem_erase.mpr ⟨fun heq ↦ haS (heq ▸ hq.1), Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr hq.2, (Finset.mem_product.mp (hSP hq.1)).2⟩⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    have hle3 : S.card ≤ 3 := hsum.trans_le ((Finset.sum_le_sum hle1).trans (by simp [ZMod.card]))
    omega
  obtain ⟨q₁, hq₁S, hq₁_row⟩ := Finset.not_subset.mp (hnorow r₀)
  have hq₁_ne : q₁.1 ≠ r₀ := fun heq ↦ hq₁_row (Finset.mem_product.mpr ⟨by simp [heq], by simp⟩)
  have hq₁_P : q₁.2 ∈ P := (Finset.mem_product.mp (hSP hq₁S)).2
  refine (Finset.card_le_card (t := {(r₀, q₁.2)}) fun q hq ↦ ?_).trans (by simp)
  obtain ⟨hqT, hqUP⟩ := Finset.mem_inter.mp hq
  have hqP : q.2 ∈ P := (Finset.mem_product.mp hqUP).2
  have hr_eq : q.1 = r₀ := by
    by_contra hne
    exact hdiff (r₀, q.2 + 2) (hr₀_full (q.2 + 2) (hP_add2 q.2 hqP)) q hqT ⟨Ne.symm hne, by ring⟩
  exact Finset.mem_singleton.mpr (Prod.ext hr_eq
    (hP_pair q₁.2 hq₁_P q.2 hqP fun h2 ↦ hdiff q₁ hq₁S q hqT ⟨hr_eq ▸ hq₁_ne, h2⟩))

/-- **Sharp mixed independent set bound in `gpGraph p`**: for any prime `p ≥ 5` and any independent
set `A` of `gpGraph p` not contained in a single principal class, `A.card ≤ 3 * p + 3`. -/
theorem gpGraph_indep_card_le_three_mul_add_three_of_mixed {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))))
    (hmix : ¬ ∃ i : Fin 3, (A : Set (ZMod (12 * p))) ⊆ principalClass p i) :
    A.card ≤ 3 * p + 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ := gpGraphCrtIso hp hp5
  let M : ZMod p → Finset (ZMod 3 × ZMod 4) :=
    fun b ↦ Finset.univ.filter fun q : ZMod 3 × ZMod 4 ↦ φ.symm (q.1, q.2, b) ∈ A
  have hA_sum : A.card = ∑ b : ZMod p, (M b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ (φ x).2.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.card_bij (fun x _ ↦ ((φ x).1, (φ x).2.1))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ φ.injective (Prod.ext (Prod.mk.inj h).1
        (Prod.ext (Prod.mk.inj h).2 ((Finset.mem_filter.mp hx₁).2.trans
          (Finset.mem_filter.mp hx₂).2.symm))))
      fun q hq ↦ ⟨φ.symm (q.1, q.2, b),
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, by simp [φ]⟩, by simp [φ]⟩
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.mp hx
    have hφx : φ.symm ((φ x).1, (φ x).2.1, b) = x := by rw [← hxb]; exact φ.symm_apply_apply x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφx.symm ▸ hxA⟩
  have hsame : ∀ b : ZMod p, ∀ q₁ ∈ M b, ∀ q₂ ∈ M b, ¬ crtSameAdj q₁ q₂ :=
    fun _ _ hq₁ _ hq₂ ⟨hne1, ha⟩ ↦ hA (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
      (fun h ↦ hne1 (congrArg (fun z ↦ z.1) (φ.symm.injective.eq_iff.mp h)))
      (φ.symm.map_rel_iff.mpr (gpCrtGraph_adj.mpr ⟨hne1, Or.inr ⟨ha, rfl⟩⟩))
  have hdiff : ∀ {b₁ b₂ : ZMod p}, b₁ ≠ b₂ → ∀ q₁ ∈ M b₁, ∀ q₂ ∈ M b₂, ¬ crtDiffAdj q₁ q₂ :=
    fun hb _ hq₁ _ hq₂ ⟨hne1, ha⟩ ↦ hA (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
      (fun h ↦ hb (congrArg (fun z ↦ z.2.2) (φ.symm.injective.eq_iff.mp h)))
      (φ.symm.map_rel_iff.mpr (gpCrtGraph_adj.mpr ⟨hne1, Or.inl ⟨ha, hb⟩⟩))
  have hle6 : ∀ b : ZMod p, (M b).card ≤ 6 := fun b ↦ (crt_fiber_structure (hsame b)).1
  have hno_full_row : ∀ (b₁ : ZMod p) (r₀ : ZMod 3), M b₁ ≠ {r₀} ×ˢ Finset.univ :=
    fun b₁ r₀ hEq ↦ hmix ⟨⟨r₀.val, ZMod.val_lt r₀⟩, fun x hx ↦ by
      rw [mem_principalClass_iff_gpGraphCrtIso_fst hp hp5, ZMod.natCast_zmod_val]
      have hxM : ((φ x).1, (φ x).2.1) ∈ M (φ x).2.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.symm_apply_apply x).symm ▸ hx⟩
      by_cases hb : (φ x).2.2 = b₁
      · rw [hb, hEq, Finset.mem_product, Finset.mem_singleton] at hxM; exact hxM.1
      · have hmem1 : (r₀, (φ x).2.1 + 2) ∈ M b₁ := by
          rw [hEq, Finset.mem_product, Finset.mem_singleton]; exact ⟨rfl, Finset.mem_univ _⟩
        by_contra hne; exact hdiff (Ne.symm hb) _ hmem1 _ hxM ⟨Ne.symm hne, by ring⟩⟩
  have hbig_struct : ∀ b : ZMod p, 4 ≤ (M b).card →
      (M b ⊆ Finset.univ ×ˢ {0, 2} ∨ M b ⊆ Finset.univ ×ˢ {1, 3}) ∧
        ∀ r₀ : ZMod 3, ¬ (M b ⊆ {r₀} ×ˢ Finset.univ) := fun b hb4 ↦
    ((crt_fiber_structure (hsame b)).2 hb4).resolve_left fun ⟨r₀, hr₀⟩ ↦ hno_full_row b r₀ hr₀
  let Big : Finset (ZMod p) := Finset.univ.filter fun b : ZMod p ↦ 4 ≤ (M b).card
  rw [hA_sum]
  by_cases hBig1 : Big.card ≤ 1
  · obtain ⟨b₁, hb₁_only⟩ : ∃ b₁ : ZMod p, ∀ b : ZMod p, b ≠ b₁ → b ∉ Big := by
      rcases (by omega : Big.card = 0 ∨ Big.card = 1) with h0 | h1
      · exact ⟨0, fun b _ hb ↦ by rw [Finset.card_eq_zero.mp h0] at hb; cases hb⟩
      · obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.mp h1
        exact ⟨b₁, fun b hne hb ↦ hne (Finset.mem_singleton.mp (hb₁ ▸ hb))⟩
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ (M b).card) (Finset.mem_univ b₁)]
    have herase : ∑ b ∈ Finset.univ.erase b₁, (M b).card ≤ (p - 1) * 3 :=
      (Finset.sum_le_sum (g := fun _ ↦ 3) fun b hb ↦ by
        by_contra hgt; exact hb₁_only b (Finset.mem_erase.mp hb).1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, by omega⟩)).trans_eq
        (by simp [Finset.card_erase_of_mem, ZMod.card])
    have := hle6 b₁; omega
  · obtain ⟨b₁, b₂, hb₁, hb₂, hb₁₂⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < Big.card)
    have hb₁4 := (Finset.mem_filter.mp hb₁).2; have hb₂4 := (Finset.mem_filter.mp hb₂).2
    obtain ⟨hpar₁, hnr₁⟩ := hbig_struct b₁ hb₁4; obtain ⟨hpar₂, hnr₂⟩ := hbig_struct b₂ hb₂4
    have hrest_le2 : ∀ b : ZMod p, b ≠ b₁ → b ≠ b₂ → (M b).card ≤ 2 := fun b hbb₁ hbb₂ ↦ by
      have hEO : M b = (M b ∩ (Finset.univ ×ˢ {0, 2})) ∪ (M b ∩ (Finset.univ ×ˢ {1, 3})) := by
        ext q; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨fun hq ↦ (zmod_four_even_or_odd q.2).imp (⟨hq, ·⟩) (⟨hq, ·⟩),
          fun h ↦ h.elim And.left And.left⟩
      rcases hpar₁ with h₁E | h₁O <;> rcases hpar₂ with h₂E | h₂O
      · have hc₂ := crt_cross_parity_cap_le_one (Or.inl rfl) hb₁4 h₁E hnr₁ (hdiff hb₁₂)
        rw [Finset.inter_eq_left.mpr h₂E] at hc₂; omega
      · have hcE := crt_cross_parity_cap_le_one (Or.inl rfl) hb₁4 h₁E hnr₁ (hdiff hbb₁.symm)
        have hcO := crt_cross_parity_cap_le_one (Or.inr rfl) hb₂4 h₂O hnr₂ (hdiff hbb₂.symm)
        exact (congrArg Finset.card hEO).trans_le ((Finset.card_union_le _ _).trans (by omega))
      · have hcO := crt_cross_parity_cap_le_one (Or.inr rfl) hb₁4 h₁O hnr₁ (hdiff hbb₁.symm)
        have hcE := crt_cross_parity_cap_le_one (Or.inl rfl) hb₂4 h₂E hnr₂ (hdiff hbb₂.symm)
        exact (congrArg Finset.card hEO).trans_le ((Finset.card_union_le _ _).trans (by omega))
      · have hc₂ := crt_cross_parity_cap_le_one (Or.inr rfl) hb₁4 h₁O hnr₁ (hdiff hb₁₂)
        rw [Finset.inter_eq_left.mpr h₂O] at hc₂; omega
    let pair : Finset (ZMod p) := {b₁, b₂}
    rw [← Finset.sum_sdiff (Finset.subset_univ pair)]
    have hs_pair : ∑ b ∈ pair, (M b).card ≤ 12 := by
      rw [Finset.sum_pair hb₁₂]; have := hle6 b₁; have := hle6 b₂; omega
    have hs_rest : ∑ b ∈ Finset.univ \ pair, (M b).card ≤ (p - 2) * 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ 2) fun b hb ↦ by
        have hnot := (Finset.mem_sdiff.mp hb).2
        simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hrest_le2 b hnot.1 hnot.2).trans_eq
        (by rw [Finset.sum_const, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ pair), Finset.card_univ, ZMod.card p,
              Finset.card_pair hb₁₂, smul_eq_mul]); omega

/-- Any 3-class independent set `A` of `gpGraph p` (`p ≥ 5` prime) has `A.card ≤ 3 * p + 3`. -/
theorem gpGraph_indep_card_le_three_mul_add_three_of_three_classes {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))))
    (hall : ∀ i : Fin 3, ((A : Set (ZMod (12 * p))) ∩ principalClass p i).Nonempty) :
    A.card ≤ 3 * p + 3 := by
  refine gpGraph_indep_card_le_three_mul_add_three_of_mixed hp hp5 hA fun ⟨i, hi⟩ ↦ ?_
  obtain ⟨x, hxA, hx1⟩ := hall (i + 1)
  exact Set.disjoint_left.mp (disjoint_principalClass (by fin_cases i <;> decide)) (hi hxA) hx1

/-! ### 4. Exact Independence Number `4p` and Maximum-Set Uniqueness -/

/-- Every independent set `A` of `gpGraph p` (`p ≥ 5` prime) has cardinality at most `4 * p`. -/
theorem gpGraph_indep_card_le_four_mul {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {A : Finset (ZMod (12 * p))} (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p)))) :
    A.card ≤ 4 * p := by
  by_cases hpure : ∃ i : Fin 3, (A : Set (ZMod (12 * p))) ⊆ principalClass p i
  · obtain ⟨i, hi⟩ := hpure
    exact (Finset.card_le_card fun x hx ↦
      mem_principalClassFinset_iff.mpr (mem_principalClass_iff.mp (hi hx))).trans
      (card_principalClassFinset i).le
  · have := gpGraph_indep_card_le_three_mul_add_three_of_mixed hp hp5 hA hpure; omega

/-- Any mixed independent set `A` of `gpGraph p` (`p ≥ 5` prime) that is not contained in a single
principal class has cardinality strictly less than `4 * p`. -/
theorem gpGraph_indep_card_lt_four_mul_of_mixed {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))))
    (hmix : ¬ ∃ i : Fin 3, (A : Set (ZMod (12 * p))) ⊆ principalClass p i) :
    A.card < 4 * p := by
  have := gpGraph_indep_card_le_three_mul_add_three_of_mixed hp hp5 hA hmix
  omega

/-- For every prime `p ≥ 5`, the independence number of `gpGraph p` is `4 * p`. -/
theorem gpGraph_indepNum {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).indepNum = 4 * p :=
  SimpleGraph.indepNum_eq_of_indep_card_le (k := 3) (m := 4 * p) (by decide)
    (by rw [ZMod.card]; ring) ⟨gpPrincipalColoring hp hp5⟩
    fun _ hs ↦ gpGraph_indep_card_le_four_mul hp hp5 hs

/-- Maximum independent set uniqueness: an independent set `A` in `gpGraph p` (`p ≥ 5` prime)
has size `4 * p` iff `(A : Set _) = C_i` for some `i : Fin 3`. -/
theorem gpGraph_indep_card_eq_four_mul_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    {A : Finset (ZMod (12 * p))} (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p)))) :
    A.card = 4 * p ↔ ∃ i : Fin 3, (A : Set (ZMod (12 * p))) = principalClass p i := by
  refine ⟨fun hcard ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin 3, (A : Set (ZMod (12 * p))) ⊆ principalClass p i := by
      by_contra hmix
      have := gpGraph_indep_card_le_three_mul_add_three_of_mixed hp hp5 hA hmix; omega
    have hEq : A = principalClassFinset p i := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ mem_principalClassFinset_iff.mpr (mem_principalClass_iff.mp (hi hx)))
      (by rw [card_principalClassFinset, hcard])
    exact ⟨i, by rw [hEq, coe_principalClassFinset]⟩
  · rw [Finset.coe_inj.mp (hi.trans (coe_principalClassFinset p i).symm), card_principalClassFinset]

/-- Set-level maximum independent set uniqueness: an independent set `S` in `gpGraph p`
(`p ≥ 5` prime) satisfies `Nat.card S = 4 * p` if and only if `S = principalClass p i` for some
`i : Fin 3`. -/
theorem gpGraph_indep_set_card_eq_four_mul_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {S : Set (ZMod (12 * p))} (hS : (gpGraph p).IsIndepSet S) :
    Nat.card S = 4 * p ↔ ∃ i : Fin 3, S = principalClass p i := by
  classical
  have hcard : Nat.card S = S.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have hA : (gpGraph p).IsIndepSet (S.toFinset : Set (ZMod (12 * p))) := by
    simpa [Set.coe_toFinset] using hS
  rw [hcard, gpGraph_indep_card_eq_four_mul_iff hp hp5 hA]
  simp [Set.coe_toFinset]

/-- Range-membership form of maximum-independent-set uniqueness for `gpGraph p`. -/
theorem gpGraph_indep_mem_range_principalClass {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {A : Finset (ZMod (12 * p))}
    (hA : (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p)))) (hcard : A.card = 4 * p) :
    (A : Set (ZMod (12 * p))) ∈ Set.range (principalClass p) := by
  obtain ⟨i, hi⟩ := (gpGraph_indep_card_eq_four_mul_iff hp hp5 hA).mp hcard; exact ⟨i, hi.symm⟩

/-- Singleton counterexample `{0} ⊆ C_0` (`card = 1 ≠ 4p`) to literal containment sufficiency. -/
theorem gpGraph_singleton_zero_subset_principalClass_card_ne {p : ℕ} [NeZero (12 * p)]
    (hp5 : 5 ≤ p) :
    (gpGraph p).IsIndepSet (({0} : Finset (ZMod (12 * p))) : Set (ZMod (12 * p))) ∧
      (({0} : Finset (ZMod (12 * p))) : Set (ZMod (12 * p))) ⊆ principalClass p 0 ∧
      ({0} : Finset (ZMod (12 * p))).card ≠ 4 * p :=
  ⟨by simp, fun _ hx ↦ by rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx; simp,
    by simp; omega⟩

/-- Negation of the literal subset-containment equivalence `|A| = 4p ↔ ∃ i, A ⊆ C_i` for
arbitrary independent sets `A` in `gpGraph p` (`p ≥ 5`). -/
theorem not_forall_indep_card_eq_four_mul_iff_subset {p : ℕ} [NeZero (12 * p)] (hp5 : 5 ≤ p) :
    ¬ ∀ A : Finset (ZMod (12 * p)), (gpGraph p).IsIndepSet (A : Set (ZMod (12 * p))) →
      (A.card = 4 * p ↔ ∃ i : Fin 3, (A : Set (ZMod (12 * p))) ⊆ principalClass p i) :=
  fun hall ↦
    let ⟨hA, hsub, hne⟩ := gpGraph_singleton_zero_subset_principalClass_card_ne hp5
    hne ((hall {0} hA).mpr ⟨0, hsub⟩)

/-- Inclusion-maximal repair: for any maximal independent set `S` of `gpGraph p` (`p ≥ 5` prime),
`Nat.card S = 4 * p` holds if and only if `S` is contained in a single principal class. -/
theorem gpGraph_maximal_indep_card_eq_four_mul_iff {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) {S : Set (ZMod (12 * p))} (hS : Maximal (gpGraph p).IsIndepSet S) :
    Nat.card S = 4 * p ↔ ∃ i : Fin 3, S ⊆ principalClass p i := by
  classical
  have hcard : Nat.card S = S.toFinset.card := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  have hA : (gpGraph p).IsIndepSet (S.toFinset : Set (ZMod (12 * p))) := by
    simpa [Set.coe_toFinset] using hS.prop
  refine ⟨fun h4p ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (gpGraph_indep_card_eq_four_mul_iff hp hp5 hA).mp (hcard ▸ h4p)
    rw [Set.coe_toFinset] at hi; exact ⟨i, hi.le⟩
  · have hEq : S = principalClass p i := hS.eq_of_subset (isIndepSet_principalClass hp hp5 i) hi
    exact hcard.trans ((gpGraph_indep_card_eq_four_mul_iff hp hp5 hA).mpr
      ⟨i, by simpa [Set.coe_toFinset]⟩)

end Papers.arxiv_2609_03184
