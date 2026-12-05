module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import Papers.arxiv_2605_30806.FrobeniusBitString

/-! # Shifted Durfee Decomposition, Minimal Excludants, and Euler-Product Branching Series
Formalizes `shiftDecompEquiv`, `balancedWordRaiseEquiv`, `boundedDiagRaiseEquiv`, `fStatGeEquiv`,
`oddMex`/`evenMex` series, and `one_sub_X_pow_mul_tprod_one_sub_X_pow_excl_eq_pentagonal`
(`arXiv:2605.30806v1`). Standard Lean axioms only. -/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset
open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Generalized `s`-Shifted Durfee Rectangle Decomposition -/

private lemma le_frobeniusCritIdx_iff_subset {μ : YoungDiagram} {s d : ℕ} :
    d ≤ μ.frobeniusCritIdx s ↔ ∀ i < d, ∀ j < d + s, (i, j) ∈ μ := by
  refine ⟨fun hd i hi j hj ↦ μ.up_left_mem (by omega) (by omega)
    (lt_frobeniusCritIdx_iff.mp (by omega : d - 1 < μ.frobeniusCritIdx s)), fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd; · exact Nat.zero_le _
  · have := lt_frobeniusCritIdx_iff.mpr (h (d - 1) (by omega) (d - 1 + s) (by omega)); omega

private lemma shiftWing_mem_bounds {s : ℕ} {μ : YoungDiagram} {i j : ℕ}
    (h : (i, j + μ.frobeniusCritIdx s + s) ∈ μ) : i < μ.frobeniusCritIdx s ∧ j < μ.card := by
  have hc : μ.rowLen i ≤ μ.card :=
    (μ.rowLen_eq_card (i := i)).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have := mem_iff_lt_rowLen.mp h; refine ⟨?_, by omega⟩
  by_contra! hle; exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr (μ.up_left_mem hle (by omega) h))

private lemma shiftLeg_mem_bounds {s : ℕ} {μ : YoungDiagram} {i j : ℕ}
    (h : (μ.frobeniusCritIdx s + i, j) ∈ μ) : j < μ.frobeniusCritIdx s + s ∧ i < μ.card := by
  have hc : μ.colLen j ≤ μ.card :=
    (μ.colLen_eq_card (j := j)).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have := mem_iff_lt_colLen.mp h; refine ⟨?_, by omega⟩
  by_contra! hle; exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr (μ.up_left_mem (by omega) hle h))

/-- Right wing of `μ` outside the `s`-shifted Durfee rectangle of height `μ.frobeniusCritIdx s`. -/
def shiftWing (s : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (μ.frobeniusCritIdx s) ×ˢ Finset.range μ.card).filter
    fun c ↦ (c.1, c.2 + μ.frobeniusCritIdx s + s) ∈ μ
  isLowerSet := fun ⟨_, _⟩ ⟨_, _⟩ ⟨hi, _⟩ hc ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem hi (by omega) hc.2⟩

@[simp] theorem mem_shiftWing {s : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ shiftWing s μ ↔ (c.1, c.2 + μ.frobeniusCritIdx s + s) ∈ μ := by
  rw [← mem_cells]; simp only [shiftWing, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h ↦ let ⟨hi, hj⟩ := shiftWing_mem_bounds h; ⟨⟨hi, hj⟩, h⟩⟩

theorem shiftWing_colLen_le (s : ℕ) (μ : YoungDiagram) :
    (shiftWing s μ).colLen 0 ≤ μ.frobeniusCritIdx s := by
  by_contra! hlt
  exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr (μ.up_left_mem le_rfl (by omega)
    (mem_shiftWing.mp (mem_iff_lt_colLen.mpr hlt))))

/-- Bottom leg of `μ` below the `s`-shifted Durfee rectangle of height `μ.frobeniusCritIdx s`. -/
def shiftLeg (s : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range (μ.frobeniusCritIdx s + s)).filter
    fun c ↦ (μ.frobeniusCritIdx s + c.1, c.2) ∈ μ
  isLowerSet := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, hj⟩ hc ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem (by omega) hj hc.2⟩

@[simp] theorem mem_shiftLeg {s : ℕ} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ shiftLeg s μ ↔ (μ.frobeniusCritIdx s + c.1, c.2) ∈ μ := by
  rw [← mem_cells]; simp only [shiftLeg, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h ↦ let ⟨hj, hi⟩ := shiftLeg_mem_bounds h; ⟨⟨hi, hj⟩, h⟩⟩

theorem shiftLeg_rowLen_le (s : ℕ) (μ : YoungDiagram) :
    (shiftLeg s μ).rowLen 0 ≤ μ.frobeniusCritIdx s + s := by
  by_contra! hlt
  exact lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr (μ.up_left_mem (by omega) le_rfl
    (mem_shiftLeg.mp (mem_iff_lt_rowLen.mpr hlt))))

private lemma fst_lt_col' {α : YoungDiagram} {d : ℕ} (hα : α.colLen 0 ≤ d) {c : ℕ × ℕ}
    (hc : c ∈ α) : c.1 < d := (lt_colLen_zero_of_mem hc).trans_le hα

private lemma snd_lt_row' {β : YoungDiagram} {m : ℕ} (hβ : β.rowLen 0 ≤ m) {c : ℕ × ℕ}
    (hc : c ∈ β) : c.2 < m :=
  (mem_iff_lt_rowLen.mp hc).trans_le ((β.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hβ)

/-- Reconstructs a Young diagram from a `d × (d + s)` rectangle, wing `α`, and leg `β`. -/
def ofDurfeeShiftDecomp (s d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + s) : YoungDiagram where
  cells := Finset.range d ×ˢ Finset.range (d + s) ∪
    α.cells.image (fun c ↦ (c.1, c.2 + d + s)) ∪ β.cells.image (fun c ↦ (d + c.1, c.2))
  isLowerSet := fun ⟨_, _⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hm ↦ by
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, mem_cells] at hm ⊢
    rcases hm with ((⟨_, _⟩ | ⟨⟨_, _⟩, hij, he⟩) | ⟨⟨_, _⟩, hij, he⟩)
    · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; have := fst_lt_col' hα hij
      exact Or.inl (if hc₂ : c₂ < d + s then Or.inl ⟨by omega, hc₂⟩ else
        Or.inr ⟨(r₂, c₂ - (d + s)), α.up_left_mem hr (by omega) hij, Prod.ext rfl (by omega)⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; have := snd_lt_row' hβ hij
      exact if hr₂ : r₂ < d then Or.inl (Or.inl ⟨hr₂, by omega⟩) else
        Or.inr ⟨(r₂ - d, c₂), β.up_left_mem (by omega) hc hij, Prod.ext (by omega) rfl⟩

@[simp] theorem mem_ofDurfeeShiftDecomp {s d : ℕ} {α β : YoungDiagram}
    {hα : α.colLen 0 ≤ d} {hβ : β.rowLen 0 ≤ d + s} {c : ℕ × ℕ} :
    c ∈ ofDurfeeShiftDecomp s d α β hα hβ ↔ (c.1 < d ∧ c.2 < d + s) ∨
      (d + s ≤ c.2 ∧ (c.1, c.2 - (d + s)) ∈ α) ∨ (d ≤ c.1 ∧ (c.1 - d, c.2) ∈ β) := by
  rw [← mem_cells]; simp only [ofDurfeeShiftDecomp, Finset.mem_union, Finset.mem_product,
    Finset.mem_range, Finset.mem_image, mem_cells]
  refine ⟨?_, ?_⟩
  · rintro ((h | ⟨⟨_, _⟩, hij, he⟩) | ⟨⟨_, _⟩, hij, he⟩); · exact Or.inl h
    · obtain ⟨hi, hc⟩ := Prod.mk.inj he
      exact Or.inr (Or.inl ⟨by omega, by simpa [← hi, ← hc, add_assoc] using hij⟩)
    · obtain ⟨hi, hj⟩ := Prod.mk.inj he
      exact Or.inr (Or.inr ⟨by omega, by simpa [← hi, ← hj] using hij⟩)
  · rintro (h | ⟨_, hα'⟩ | ⟨_, hβ'⟩); exacts [Or.inl (Or.inl h),
      Or.inl (Or.inr ⟨_, hα', Prod.ext rfl (by dsimp; omega)⟩),
      Or.inr ⟨_, hβ', Prod.ext (by dsimp; omega) rfl⟩]

@[simp] theorem frobeniusCritIdx_ofDurfeeShiftDecomp (s d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + s) :
    (ofDurfeeShiftDecomp s d α β hα hβ).frobeniusCritIdx s = d := by
  refine le_antisymm ?_ (le_frobeniusCritIdx_iff_subset.mpr fun _ hi _ hj ↦
    mem_ofDurfeeShiftDecomp.mpr (Or.inl ⟨hi, hj⟩))
  rw [← not_lt, lt_frobeniusCritIdx_iff, mem_ofDurfeeShiftDecomp]
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩); exacts [lt_irrefl d h,
    lt_irrefl d (fst_lt_col' hα h), lt_irrefl (d + s) (snd_lt_row' hβ h)]

@[simp] theorem shiftWing_ofDurfeeShiftDecomp (s d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + s) :
    shiftWing s (ofDurfeeShiftDecomp s d α β hα hβ) = α := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_shiftWing, frobeniusCritIdx_ofDurfeeShiftDecomp,
    mem_ofDurfeeShiftDecomp]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨by omega, by simpa [add_assoc] using h⟩)⟩
  rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  exacts [by omega, by simpa [add_assoc] using h,
    by have := snd_lt_row' hβ h; dsimp only at this; omega]

@[simp] theorem shiftLeg_ofDurfeeShiftDecomp (s d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + s) :
    shiftLeg s (ofDurfeeShiftDecomp s d α β hα hβ) = β := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_shiftLeg, frobeniusCritIdx_ofDurfeeShiftDecomp,
    mem_ofDurfeeShiftDecomp]
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨by omega, by simpa using h⟩)⟩
  rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  exacts [by omega, by have := fst_lt_col' hα h; dsimp only at this; omega, by simpa using h]

@[simp] theorem ofDurfeeShiftDecomp_frobeniusCritIdx (s : ℕ) (μ : YoungDiagram) :
    ofDurfeeShiftDecomp s (μ.frobeniusCritIdx s) (shiftWing s μ) (shiftLeg s μ)
      (shiftWing_colLen_le s μ) (shiftLeg_rowLen_le s μ) = μ := by
  ext ⟨r, c⟩; simp only [mem_cells, mem_ofDurfeeShiftDecomp, mem_shiftWing, mem_shiftLeg]
  refine ⟨?_, fun hrc ↦ ?_⟩
  · rintro (⟨hr, hc⟩ | ⟨hc, hm⟩ | ⟨hr, hm⟩)
    · exact le_frobeniusCritIdx_iff_subset.mp le_rfl r hr c hc
    · simpa [show c - (μ.frobeniusCritIdx s + s) + μ.frobeniusCritIdx s + s = c by omega] using hm
    · simpa [Nat.add_sub_of_le hr] using hm
  · rcases lt_or_ge r (μ.frobeniusCritIdx s) with hr | hr <;>
      rcases lt_or_ge c (μ.frobeniusCritIdx s + s) with hc | hc
    exacts [Or.inl ⟨hr, hc⟩, Or.inr (Or.inl ⟨hc, by simpa [add_assoc, Nat.sub_add_cancel hc]⟩),
      Or.inr (Or.inr ⟨hr, by simpa [Nat.add_sub_of_le hr]⟩),
      absurd (lt_frobeniusCritIdx_iff.mpr (μ.up_left_mem hr hc hrc)) (lt_irrefl _)]

@[simp] theorem card_ofDurfeeShiftDecomp (s d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + s) :
    (ofDurfeeShiftDecomp s d α β hα hβ).card = d * (d + s) + α.card + β.card := by
  change #(ofDurfeeShiftDecomp s d α β hα hβ).cells = _; dsimp only [ofDurfeeShiftDecomp]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      obtain ⟨⟨_, _⟩, _, he⟩ := Finset.mem_image.mp h2; obtain ⟨_, _⟩ := Prod.mk.inj he
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        mem_cells] at h1
      rcases h1 with ⟨_, _⟩ | ⟨⟨_, _⟩, hij', he'⟩
      exacts [by omega, by obtain ⟨_, _⟩ := Prod.mk.inj he'; have := fst_lt_col' hα hij'; omega]),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      obtain ⟨⟨_, _⟩, _, he⟩ := Finset.mem_image.mp h2; obtain ⟨_, _⟩ := Prod.mk.inj he
      simp only [Finset.mem_product, Finset.mem_range] at h1; omega),
    Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)),
    Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)]

private lemma rowLen_zero_joinParts_le' {μ ν : YoungDiagram} {m : ℕ}
    (hμ : μ.rowLen 0 ≤ m) (hν : ν.rowLen 0 ≤ m) : (joinParts μ ν).rowLen 0 ≤ m := by
  by_contra! hlt; have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt)
  have hm (κ : YoungDiagram) (hκ : κ.rowLen 0 ≤ m) : κ.colLen m = 0 := by_contra fun hne ↦
    absurd (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))) (by omega)
  rw [colLen_joinParts, hm μ hμ, hm ν hν] at hcol; omega

private def shiftFilter (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) : YoungDiagram :=
  ofRowLens (Q.rowLens.filter (fun x ↦ decide (P x))) (Q.rowLens_sorted.pairwise.filter _).sortedGE

private lemma rowLens_shiftFilter (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) :
    (shiftFilter P Q).rowLens = Q.rowLens.filter (fun x ↦ decide (P x)) :=
  rowLens_ofRowLens_eq_self fun x hx ↦ Q.pos_of_mem_rowLens x (List.mem_of_mem_filter hx)

private lemma rowMult_shiftFilter (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) (k : ℕ) :
    (shiftFilter P Q).rowMult k = if P k then Q.rowMult k else 0 := by
  rw [rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, rowLens_shiftFilter,
    Multiset.coe_count, Multiset.coe_count]
  split_ifs with h
  · rw [List.count_filter (p := fun x ↦ decide (P x)) (decide_eq_true h)]
  · exact List.count_eq_zero.mpr fun hm ↦ h (of_decide_eq_true (List.mem_filter.mp hm).2)

private lemma shiftFilter_rowLen_le {P : ℕ → Prop} [DecidablePred P] {M : ℕ} {Q : YoungDiagram}
    (hM : ∀ p ∈ Q.rowLens, P p → p ≤ M) : (shiftFilter P Q).rowLen 0 ≤ M := by
  by_cases hlen : 0 < (shiftFilter P Q).rowLens.length
  · have hm := rowLens_shiftFilter P Q ▸ get_rowLens (μ := shiftFilter P Q) ▸ List.getElem_mem hlen
    exact hM _ (List.mem_filter.mp hm).1 (of_decide_eq_true (List.mem_filter.mp hm).2)
  · rw [length_rowLens] at hlen; rw [rowLen_eq_zero_of_colLen_le (by omega)]; exact Nat.zero_le _

private lemma shiftFilterGt_spec {m M : ℕ} {Q : YoungDiagram} (hQ : Q.rowLen 0 ≤ M) :
    (shiftFilter (m < ·) Q).rowLen 0 ≤ M ∧ ∀ p ∈ (shiftFilter (m < ·) Q).rowLens, m < p := by
  refine ⟨shiftFilter_rowLen_le fun _ hp _ ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hp; rw [get_rowLens]
    exact (Q.rowLen_anti 0 i i.zero_le).trans hQ
  · rw [rowLens_shiftFilter, List.mem_filter] at hp; simpa using hp.2

private lemma shiftFilter_join_eq {P : ℕ → Prop} [DecidablePred P] {μ ν : YoungDiagram}
    (hν : ∀ k, P k → ν.rowMult k = 0) (hμ : ∀ k, ¬ P k → μ.rowMult k = 0) :
    shiftFilter P (joinParts μ ν) = μ := by
  refine eq_iff_forall_rowMult.mpr fun k ↦ ?_; rw [rowMult_shiftFilter, rowMult_joinParts]
  split_ifs with hk; exacts [by rw [hν k hk, add_zero], (hμ k hk).symm]

/-- Generalized `s`-shifted Durfee rectangle and rim-hook decomposition of `YoungDiagram`. -/
def shiftDecompEquiv (s : ℕ) :
    YoungDiagram ≃ Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + s} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + s} where
  toFun μ :=
    let d := μ.frobeniusCritIdx s; let p := psiEquiv d s ⟨shiftWing s μ, shiftWing_colLen_le s μ⟩
    ⟨d, (p.1, ⟨joinParts p.2.1 (shiftLeg s μ),
      rowLen_zero_joinParts_le' p.2.2.1 ((shiftLeg_rowLen_le s μ).trans (by omega))⟩)⟩
  invFun x :=
    let α := (psiEquiv x.1 s).symm
      (x.2.1, ⟨shiftFilter (x.1 + s < ·) x.2.2.1, shiftFilterGt_spec x.2.2.2⟩)
    ofDurfeeShiftDecomp s x.1 α.1 (shiftFilter (· ≤ x.1 + s) x.2.2.1) α.2
      (shiftFilter_rowLen_le fun _ _ h ↦ h)
  left_inv μ := by
    dsimp only; let d := μ.frobeniusCritIdx s
    let p := psiEquiv d s ⟨shiftWing s μ, shiftWing_colLen_le s μ⟩
    have h0 (k : ℕ) (hk : k ≤ d + s) : p.2.1.rowMult k = 0 := by
      rw [rowMult_eq_count_rowLens, Multiset.count_eq_zero]; exact fun hm ↦ (p.2.2.2 k hm).not_ge hk
    have hQ₁ := shiftFilter_join_eq (P := (d + s < ·)) (fun _ hk ↦ rowMult_eq_zero_of_rowLen_zero_lt
      (lt_of_le_of_lt (shiftLeg_rowLen_le s μ) hk)) fun k hk ↦ h0 k (by omega)
    have hβ : shiftFilter (· ≤ d + s) (joinParts p.2.1 (shiftLeg s μ)) = shiftLeg s μ := by
      rw [joinParts_comm]; exact shiftFilter_join_eq h0 fun _ hk ↦
        rowMult_eq_zero_of_rowLen_zero_lt ((shiftLeg_rowLen_le s μ).trans_lt (Nat.lt_of_not_le hk))
    have hα : ((psiEquiv d s).symm (p.1, ⟨shiftFilter (d + s < ·) (joinParts p.2.1 (shiftLeg s μ)),
        shiftFilterGt_spec (rowLen_zero_joinParts_le' p.2.2.1
          ((shiftLeg_rowLen_le s μ).trans (by omega)))⟩)).1 = shiftWing s μ := by
      rw [show (p.1, ⟨shiftFilter (d + s < ·) (joinParts p.2.1 (shiftLeg s μ)), _⟩) =
        psiEquiv d s ⟨shiftWing s μ, shiftWing_colLen_le s μ⟩ from Prod.ext rfl (Subtype.ext hQ₁),
        Equiv.symm_apply_apply]
    have hcg : ∀ {α₁ α₂ β₁ β₂ : YoungDiagram} {hα₁ hα₂ hβ₁ hβ₂}, α₁ = α₂ → β₁ = β₂ →
        ofDurfeeShiftDecomp s d α₁ β₁ hα₁ hβ₁ = ofDurfeeShiftDecomp s d α₂ β₂ hα₂ hβ₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    exact (hcg hα hβ).trans (ofDurfeeShiftDecomp_frobeniusCritIdx s μ)
  right_inv x := by
    rcases x with ⟨d, ⟨R, Q⟩⟩; dsimp only
    let Q₁ : {Q₁ : YoungDiagram // Q₁.rowLen 0 ≤ 2 * d + s ∧ ∀ q ∈ Q₁.rowLens, d + s < q} :=
      ⟨shiftFilter (d + s < ·) Q.1, shiftFilterGt_spec Q.2⟩
    let α := (psiEquiv d s).symm (R, Q₁)
    let μ := ofDurfeeShiftDecomp s d α.1 (shiftFilter (· ≤ d + s) Q.1) α.2
      (shiftFilter_rowLen_le fun _ _ h ↦ h)
    have hd : μ.frobeniusCritIdx s = d := frobeniusCritIdx_ofDurfeeShiftDecomp s d _ _ _ _
    have hc : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {α₁ α₂ : YoungDiagram} (hα : α₁ = α₂) h1 h2,
        (psiEquiv k₁ s ⟨α₁, h1⟩).1.1 = (psiEquiv k₂ s ⟨α₂, h2⟩).1.1 ∧
        (psiEquiv k₁ s ⟨α₁, h1⟩).2.1 = (psiEquiv k₂ s ⟨α₂, h2⟩).2.1 := by
      rintro _ _ rfl _ _ rfl _ _; exact ⟨rfl, rfl⟩
    have hcc := hc hd (shiftWing_ofDurfeeShiftDecomp s d _ _ _ _) (shiftWing_colLen_le s μ) α.2
    have hp := (psiEquiv d s).apply_symm_apply (R, Q₁)
    have hQ : joinParts (psiEquiv (μ.frobeniusCritIdx s) s ⟨shiftWing s μ,
        shiftWing_colLen_le s μ⟩).2.1 (shiftLeg s μ) = Q.1 := by
      rw [hcc.2, hp, show Q₁.1 = shiftFilter (d + s < ·) Q.1 from rfl, shiftLeg_ofDurfeeShiftDecomp]
      refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
      rw [rowMult_joinParts, rowMult_shiftFilter, rowMult_shiftFilter]; split_ifs <;> omega
    have hmk : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {p₁ : _} {p₂ : _}, p₁.1.1 = p₂.1.1 → p₁.2.1 = p₂.2.1 →
        (⟨d₁, p₁⟩ : Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + s} ×
          {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + s}) = ⟨d₂, p₂⟩ := by
      rintro _ _ rfl _ _ h1 h2; exact congrArg (Sigma.mk _)
        (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    exact hmk hd (by rw [hcc.1, hp]) hQ

/-- Cell-count formula for `shiftDecompEquiv`: `μ.card = d * (d + s) + R.card + Q.card`. -/
theorem card_shiftDecompEquiv (s : ℕ) (μ : YoungDiagram) :
    μ.card = (shiftDecompEquiv s μ).1 * ((shiftDecompEquiv s μ).1 + s) +
      (shiftDecompEquiv s μ).2.1.1.card + (shiftDecompEquiv s μ).2.2.1.card := by
  have h1 := card_ofDurfeeShiftDecomp s (μ.frobeniusCritIdx s) (shiftWing s μ) (shiftLeg s μ)
    (shiftWing_colLen_le s μ) (shiftLeg_rowLen_le s μ)
  rw [ofDurfeeShiftDecomp_frobeniusCritIdx] at h1
  have h2 := card_psiEquiv (μ.frobeniusCritIdx s) s ⟨shiftWing s μ, shiftWing_colLen_le s μ⟩
  change (shiftWing s μ).card = _ at h2; dsimp only [shiftDecompEquiv, Equiv.coe_fn_mk]
  rw [card_joinParts]; omega

/-! ### 2. Crystal Raising/Lowering Bijection on Balanced Words and `fStatGeEquiv` -/

section CrystalRaise
open TauCeti NormalCrystal

private lemma count_true_and_false_of_wordF1_eq_some {w w' : List Bool} (h : wordF1 w = some w') :
    w'.count true = w.count true + 1 ∧ w.count false = w'.count false + 1 := by
  induction w generalizing w' with
  | nil => simp at h
  | cons x u ih => cases x with
    | true =>
      rw [wordF1_cons_true, Option.map_eq_some_iff] at h; obtain ⟨u', hu', rfl⟩ := h
      obtain ⟨_, _⟩ := ih hu'; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
    | false =>
      rw [wordF1_cons_false] at h; split_ifs at h with hε
      · obtain rfl := Option.some.inj h; simp
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_, _⟩ := ih hu'; simp; omega

private lemma count_true_and_false_of_fIter_eq_some :
    ∀ {n : ℕ} {w w' : List Bool}, typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode n w = some w' →
      w'.count true = w.count true + n ∧ w.count false = w'.count false + n
  | 0, w, w', h => by rw [fIter_zero, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | n + 1, w, w', h => by
    rw [fIter_succ, Option.bind_eq_some_iff] at h; obtain ⟨u, hu, hu'⟩ := h
    obtain ⟨_, _⟩ := count_true_and_false_of_wordF1_eq_some (wordF1_def w ▸ hu)
    obtain ⟨_, _⟩ := count_true_and_false_of_fIter_eq_some hu'; omega

private lemma r_le_phi_of_balancedWord {a : Fin 2} {r d : ℕ}
    (u : BalancedWord d (d + (2 * r + a.val))) :
    r ≤ typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode u.1 := by
  have hsub := wordPhi1_sub_wordEps1 u.1; have hT := u.2.1; have hF := u.2.2
  rw [← wordPhi1_def]; omega

/-- Crystal raising/lowering bijection from `r ≤ ε₁(w)` balanced words in
`mathcal{H}(2(d + r) + a, d + r)` to `mathcal{H}(2d + (2r + a), d)` via `ẽ₁^r`, `f̃₁^r`. -/
def balancedWordRaiseEquiv (a : Fin 2) (r d : ℕ) :
    {w : BalancedWord (d + r) (d + r + a.val) // r ≤ wordEps1 w.1} ≃
      BalancedWord d (d + (2 * r + a.val)) where
  toFun w :=
    let hs : (wordE1Iter r w.1.1).isSome := isSome_wordE1Iter_iff.mpr w.2
    let u := (wordE1Iter r w.1.1).get hs
    have hu : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r u = some w.1.1 :=
      (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mpr
        (by rw [← wordE1Iter_eq_eIter]; exact (Option.some_get hs).symm)
    have hcnt := count_true_and_false_of_fIter_eq_some hu
    have hT := w.1.2.1; have hF := w.1.2.2; ⟨u, by omega, by omega⟩
  invFun u :=
    let hs : (typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r u.1).isSome :=
      (typeAOneStdCrystal.wordCrystal.isSome_fIter_iff).mpr (r_le_phi_of_balancedWord u)
    let w := (typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r u.1).get hs
    have hw : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r u.1 = some w :=
      (Option.some_get hs).symm
    have he : wordE1Iter r w = some u.1 := by
      rw [wordE1Iter_eq_eIter]; exact (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mp hw
    have hcnt := count_true_and_false_of_fIter_eq_some hw
    have hε : r ≤ wordEps1 w := by have := wordEps1_of_wordE1Iter_eq_some he; omega
    have hT := u.2.1; have hF := u.2.2; ⟨⟨w, by omega, by omega⟩, hε⟩
  left_inv w := by
    ext1; ext1; dsimp only; rw [← Option.some_inj, Option.some_get]
    exact (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mpr
      (by rw [← wordE1Iter_eq_eIter]; exact (Option.some_get _).symm)
  right_inv u := by
    ext1; dsimp only; rw [← Option.some_inj, Option.some_get, wordE1Iter_eq_eIter]
    exact (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mp (Option.some_get _).symm

/-- `balancedWordRaiseEquiv` preserves right energy `E_→`. -/
@[simp] theorem rightEnergy_balancedWordRaiseEquiv (a : Fin 2) (r d : ℕ)
    (w : {w : BalancedWord (d + r) (d + r + a.val) // r ≤ wordEps1 w.1}) :
    rightEnergy (balancedWordRaiseEquiv a r d w).1 = rightEnergy w.1.1 :=
  rightEnergy_of_wordE1Iter_eq_some (Option.some_get _).symm

end CrystalRaise

/-- Bijection `{R : BoundedDiag (d + r) (d + r + a) // r ≤ gap} ≃ BoundedDiag d (d + 2r + a)`. -/
def boundedDiagRaiseEquiv (a : Fin 2) (r d : ℕ) :
    {R : BoundedDiag (d + r) (d + r + a.val) // r ≤ frobeniusRankGap (d + r) R.1} ≃
      BoundedDiag d (d + (2 * r + a.val)) :=
  (Equiv.subtypeEquiv (frobeniusBitEquiv (d + r) (d + r + a.val)) fun R ↦ by
    rw [frobeniusBitEquiv_apply, wordEps1_diagToBitString R.2.1 R.2.2]).trans
    ((balancedWordRaiseEquiv a r d).trans (frobeniusBitEquiv d (d + (2 * r + a.val))).symm)

/-- `boundedDiagRaiseEquiv` preserves cell count. -/
@[simp] theorem card_boundedDiagRaiseEquiv (a : Fin 2) (r d : ℕ)
    (R : {R : BoundedDiag (d + r) (d + r + a.val) // r ≤ frobeniusRankGap (d + r) R.1}) :
    (boundedDiagRaiseEquiv a r d R).1.card = R.1.1.card := by
  dsimp only [boundedDiagRaiseEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  set R' := (frobeniusBitEquiv d (d + (2 * r + a.val))).symm
    (balancedWordRaiseEquiv a r d ⟨frobeniusBitEquiv (d + r) (d + r + a.val) R.1, _⟩)
  have h1 : rightEnergy (frobeniusBitEquiv d (d + (2 * r + a.val)) R').1 = R'.1.card :=
    frobeniusBitEquiv_apply .. ▸ rightEnergy_diagToBitString R'.2.1 R'.2.2
  rw [(frobeniusBitEquiv d (d + (2 * r + a.val))).apply_symm_apply,
    rightEnergy_balancedWordRaiseEquiv] at h1
  exact h1.symm.trans (frobeniusBitEquiv_apply .. ▸ rightEnergy_diagToBitString R.1.2.1 R.1.2.2)

private lemma frobeniusRankGap_le_of_decomp {a : Fin 2} {d : ℕ}
    (R : BoundedDiag d (d + a.val)) (Q : {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val}) :
    frobeniusRankGap d R.1 ≤ d := by
  have hle := fStat_le_durfeeRect a ((partitionDecompEquiv a).symm ⟨d, (R, Q)⟩)
  rw [fStat_eq_frobeniusRankGap, durfeeRect_partitionDecompEquiv_symm,
    residualDiag_partitionDecompEquiv_symm] at hle; exact hle

private lemma cast_frobeniusRankGap {d₁ d₂ : ℕ} (h : d₁ = d₂) {R : YoungDiagram} :
    frobeniusRankGap d₁ R = frobeniusRankGap d₂ R := h ▸ rfl

private def decompSigmaGeEquiv (a : Fin 2) (r : ℕ) :
    {x : DecompSigma a // r ≤ frobeniusRankGap x.1 x.2.1.1} ≃
      Σ d' : ℕ, {R : BoundedDiag (d' + r) (d' + r + a.val) //
          r ≤ frobeniusRankGap (d' + r) R.1} ×
        {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d' + (2 * r + a.val)} where
  toFun x :=
    have hd : x.1.1 - r + r = x.1.1 :=
      Nat.sub_add_cancel (x.2.trans (frobeniusRankGap_le_of_decomp x.1.2.1 x.1.2.2))
    ⟨x.1.1 - r, (⟨⟨x.1.2.1.1, by rw [hd]; exact x.1.2.1.2.1, by rw [hd]; exact x.1.2.1.2.2⟩,
      by rw [cast_frobeniusRankGap hd]; exact x.2⟩, ⟨x.1.2.2.1, by have := x.1.2.2.2; omega⟩)⟩
  invFun y := ⟨⟨y.1 + r, (y.2.1.1, ⟨y.2.2.1, by have := y.2.2.2; omega⟩)⟩, y.2.1.2⟩
  left_inv x := by
    rcases x with ⟨⟨d, ⟨R, Q⟩⟩, hx⟩
    have hmk : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {R₁ : BoundedDiag d₁ (d₁ + a.val)} {Q₁} {R₂} {Q₂},
        R₁.1 = R₂.1 → Q₁.1 = Q₂.1 → (⟨d₁, (R₁, Q₁)⟩ : DecompSigma a) = ⟨d₂, (R₂, Q₂)⟩ := by
      rintro _ _ rfl _ _ _ _ hR hQ
      exact congrArg (Sigma.mk _) (Prod.ext (Subtype.ext hR) (Subtype.ext hQ))
    exact Subtype.ext (hmk (Nat.sub_add_cancel (hx.trans (frobeniusRankGap_le_of_decomp R Q)))
      rfl rfl)
  right_inv y := by
    rcases y with ⟨d', ⟨⟨⟨R, _⟩, _⟩, ⟨Q, _⟩⟩⟩; dsimp only
    let F (k : ℕ) := {R : BoundedDiag (k + r) (k + r + a.val) //
      r ≤ frobeniusRankGap (k + r) R.1} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * k + (2 * r + a.val)}
    have hmk : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {p₁ : F d₁} {p₂ : F d₂},
        p₁.1.1.1 = p₂.1.1.1 → p₁.2.1 = p₂.2.1 → (⟨d₁, p₁⟩ : Σ k, F k) = ⟨d₂, p₂⟩ := by
      rintro _ _ rfl _ _ h1 h2; exact congrArg (Sigma.mk _)
        (Prod.ext (Subtype.ext (Subtype.ext h1)) (Subtype.ext h2))
    exact hmk (Nat.add_sub_cancel d' r) rfl rfl

/-- Bijection from `{μ // r ≤ fStat a μ}` to `YoungDiagram`, shifting size by `r * (r + a)`. -/
noncomputable def fStatGeEquiv (a : Fin 2) (r : ℕ) :
    {μ : YoungDiagram // r ≤ fStat a μ} ≃ YoungDiagram :=
  (Equiv.subtypeEquiv (partitionDecompEquiv a) fun μ ↦ by
    rw [partitionDecompEquiv_apply, fStat_eq_frobeniusRankGap]).trans
    ((decompSigmaGeEquiv a r).trans ((Equiv.sigmaCongrRight fun d' ↦
      Equiv.prodCongr (boundedDiagRaiseEquiv a r d') (Equiv.refl _)).trans
        (shiftDecompEquiv (2 * r + a.val)).symm))

/-- Size identity for `fStatGeEquiv`: `(fStatGeEquiv a r μ).card + r * (r + a.val) = μ.1.card`. -/
theorem card_fStatGeEquiv (a : Fin 2) (r : ℕ) (μ : {μ : YoungDiagram // r ≤ fStat a μ}) :
    (fStatGeEquiv a r μ).card + r * (r + a.val) = μ.1.card := by
  let x := partitionDecompEquiv a μ.1
  have hfst : x.1 = durfeeRect a μ.1 := by dsimp only [x]; rw [partitionDecompEquiv_apply]
  have hR : x.2.1.1 = residualDiag a μ.1 := by dsimp only [x]; rw [partitionDecompEquiv_apply]
  have hQ : x.2.2.1 = insertData a μ.1 := by dsimp only [x]; rw [partitionDecompEquiv_apply]
  have hr : r ≤ frobeniusRankGap x.1 x.2.1.1 := by
    rw [cast_frobeniusRankGap hfst, hR, ← fStat_eq_frobeniusRankGap]; exact μ.2
  set d' := x.1 - r
  let y : Σ d : ℕ, BoundedDiag d (d + (2 * r + a.val)) ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + (2 * r + a.val)} :=
    ⟨_, (boundedDiagRaiseEquiv a r _ (decompSigmaGeEquiv a r ⟨x, hr⟩).2.1,
      (decompSigmaGeEquiv a r ⟨x, hr⟩).2.2)⟩
  have hc := card_shiftDecompEquiv (2 * r + a.val) ((shiftDecompEquiv (2 * r + a.val)).symm y)
  rw [(shiftDecompEquiv (2 * r + a.val)).apply_symm_apply y] at hc; dsimp only [y] at hc
  rw [card_boundedDiagRaiseEquiv] at hc
  have hc' : (fStatGeEquiv a r μ).card =
      d' * (d' + (2 * r + a.val)) + x.2.1.1.card + x.2.2.1.card := hc
  have hrd := hr.trans (frobeniusRankGap_le_of_decomp x.2.1 x.2.2)
  rw [hc', card_eq_durfeeRect_add_residual_add_insertData a μ.1, congrArg YoungDiagram.card hR,
    congrArg YoungDiagram.card hQ, show durfeeRect a μ.1 = d' + r by rw [← hfst]; omega]
  have : (d' + r) * (d' + r + a.val) = r * (r + a.val) + d' * (d' + (2 * r + a.val)) := by ring
  omega

/-! ### 3. Partition Generating Series and Minimal Excludants (`oddMex`, `evenMex`) -/

private lemma exists_odd_not_mem {n : ℕ} (p : Nat.Partition n) : ∃ k, 2 * k + 1 ∉ p.parts :=
  ⟨n, fun h ↦ absurd (Nat.Partition.le_of_mem_parts h) (by omega)⟩

private lemma exists_even_not_mem {n : ℕ} (p : Nat.Partition n) : ∃ k, 2 * k + 2 ∉ p.parts :=
  ⟨n, fun h ↦ absurd (Nat.Partition.le_of_mem_parts h) (by omega)⟩

/-- Odd minimal excludant of `p`: the smallest odd positive integer `2 * k + 1` not in `p.parts`. -/
def oddMex {n : ℕ} (p : Nat.Partition n) : ℕ := 2 * Nat.find (exists_odd_not_mem p) + 1

/-- Even minimal excludant of `p`: smallest positive even `2 * k + 2` not in `p.parts`. -/
def evenMex {n : ℕ} (p : Nat.Partition n) : ℕ := 2 * Nat.find (exists_even_not_mem p) + 2

private lemma odd_oddMex {n : ℕ} (p : Nat.Partition n) : Odd (oddMex p) :=
  ⟨Nat.find (exists_odd_not_mem p), rfl⟩

private lemma even_evenMex {n : ℕ} (p : Nat.Partition n) : Even (evenMex p) ∧ 0 < evenMex p :=
  ⟨⟨Nat.find (exists_even_not_mem p) + 1, by dsimp [evenMex]; ring⟩, by dsimp [evenMex]; omega⟩

/-- Characterization of `oddMex p = m`: `m` odd, `m ∉ p.parts`, smaller odds in `p.parts`. -/
theorem oddMex_eq_iff {n m : ℕ} {p : Nat.Partition n} :
    oddMex p = m ↔ Odd m ∧ m ∉ p.parts ∧ ∀ t, Odd t → t < m → t ∈ p.parts := by
  have hspec : oddMex p ∉ p.parts := Nat.find_spec (exists_odd_not_mem p)
  constructor
  · rintro rfl; refine ⟨odd_oddMex p, hspec, fun t ⟨j, hj⟩ hlt ↦ ?_⟩
    subst hj; dsimp only [oddMex] at hlt; by_contra hnot
    have := Nat.find_min' (exists_odd_not_mem p) hnot; omega
  · rintro ⟨⟨k, rfl⟩, hnot, hall⟩; dsimp only [oddMex]
    have := Nat.find_min' (exists_odd_not_mem p) hnot
    by_contra! hne; exact hspec (hall _ (odd_oddMex p) (by dsimp only [oddMex]; omega))

/-- `evenMex p = m` iff `m > 0` is even, `m ∉ p.parts`, and smaller evens are in `p.parts`. -/
theorem evenMex_eq_iff {n m : ℕ} {p : Nat.Partition n} :
    evenMex p = m ↔ Even m ∧ 0 < m ∧ m ∉ p.parts ∧ ∀ t, Even t → 0 < t → t < m → t ∈ p.parts := by
  have hspec : evenMex p ∉ p.parts := Nat.find_spec (exists_even_not_mem p)
  have hp := even_evenMex p; constructor
  · rintro rfl; refine ⟨hp.1, hp.2, hspec, fun t ⟨j, hj⟩ _ hlt ↦ ?_⟩
    subst hj; dsimp only [evenMex] at hlt; by_contra hnot
    have := Nat.find_min' (exists_even_not_mem p) (by rwa [show 2 * (j - 1) + 2 = j + j by omega])
    omega
  · rintro ⟨⟨k, rfl⟩, hpos, hnot, hall⟩; dsimp only [evenMex]
    have := Nat.find_min' (exists_even_not_mem p) (by rwa [show 2 * (k - 1) + 2 = k + k by omega])
    by_contra! hne; exact hspec (hall _ hp.1 hp.2 (by dsimp only [evenMex]; omega))

private noncomputable def partitionGeFStatEquiv {a : Fin 2} {r n : ℕ} (h : r * (r + a.val) ≤ n) :
    {p : Nat.Partition n // r ≤ fStat a (ofPartition p)} ≃
      Nat.Partition (n - r * (r + a.val)) where
  toFun p := (fStatGeEquiv a r ⟨ofPartition p.1, p.2⟩).toPartition (by
    have hc := card_fStatGeEquiv a r ⟨ofPartition p.1, p.2⟩; rw [card_ofPartition] at hc; omega)
  invFun q :=
    let μ := (fStatGeEquiv a r).symm (ofPartition q)
    ⟨μ.1.toPartition (by
      have hc := card_fStatGeEquiv a r μ
      rw [(fStatGeEquiv a r).apply_symm_apply, card_ofPartition] at hc; omega),
      by rw [ofPartition_toPartition]; exact μ.2⟩
  left_inv p := Subtype.ext (ofPartition_injective (by
    dsimp only; simp only [ofPartition_toPartition, (fStatGeEquiv a r).symm_apply_apply]))
  right_inv q := ofPartition_injective (by
    dsimp only; set μ := (fStatGeEquiv a r).symm (ofPartition q)
    have hc := card_fStatGeEquiv a r μ
    rw [(fStatGeEquiv a r).apply_symm_apply, card_ofPartition] at hc
    have hcard : μ.1.card = n := by omega
    have hsub : (⟨ofPartition (μ.1.toPartition hcard), by rw [ofPartition_toPartition]; exact μ.2⟩ :
        {ν : YoungDiagram // r ≤ fStat a ν}) = μ := Subtype.ext (ofPartition_toPartition hcard)
    rw [ofPartition_toPartition, hsub, (fStatGeEquiv a r).apply_symm_apply])

/-- Number of partitions of `n` with `r ≤ fStat a (ofPartition p)`. -/
theorem card_partition_ge_fStat (a : Fin 2) (r n : ℕ) :
    Fintype.card {p : Nat.Partition n // r ≤ fStat a (ofPartition p)} =
      if r * (r + a.val) ≤ n then Fintype.card (Nat.Partition (n - r * (r + a.val))) else 0 := by
  split_ifs with h; · exact Fintype.card_congr (partitionGeFStatEquiv h)
  · rw [Fintype.card_eq_zero_iff]; refine ⟨fun p ↦ ?_⟩
    have hc := card_fStatGeEquiv a r ⟨ofPartition p.1, p.2⟩; rw [card_ofPartition] at hc; omega

private lemma card_split_succ {α : Type*} [Fintype α] (f : α → ℕ) (r : ℕ) :
    Fintype.card {x : α // f x = r} + Fintype.card {x : α // r + 1 ≤ f x} =
      Fintype.card {x : α // r ≤ f x} := by
  classical
  simp only [Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Number of partitions of `n` with `fStat a (ofPartition p) = r`. -/
theorem card_partition_eq_fStat (a : Fin 2) (r n : ℕ) :
    Fintype.card {p : Nat.Partition n // fStat a (ofPartition p) = r} =
      (if r * (r + a.val) ≤ n then Fintype.card (Nat.Partition (n - r * (r + a.val))) else 0) -
        (if (r + 1) * (r + 1 + a.val) ≤ n then
          Fintype.card (Nat.Partition (n - (r + 1) * (r + 1 + a.val))) else 0) := by
  have hadd := card_split_succ (fun p : Nat.Partition n ↦ fStat a (ofPartition p)) r
  rw [card_partition_ge_fStat, card_partition_ge_fStat] at hadd; omega

private def stairParts (b r : ℕ) : Multiset ℕ := (Finset.range r).val.map (fun j ↦ 2 * j + b)

private lemma stairParts_le_iff {b r n : ℕ} (p : Nat.Partition n) :
    stairParts b r ≤ p.parts ↔ ∀ j < r, 2 * j + b ∈ p.parts := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h j hj ↦ Multiset.one_le_count_iff_mem.mp ((Multiset.one_le_count_iff_mem.mpr
    (Multiset.mem_map.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)).trans (h (2 * j + b))), fun h x ↦ ?_⟩
  by_cases hx : x ∈ stairParts b r
  · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    have hcnt : (stairParts b r).count (2 * j + b) ≤ 1 := Multiset.nodup_iff_count_le_one.mp
      ((Finset.range r).nodup.map (f := fun j ↦ 2 * j + b) fun _ _ he ↦ by
        dsimp only at he; omega) (2 * j + b)
    have hp := Multiset.one_le_count_iff_mem.mpr (h j (Finset.mem_range.mp hj)); omega
  · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _

private lemma sum_stairParts (a : Fin 2) (r : ℕ) :
    (stairParts (a.val + 1) r).sum = r * (r + a.val) := by
  change ∑ j ∈ Finset.range r, (2 * j + (a.val + 1)) = r * (r + a.val)
  induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ, ih]; ring

private def partitionGeStairEquiv {a : Fin 2} {r n : ℕ} (h : r * (r + a.val) ≤ n) :
    {p : Nat.Partition n // ∀ j < r, 2 * j + (a.val + 1) ∈ p.parts} ≃
      Nat.Partition (n - r * (r + a.val)) where
  toFun p := ⟨p.1.parts - stairParts (a.val + 1) r,
    fun hmem ↦ p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem), by
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel ((stairParts_le_iff p.1).mpr p.2))
      rw [Multiset.sum_add, p.1.parts_sum, sum_stairParts] at hs; omega⟩
  invFun q := ⟨⟨q.parts + stairParts (a.val + 1) r, fun {i} hi ↦ by
      rcases Multiset.mem_add.mp hi with hiq | his; · exact q.parts_pos hiq
      · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp his; omega,
    by rw [Multiset.sum_add, q.parts_sum, sum_stairParts]; omega⟩, fun j hj ↦
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))⟩
  left_inv p := Subtype.ext (Nat.Partition.ext
    (Multiset.sub_add_cancel ((stairParts_le_iff p.1).mpr p.2)))
  right_inv q := Nat.Partition.ext Multiset.add_sub_cancel_right

private lemma card_fStat_eq_of_ge_stair (a : Fin 2) (n r : ℕ) (g : Nat.Partition n → ℕ)
    (hge : ∀ k, k ≤ r + 1 → ∀ p : Nat.Partition n,
      k ≤ g p ↔ ∀ j < k, 2 * j + (a.val + 1) ∈ p.parts) :
    Fintype.card {p : Nat.Partition n // fStat a (ofPartition p) = r} =
      Fintype.card {p : Nat.Partition n // g p = r} := by
  have hg (k : ℕ) (hk : k ≤ r + 1) : Fintype.card {p : Nat.Partition n // k ≤ g p} =
      Fintype.card {p : Nat.Partition n // k ≤ fStat a (ofPartition p)} := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (hge k hk)), card_partition_ge_fStat]
    split_ifs with h; · exact Fintype.card_congr (partitionGeStairEquiv h)
    · rw [Fintype.card_eq_zero_iff]; refine ⟨fun p ↦ ?_⟩
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel ((stairParts_le_iff p.1).mpr p.2))
      rw [Multiset.sum_add, p.1.parts_sum, sum_stairParts] at hs; omega
  have h1 := card_split_succ g r
  have h2 := card_split_succ (fun p : Nat.Partition n ↦ fStat a (ofPartition p)) r
  rw [hg r (Nat.le_succ r), hg (r + 1) le_rfl] at h1; omega

/-- Equinumerosity between `PSq n r` and partitions of `n` with `oddMex = 2 * r + 1`. -/
theorem card_psq_eq_card_oddMex (n r : ℕ) :
    Fintype.card (PSq n r) = Fintype.card {p : Nat.Partition n // oddMex p = 2 * r + 1} := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [sqrank_def])]
  refine (card_fStat_eq_of_ge_stair 0 n r (fun p ↦ (oddMex p - 1) / 2) fun k _ p ↦ ?_).trans
    (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by cases odd_oddMex p; omega))
  obtain ⟨m, hm⟩ := odd_oddMex p
  have hle : 2 * k + 1 ≤ oddMex p ↔ ∀ j < k, 2 * j + 1 ∈ p.parts := by
    refine ⟨fun _ j hj ↦ (oddMex_eq_iff.mp rfl).2.2 (2 * j + 1) ⟨j, rfl⟩ (by omega), fun h ↦ ?_⟩
    by_contra! hlt; exact (oddMex_eq_iff.mp rfl).2.1 (hm ▸ h m (by omega))
  simpa [hm, show m + m + 1 - 1 = 2 * m by omega] using hle

/-- Equinumerosity between `PRe n r'` and partitions of `n` with `evenMex = 2 * r' + 2`. -/
theorem card_pre_eq_card_evenMex (n r' : ℕ) :
    Fintype.card (PRe n r') = Fintype.card {p : Nat.Partition n // evenMex p = 2 * r' + 2} := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [rerank_def])]
  refine (card_fStat_eq_of_ge_stair 1 n r' (fun p ↦ (evenMex p - 2) / 2) fun k _ p ↦ ?_).trans
    (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by
      obtain ⟨⟨m, hm⟩, _⟩ := even_evenMex p; omega))
  obtain ⟨⟨m, hm⟩, _⟩ := even_evenMex p
  have hle : 2 * k + 2 ≤ evenMex p ↔ ∀ j < k, 2 * j + 2 ∈ p.parts := by
    refine ⟨fun _ j hj ↦ (evenMex_eq_iff.mp rfl).2.2.2 (2 * j + 2) ⟨j + 1, by ring⟩
      (by omega) (by omega), fun h ↦ ?_⟩
    by_contra! hlt; exact (evenMex_eq_iff.mp rfl).2.2.1
      ((by omega : evenMex p = 2 * (m - 1) + 2) ▸ h (m - 1) (by omega))
  simpa [show (evenMex p - 2) / 2 = m - 1 by omega, show k ≤ m - 1 ↔ 2 * k + 2 ≤ evenMex p
    by omega] using hle

/-- Generating series for partitions with `fStat a (ofPartition p) = r`. -/
theorem powerSeriesMk_card_fStat_eq {R : Type*} [CommRing R] (a : Fin 2) (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card {p : Nat.Partition n // fStat a (ofPartition p) = r} :
        R)) = (PowerSeries.X : R⟦X⟧) ^ (r * (r + a.val)) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1 + a.val)) * Nat.Partition.partitionSeries R := by
  ext n; rw [PowerSeries.coeff_mk, mul_sub, mul_one, sub_mul, ← pow_add, map_sub,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    Nat.Partition.coeff_partitionSeries, Nat.Partition.coeff_partitionSeries,
    show r * (r + a.val) + (2 * r + 1 + a.val) = (r + 1) * (r + 1 + a.val) by ring]
  have hnat := card_split_succ (fun p : Nat.Partition n ↦ fStat a (ofPartition p)) r
  rw [card_partition_ge_fStat, card_partition_ge_fStat] at hnat
  have hcast := congrArg (Nat.cast (R := R)) hnat
  simp only [Nat.cast_add, apply_ite (Nat.cast (R := R)), Nat.cast_zero] at hcast
  exact eq_sub_of_add_eq hcast

/-- Generating series for `PSq n r` (`sqrank = r`). -/
theorem powerSeriesMk_card_psq {R : Type*} [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card (PSq n r) : R)) = (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) * Nat.Partition.partitionSeries R := by
  have heq : (fun n ↦ (Fintype.card (PSq n r) : R)) = fun n ↦
      (Fintype.card {p : Nat.Partition n // fStat 0 (ofPartition p) = r} : R) := funext fun n ↦
    congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [sqrank_def]))
  rw [heq, powerSeriesMk_card_fStat_eq 0 r, Fin.val_zero, add_zero, add_zero, ← sq]

/-- Generating series for `PRe n r'` (`rerank = r'`). -/
theorem powerSeriesMk_card_pre {R : Type*} [CommRing R] (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card (PRe n r') : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        Nat.Partition.partitionSeries R := by
  have heq : (fun n ↦ (Fintype.card (PRe n r') : R)) = fun n ↦
      (Fintype.card {p : Nat.Partition n // fStat 1 (ofPartition p) = r'} : R) := funext fun n ↦
    congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by rw [rerank_def]))
  rw [heq, powerSeriesMk_card_fStat_eq 1 r', Fin.val_one, show 2 * r' + 1 + 1 = 2 * r' + 2 by ring]

/-- Equality of generating series for `oddMex = 2 * r + 1` and `PSq _ r`. -/
theorem powerSeriesMk_card_oddMex_eq_psq {R : Type*} [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card {p : Nat.Partition n // oddMex p = 2 * r + 1} : R)) =
      PowerSeries.mk (fun n ↦ (Fintype.card (PSq n r) : R)) := by
  ext n; simp [card_psq_eq_card_oddMex]

/-- Equality of generating series for `evenMex = 2 * r' + 2` and `PRe _ r'`. -/
theorem powerSeriesMk_card_evenMex_eq_pre {R : Type*} [CommRing R] (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card {p : Nat.Partition n // evenMex p = 2 * r' + 2} : R)) =
      PowerSeries.mk (fun n ↦ (Fintype.card (PRe n r') : R)) := by
  ext n; simp [card_pre_eq_card_evenMex]

/-! ### 4. Infinite Euler Products and `Ring.inverse` Denominator Identities -/

/-- Series for `∏_{m ≥ 1, m ≠ k} (1 - X^m)`, defined as `pentagonalSeries R * ∑ X^{k j}`. -/
noncomputable def eulerExclSeries (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.pentagonalSeries R * PowerSeries.mk fun n ↦ if k ∣ n then (1 : R) else 0

/-- Geometric series inverse relation `(1 - X ^ k) * ∑_{j ≥ 0} X ^ (k * j) = 1` for `1 ≤ k`. -/
theorem one_sub_X_pow_mul_mk_dvd {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ k) * (PowerSeries.mk fun n ↦ if k ∣ n then (1 : R) else 0) =
      1 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [show ¬ k ≤ 0 by omega]
  · simp only [hn.ne', ↓reduceIte]; by_cases hkn : k ≤ n
    · simp [hkn, show k ∣ n - k ↔ k ∣ n by
        rw [← Nat.dvd_add_self_right (m := k) (n := n - k), Nat.sub_add_cancel hkn]]
    · have hndvd : ¬ k ∣ n := fun hd ↦ hkn (Nat.le_of_dvd hn hd); simp [hkn, hndvd]

/-- Multiplying `eulerExclSeries R k` by `(1 - X ^ k)` restores `PowerSeries.pentagonalSeries R`. -/
theorem one_sub_X_pow_mul_eulerExclSeries {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ k) * eulerExclSeries R k = PowerSeries.pentagonalSeries R := by
  dsimp only [eulerExclSeries]; rw [mul_left_comm, one_sub_X_pow_mul_mk_dvd hk, mul_one]

/-- Coefficient stabilization of `∏ m ∈ s, (1 - X ^ m)` (`m ≥ 1, m ≠ k`) at `eulerExclSeries`. -/
theorem coeff_prod_one_sub_X_pow_excl_eventually_eq {R : Type*} [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) : ∀ᶠ s : Finset {m : ℕ // 1 ≤ m ∧ m ≠ k} in Filter.atTop,
      (∏ m ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)).coeff n = (eulerExclSeries R k).coeff n := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun j : Fin (n + 1) ↦
    PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R j.1)
  refine Filter.eventually_atTop.mpr ⟨(t₀.erase (k - 1)).attach.map
    ⟨fun i ↦ ⟨i.1 + 1, Nat.succ_pos _, fun h ↦ (Finset.mem_erase.mp i.2).1 (by omega)⟩,
      fun _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))⟩, fun s hs ↦ ?_⟩
  let t : Finset ℕ := insert (k - 1) (s.image fun m ↦ m.1 - 1)
  have ht_sub : t₀ ⊆ t := fun i hi ↦ by
    by_cases hik : i = k - 1; · exact hik ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i + 1, Nat.succ_pos _,
        fun h ↦ hik (by omega)⟩, hs (Finset.mem_map.mpr ⟨⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩,
        Finset.mem_attach _ _, rfl⟩), Nat.succ_sub_one i⟩)
  have hprod : (1 - (PowerSeries.X : R⟦X⟧) ^ k) * (∏ m ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      ∏ i ∈ t, (1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) := by
    have hnot : k - 1 ∉ s.image (fun m : {m : ℕ // 1 ≤ m ∧ m ≠ k} ↦ m.1 - 1) := by
      rw [Finset.mem_image]; rintro ⟨m, _, hm⟩; have := m.2.1; have := m.2.2; omega
    dsimp only [t]; rw [Finset.prod_insert hnot, Nat.sub_add_cancel hk, Finset.prod_image]
    · congr 1; exact Finset.prod_congr rfl fun m _ ↦ by rw [Nat.sub_add_cancel m.2.1]
    · exact fun x _ y _ hxy ↦ Subtype.ext (by have := x.2.1; have := y.2.1; omega)
  suffices hstrong : ∀ j ≤ n, (∏ m ∈ s, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)).coeff j =
      (eulerExclSeries R k).coeff j from hstrong n le_rfl
  intro j; induction j using Nat.strong_induction_on with | ind j ih =>
    intro hj
    have hmulj := ht₀ t ht_sub ⟨j, Nat.lt_succ_of_le hj⟩
    rw [← hprod, ← one_sub_X_pow_mul_eulerExclSeries hk, sub_mul, one_mul, map_sub,
      PowerSeries.coeff_X_pow_mul', sub_mul, one_mul, map_sub,
      PowerSeries.coeff_X_pow_mul'] at hmulj
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte] at hmulj; rw [ih (j - k) (by omega) (by omega)] at hmulj
      exact sub_left_inj.mp hmulj
    · simp only [hkj, ↓reduceIte, sub_zero] at hmulj; exact hmulj

/-- Infinite Euler product convergence with one excluded factor `m ≠ k`. -/
theorem hasProd_one_sub_X_pow_excl {R : Type*} [CommRing R] [TopologicalSpace R] {k : ℕ}
    (hk : 1 ≤ k) : HasProd (fun m : {m : ℕ // 1 ≤ m ∧ m ≠ k} ↦
      (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) (eulerExclSeries R k) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun n ↦ tendsto_nhds_of_eventually_eq (coeff_prod_one_sub_X_pow_excl_eventually_eq hk n)

/-- Equality form of the infinite Euler product with one excluded factor `m ≠ k`. -/
theorem tprod_one_sub_X_pow_excl {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) : (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ k},
      (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) = eulerExclSeries R k :=
  (hasProd_one_sub_X_pow_excl hk).tprod_eq

/-- Re-inserting `(1 - X ^ k)` into `∏' m ≠ k, (1 - X ^ m)` gives `∏' m, (1 - X ^ (m + 1))`. -/
theorem one_sub_X_pow_mul_tprod_one_sub_X_pow_excl {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ k) *
        (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ k}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      ∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) := by
  rw [tprod_one_sub_X_pow_excl hk, one_sub_X_pow_mul_eulerExclSeries hk,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow]

/-- Re-inserting `(1 - X ^ k)` into `∏' m ≠ k, (1 - X ^ m)` gives `pentagonalSeries R`. -/
theorem one_sub_X_pow_mul_tprod_one_sub_X_pow_excl_eq_pentagonal {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ k) * (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ k},
      (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) = PowerSeries.pentagonalSeries R := by
  rw [tprod_one_sub_X_pow_excl hk, one_sub_X_pow_mul_eulerExclSeries hk]

private lemma ringInverse_eq_of_mul_eq_one {A : Type*} [CommMonoidWithZero A] {a b : A}
    (h : a * b = 1) : Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, h, (mul_comm b a).trans h⟩

/-- `Ring.inverse` of `∏' m, (1 - X ^ (m + 1))` equals `Nat.Partition.partitionSeries R`. -/
theorem ringInverse_tprod_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] : Ring.inverse (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) =
      Nat.Partition.partitionSeries R := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
  exact ringInverse_eq_of_mul_eq_one (Nat.Partition.pentagonalSeries_mul_partitionSeries R)

/-- `Ring.inverse` of `∏' m ≠ k, (1 - X ^ m)` is `(1 - X ^ k) * partitionSeries R`. -/
theorem ringInverse_tprod_one_sub_X_pow_excl {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 1 ≤ k) :
    Ring.inverse (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ k}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      (1 - (PowerSeries.X : R⟦X⟧) ^ k) * Nat.Partition.partitionSeries R := by
  rw [tprod_one_sub_X_pow_excl hk]; refine ringInverse_eq_of_mul_eq_one ?_
  rw [← mul_assoc, mul_comm (eulerExclSeries R k) (1 - (PowerSeries.X : R⟦X⟧) ^ k),
    one_sub_X_pow_mul_eulerExclSeries hk, Nat.Partition.pentagonalSeries_mul_partitionSeries]

end Papers.arxiv_2605_30806
