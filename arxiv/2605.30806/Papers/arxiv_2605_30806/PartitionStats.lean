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

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Durfee Rectangle Decomposition, Rim-Hook Stripping, `sqrank`, and `rerank`

Formalizes `sqrank` ($f^{(0)}$), `rerank` ($f^{(1)}$), Durfee rectangle decomposition, rim-hook
stripping $\Psi^{(a)}$, residual diagram $R_a(\mu)$, insertion data $Q_a(\mu)$, and Example 1
from Miyazawa–Takagi (§2.2, §6, §7.1). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram
open scoped BigOperators Finset

/-! ### 1. Durfee Square / Rectangle Decomposition -/

/-- Side height `n_a(μ)` of the maximal `n × (n + a)` rectangle in `μ`. -/
def durfeeRect (a : Fin 2) (μ : YoungDiagram) : ℕ := μ.frobeniusCritIdx a.val
theorem durfeeRect_def (a : Fin 2) (μ : YoungDiagram) :
    durfeeRect a μ = μ.frobeniusCritIdx a.val := (rfl)
@[simp] theorem durfeeRect_zero (μ : YoungDiagram) : durfeeRect 0 μ = μ.durfee := by
  simp [durfeeRect_def]
@[simp] theorem lt_durfeeRect_iff {a : Fin 2} {μ : YoungDiagram} {i : ℕ} :
    i < durfeeRect a μ ↔ (i, i + a.val) ∈ μ := lt_frobeniusCritIdx_iff
theorem le_durfeeRect_iff_subset {a : Fin 2} {μ : YoungDiagram} {d : ℕ} :
    d ≤ durfeeRect a μ ↔ ∀ i < d, ∀ j < d + a.val, (i, j) ∈ μ := by
  refine ⟨fun hd i hi j hj ↦ μ.up_left_mem (by omega) (by omega)
    (lt_durfeeRect_iff.mp (by omega : d - 1 < durfeeRect a μ)), fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd; · exact Nat.zero_le _
  · have := lt_durfeeRect_iff.mpr (h (d - 1) (by omega) (d - 1 + a.val) (by omega)); omega
@[simp] theorem durfeeRect_bot (a : Fin 2) : durfeeRect a ⊥ = 0 := by simp [durfeeRect_def]
theorem durfeeRect_le_durfee (a : Fin 2) (μ : YoungDiagram) : durfeeRect a μ ≤ μ.durfee :=
  μ.frobeniusCritIdx_le_durfee a.val

private theorem wing_mem_bounds {a : Fin 2} {μ : YoungDiagram} {i j : ℕ}
    (h : (i, j + durfeeRect a μ + a.val) ∈ μ) : i < durfeeRect a μ ∧ j < μ.card := by
  have hc : μ.rowLen i ≤ μ.card :=
    (μ.rowLen_eq_card (i := i)).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have hr := mem_iff_lt_rowLen.mp h
  refine ⟨?_, by omega⟩
  by_contra! hle; exact lt_irrefl _ (lt_durfeeRect_iff.mpr (μ.up_left_mem hle (by omega) h))

private theorem leg_mem_bounds {a : Fin 2} {μ : YoungDiagram} {i j : ℕ}
    (h : (durfeeRect a μ + i, j) ∈ μ) : j < durfeeRect a μ + a.val ∧ i < μ.card := by
  have hc : μ.colLen j ≤ μ.card :=
    (μ.colLen_eq_card (j := j)).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have hl := mem_iff_lt_colLen.mp h
  refine ⟨?_, by omega⟩
  by_contra! hle; exact lt_irrefl _ (lt_durfeeRect_iff.mpr (μ.up_left_mem (by omega) hle h))

/-- Right wing `A_a(μ)` outside the Durfee square/rectangle `D_a(μ)`. -/
def wing (a : Fin 2) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (durfeeRect a μ) ×ˢ Finset.range μ.card).filter
    fun c ↦ (c.1, c.2 + durfeeRect a μ + a.val) ∈ μ
  isLowerSet := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hc ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem hi (by omega) hc.2⟩
theorem wing_def (a : Fin 2) (μ : YoungDiagram) :
    (wing a μ).cells = (Finset.range (durfeeRect a μ) ×ˢ Finset.range μ.card).filter
      fun c ↦ (c.1, c.2 + durfeeRect a μ + a.val) ∈ μ := (rfl)
@[simp] theorem mem_wing {a : Fin 2} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ wing a μ ↔ (c.1, c.2 + durfeeRect a μ + a.val) ∈ μ := by
  simp only [← mem_cells, wing_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h ↦ let ⟨hi, hj⟩ := wing_mem_bounds h; ⟨⟨hi, hj⟩, h⟩⟩
theorem wing_colLen_le (a : Fin 2) (μ : YoungDiagram) : (wing a μ).colLen 0 ≤ durfeeRect a μ := by
  by_contra! hlt
  have hm := (mem_wing (a := a) (μ := μ)).mp (mem_iff_lt_colLen.mpr hlt); dsimp only at hm
  exact lt_irrefl _ (lt_durfeeRect_iff.mpr (μ.up_left_mem le_rfl (by omega) hm))
@[simp] theorem wing_zero (μ : YoungDiagram) : wing 0 μ = μ.durfeeRightArm.transpose := by
  ext ⟨i, j⟩; simp [add_comm j μ.durfee]
@[simp] theorem wing_bot (a : Fin 2) : wing a ⊥ = ⊥ := by ext ⟨i, j⟩; simp
theorem rowLen_wing (a : Fin 2) (μ : YoungDiagram) (i : ℕ) : (wing a μ).rowLen i =
    if i < durfeeRect a μ then μ.rowLen i - (durfeeRect a μ + a.val) else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_; rw [← mem_iff_lt_rowLen, mem_wing, mem_iff_lt_rowLen]
  dsimp only; split_ifs with hi; · omega
  · exact ⟨fun h ↦ absurd (lt_durfeeRect_iff.mpr (μ.up_left_mem (Nat.not_lt.mp hi) (by omega)
      (mem_iff_lt_rowLen.mpr h))) (lt_irrefl _), fun h ↦ by omega⟩

/-- Bottom leg `L_a(μ)` below the Durfee square/rectangle `D_a(μ)`. -/
def legDiag (a : Fin 2) (μ : YoungDiagram) : YoungDiagram where
  cells := (Finset.range μ.card ×ˢ Finset.range (durfeeRect a μ + a.val)).filter
    fun c ↦ (durfeeRect a μ + c.1, c.2) ∈ μ
  isLowerSet := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hc ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨by omega, by omega⟩, μ.up_left_mem (by omega) hj hc.2⟩
theorem legDiag_def (a : Fin 2) (μ : YoungDiagram) :
    (legDiag a μ).cells = (Finset.range μ.card ×ˢ Finset.range (durfeeRect a μ + a.val)).filter
      fun c ↦ (durfeeRect a μ + c.1, c.2) ∈ μ := (rfl)
@[simp] theorem mem_legDiag {a : Fin 2} {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ legDiag a μ ↔ (durfeeRect a μ + c.1, c.2) ∈ μ := by
  simp only [← mem_cells, legDiag_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h ↦ let ⟨hj, hi⟩ := leg_mem_bounds h; ⟨⟨hi, hj⟩, h⟩⟩
theorem legDiag_rowLen_le (a : Fin 2) (μ : YoungDiagram) :
    (legDiag a μ).rowLen 0 ≤ durfeeRect a μ + a.val := by
  by_contra! hlt
  have hm := (mem_legDiag (a := a) (μ := μ)).mp (mem_iff_lt_rowLen.mpr hlt); dsimp only at hm
  exact lt_irrefl _ (lt_durfeeRect_iff.mpr (μ.up_left_mem (by omega) le_rfl hm))
@[simp] theorem legDiag_zero (μ : YoungDiagram) : legDiag 0 μ = μ.durfeeBottomLeg := by
  ext ⟨i, j⟩; simp
@[simp] theorem legDiag_bot (a : Fin 2) : legDiag a ⊥ = ⊥ := by ext ⟨i, j⟩; simp

private theorem fst_lt_of_colLen_le {α : YoungDiagram} {d : ℕ} (hα : α.colLen 0 ≤ d)
    {c : ℕ × ℕ} (hc : c ∈ α) : c.1 < d := (lt_colLen_zero_of_mem hc).trans_le hα
private theorem snd_lt_of_rowLen_le {β : YoungDiagram} {m : ℕ} (hβ : β.rowLen 0 ≤ m)
    {c : ℕ × ℕ} (hc : c ∈ β) : c.2 < m :=
  (mem_iff_lt_rowLen.mp hc).trans_le ((β.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hβ)

/-- Reconstructs a Young diagram with `durfeeRect a = d` from a `d × (d + a)` rectangle, a wing
`α` (`colLen 0 ≤ d`), and a leg `β` (`rowLen 0 ≤ d + a`). -/
def ofDurfeeRectDecomp (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) : YoungDiagram where
  cells := Finset.range d ×ˢ Finset.range (d + a.val) ∪
    α.cells.image (fun c ↦ (c.1, c.2 + d + a.val)) ∪ β.cells.image (fun c ↦ (d + c.1, c.2))
  isLowerSet := fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hm ↦ by
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, mem_cells] at hm ⊢
    rcases hm with ((⟨_, _⟩ | ⟨⟨i, j⟩, hij, he⟩) | ⟨⟨i, j⟩, hij, he⟩)
    · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; have := fst_lt_of_colLen_le hα hij
      exact Or.inl (if hc₂ : c₂ < d + a.val then Or.inl ⟨by omega, hc₂⟩ else
        Or.inr ⟨(r₂, c₂ - (d + a.val)), α.up_left_mem hr (by omega) hij, Prod.ext rfl (by omega)⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; have := snd_lt_of_rowLen_le hβ hij
      exact if hr₂ : r₂ < d then Or.inl (Or.inl ⟨hr₂, by omega⟩) else
        Or.inr ⟨(r₂ - d, c₂), β.up_left_mem (by omega) hc hij, Prod.ext (by omega) rfl⟩
theorem ofDurfeeRectDecomp_def (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) :
    (ofDurfeeRectDecomp a d α β hα hβ).cells = Finset.range d ×ˢ Finset.range (d + a.val) ∪
      α.cells.image (fun c ↦ (c.1, c.2 + d + a.val)) ∪
      β.cells.image (fun c ↦ (d + c.1, c.2)) := (rfl)

@[simp] theorem mem_ofDurfeeRectDecomp {a : Fin 2} {d : ℕ} {α β : YoungDiagram}
    {hα : α.colLen 0 ≤ d} {hβ : β.rowLen 0 ≤ d + a.val} {c : ℕ × ℕ} :
    c ∈ ofDurfeeRectDecomp a d α β hα hβ ↔ (c.1 < d ∧ c.2 < d + a.val) ∨
      (d + a.val ≤ c.2 ∧ (c.1, c.2 - (d + a.val)) ∈ α) ∨ (d ≤ c.1 ∧ (c.1 - d, c.2) ∈ β) := by
  rw [← mem_cells, ofDurfeeRectDecomp_def]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_image, mem_cells]
  refine ⟨?_, ?_⟩
  · rintro ((h | ⟨⟨i, j⟩, hij, he⟩) | ⟨⟨i, j⟩, hij, he⟩)
    · exact Or.inl h
    · obtain ⟨hi, hc⟩ := Prod.mk.inj he
      exact Or.inr (Or.inl ⟨by omega, by simpa [← hi, ← hc, add_assoc] using hij⟩)
    · obtain ⟨hi, hj⟩ := Prod.mk.inj he
      exact Or.inr (Or.inr ⟨by omega, by simpa [← hi, ← hj] using hij⟩)
  · rintro (h | ⟨_, hα'⟩ | ⟨_, hβ'⟩)
    exacts [Or.inl (Or.inl h),
      Or.inl (Or.inr ⟨(c.1, c.2 - (d + a.val)), hα', Prod.ext rfl (by dsimp; omega)⟩),
      Or.inr ⟨(c.1 - d, c.2), hβ', Prod.ext (by dsimp; omega) rfl⟩]

@[simp] theorem durfeeRect_ofDurfeeRectDecomp (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) :
    durfeeRect a (ofDurfeeRectDecomp a d α β hα hβ) = d := by
  refine le_antisymm ?_ (le_durfeeRect_iff_subset.mpr fun i hi j hj ↦
    mem_ofDurfeeRectDecomp.mpr (Or.inl ⟨hi, hj⟩))
  rw [← not_lt, lt_durfeeRect_iff, mem_ofDurfeeRectDecomp]; rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  exacts [lt_irrefl d h, lt_irrefl d (fst_lt_of_colLen_le hα h),
    lt_irrefl (d + a.val) (snd_lt_of_rowLen_le hβ h)]

@[simp] theorem wing_ofDurfeeRectDecomp (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) :
    wing a (ofDurfeeRectDecomp a d α β hα hβ) = α := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_wing, durfeeRect_ofDurfeeRectDecomp, mem_ofDurfeeRectDecomp]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨by omega, by simpa [add_assoc] using h⟩)⟩
  rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, h⟩); · omega
  · simpa [add_assoc] using h
  · have := snd_lt_of_rowLen_le hβ h; dsimp only at this; omega

@[simp] theorem legDiag_ofDurfeeRectDecomp (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) :
    legDiag a (ofDurfeeRectDecomp a d α β hα hβ) = β := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_legDiag, durfeeRect_ofDurfeeRectDecomp, mem_ofDurfeeRectDecomp]
  refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨by omega, by simpa using h⟩)⟩
  rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, h⟩); · omega
  · have := fst_lt_of_colLen_le hα h; dsimp only at this; omega
  · simpa using h

@[simp] theorem ofDurfeeRectDecomp_durfeeRect (a : Fin 2) (μ : YoungDiagram) :
    ofDurfeeRectDecomp a (durfeeRect a μ) (wing a μ) (legDiag a μ)
      (wing_colLen_le a μ) (legDiag_rowLen_le a μ) = μ := by
  ext ⟨r, c⟩; simp only [mem_cells, mem_ofDurfeeRectDecomp, mem_wing, mem_legDiag]
  refine ⟨?_, fun hrc ↦ ?_⟩
  · rintro (⟨hr, hc⟩ | ⟨hc, hm⟩ | ⟨hr, hm⟩)
    · exact le_durfeeRect_iff_subset.mp le_rfl r hr c hc
    · simpa [show c - (durfeeRect a μ + a.val) + durfeeRect a μ + a.val = c by omega] using hm
    · simpa [Nat.add_sub_of_le hr] using hm
  · rcases lt_or_ge r (durfeeRect a μ) with hr | hr <;>
      rcases lt_or_ge c (durfeeRect a μ + a.val) with hc | hc
    exacts [Or.inl ⟨hr, hc⟩,
      Or.inr (Or.inl ⟨hc, by simpa [add_assoc, Nat.sub_add_cancel hc] using hrc⟩),
      Or.inr (Or.inr ⟨hr, by simpa [Nat.add_sub_of_le hr] using hrc⟩),
      absurd (lt_durfeeRect_iff.mpr (μ.up_left_mem hr hc hrc)) (lt_irrefl _)]

@[simp] theorem card_ofDurfeeRectDecomp (a : Fin 2) (d : ℕ) (α β : YoungDiagram)
    (hα : α.colLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d + a.val) :
    (ofDurfeeRectDecomp a d α β hα hβ).card = d * (d + a.val) + α.card + β.card := by
  change #(ofDurfeeRectDecomp a d α β hα hβ).cells = _; rw [ofDurfeeRectDecomp_def]
  have hd1 : Disjoint (Finset.range d ×ˢ Finset.range (d + a.val))
      (α.cells.image (fun c ↦ (c.1, c.2 + d + a.val))) :=
    Finset.disjoint_left.mpr fun ⟨r, c⟩ h1 h2 ↦ by
      obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp h2; obtain ⟨_, rfl⟩ := Prod.mk.inj he
      simp only [Finset.mem_product, Finset.mem_range] at h1; omega
  have hd2 : Disjoint (Finset.range d ×ˢ Finset.range (d + a.val) ∪
      α.cells.image (fun c ↦ (c.1, c.2 + d + a.val))) (β.cells.image (fun c ↦ (d + c.1, c.2))) :=
    Finset.disjoint_left.mpr fun ⟨r, c⟩ h1 h2 ↦ by
      obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp h2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        mem_cells] at h1
      rcases h1 with ⟨_, _⟩ | ⟨⟨i', j'⟩, hij', he'⟩; · omega
      · obtain ⟨_, _⟩ := Prod.mk.inj he'; have := fst_lt_of_colLen_le hα hij'; omega
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_product,
    Finset.card_range, Finset.card_range,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have := Prod.mk.inj h; exact Prod.ext (by omega) (by omega))]

theorem card_eq_durfeeRect_add_wing_add_leg (a : Fin 2) (μ : YoungDiagram) :
    μ.card = durfeeRect a μ * (durfeeRect a μ + a.val) + (wing a μ).card + (legDiag a μ).card := by
  conv_lhs => rw [← ofDurfeeRectDecomp_durfeeRect a μ]; exact card_ofDurfeeRectDecomp _ _ _ _ _ _

/-- Bijective Durfee rectangle decomposition of Young diagrams with `durfeeRect a μ = d`. -/
def durfeeRectDecompEquiv (a : Fin 2) (d : ℕ) :
    {μ : YoungDiagram // durfeeRect a μ = d} ≃
      {α : YoungDiagram // α.colLen 0 ≤ d} × {β : YoungDiagram // β.rowLen 0 ≤ d + a.val} where
  toFun μ := (⟨wing a μ.1, (wing_colLen_le a μ.1).trans_eq μ.2⟩,
    ⟨legDiag a μ.1, (legDiag_rowLen_le a μ.1).trans (by omega)⟩)
  invFun p := ⟨ofDurfeeRectDecomp a d p.1.1 p.2.1 p.1.2 p.2.2,
    durfeeRect_ofDurfeeRectDecomp a d p.1.1 p.2.1 p.1.2 p.2.2⟩
  left_inv := by rintro ⟨μ, rfl⟩; ext1; exact ofDurfeeRectDecomp_durfeeRect a μ
  right_inv := by
    rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
    exact Prod.ext (Subtype.ext (wing_ofDurfeeRectDecomp a d α β hα hβ))
      (Subtype.ext (legDiag_ofDurfeeRectDecomp a d α β hα hβ))

@[simp] theorem durfeeRectDecompEquiv_apply (a : Fin 2) (d : ℕ)
    (μ : {μ : YoungDiagram // durfeeRect a μ = d}) : durfeeRectDecompEquiv a d μ =
    (⟨wing a μ.1, (wing_colLen_le a μ.1).trans_eq μ.2⟩,
     ⟨legDiag a μ.1, (legDiag_rowLen_le a μ.1).trans (by omega)⟩) := (rfl)
@[simp] theorem durfeeRectDecompEquiv_symm_apply (a : Fin 2) (d : ℕ)
    (p : {α : YoungDiagram // α.colLen 0 ≤ d} × {β : YoungDiagram // β.rowLen 0 ≤ d + a.val}) :
    (durfeeRectDecompEquiv a d).symm p = ⟨ofDurfeeRectDecomp a d p.1.1 p.2.1 p.1.2 p.2.2,
      durfeeRect_ofDurfeeRectDecomp a d p.1.1 p.2.1 p.1.2 p.2.2⟩ := (rfl)

/-! ### 2. Rim-Hook Stripping Bijection `Ψ^(a)` -/

/-- One rim-hook stripping step of arm length `W - 1` from row `0` when `W ≤ μ.rowLen 0`. -/
def stripStep (W : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if W ≤ μ.rowLen 0 then μ.removeRimHook (0, μ.rowLen 0 - W) else μ
theorem stripStep_def (W : ℕ) (μ : YoungDiagram) :
    stripStep W μ = if W ≤ μ.rowLen 0 then μ.removeRimHook (0, μ.rowLen 0 - W) else μ := (rfl)
theorem stripStep_of_lt {W : ℕ} {μ : YoungDiagram} (h : μ.rowLen 0 < W) : stripStep W μ = μ :=
  (stripStep_def W μ).trans (ite_eq_right_iff.mpr (by omega))
theorem stripStep_of_le {W : ℕ} {μ : YoungDiagram} (h : W ≤ μ.rowLen 0) :
    stripStep W μ = μ.removeRimHook (0, μ.rowLen 0 - W) :=
  (stripStep_def W μ).trans (ite_eq_left_iff.mpr (by omega))
theorem stripStep_le (W : ℕ) (μ : YoungDiagram) : stripStep W μ ≤ μ := by
  rw [stripStep_def]; split_ifs; exacts [μ.removeRimHook_le _, le_rfl]
theorem colLen_zero_stripStep_le (W : ℕ) (μ : YoungDiagram) :
    (stripStep W μ).colLen 0 ≤ μ.colLen 0 := colLen_le_of_le (stripStep_le W μ) 0

private theorem topHookCell_mem {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    (0, μ.rowLen 0 - W) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
theorem hookLength_stripStep {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    μ.hookLength (0, μ.rowLen 0 - W) = W + μ.colLen (μ.rowLen 0 - W) - 1 := by
  have := mem_iff_lt_colLen.mp (topHookCell_mem hW hrow)
  rw [hookLength_def, armLength_def, legLength_def]; dsimp only; omega
theorem card_stripStep_add {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    (stripStep W μ).card + μ.hookLength (0, μ.rowLen 0 - W) = μ.card := by
  rw [stripStep_of_le hrow]; exact card_removeRimHook_add_hookLength (topHookCell_mem hW hrow)
theorem card_stripStep_lt {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    (stripStep W μ).card < μ.card := by
  have h1 := card_stripStep_add hW hrow
  have h2 := μ.hookLength_pos (c := (0, μ.rowLen 0 - W)); omega

private theorem rowLen_stripStep_cond {W : ℕ} {μ : YoungDiagram}
    (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    (stripStep W μ).rowLen 0 + 1 ≤
      (stripStep W μ).rowLen (μ.colLen (μ.rowLen 0 - W) - 1) + W := by
  have hx := topHookCell_mem hW hrow
  have hcol : 1 ≤ μ.colLen (μ.rowLen 0 - W) := mem_iff_lt_colLen.mp hx
  rw [stripStep_of_le hrow, rowLen_removeRimHook hx, rowLen_removeRimHook hx,
    removeRimHookRowLen_def, removeRimHookRowLen_def]; dsimp only
  rcases Nat.eq_or_lt_of_le hcol with hc | hc
  · rw [← hc]; simp; omega
  · have h1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc)
    have hanti := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]; simp only [zero_add] at *; omega

/-- Repeatedly strips rim hooks of arm length `W - 1` from `μ` while `W ≤ μ.rowLen 0`. -/
def stripRimHooks (W : ℕ) (μ : YoungDiagram) : YoungDiagram × List ℕ :=
  if h : 1 ≤ W ∧ W ≤ μ.rowLen 0 then
    let _ := h; let res := stripRimHooks W (stripStep W μ)
    (res.1, μ.hookLength (0, μ.rowLen 0 - W) :: res.2)
  else (μ, [])
termination_by μ.card
decreasing_by exact card_stripStep_lt h.1 h.2
theorem stripRimHooks_of_lt {W : ℕ} {μ : YoungDiagram} (h : μ.rowLen 0 < W) :
    stripRimHooks W μ = (μ, []) := by rw [stripRimHooks, dite_eq_right (by omega)]
theorem stripRimHooks_of_le {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    stripRimHooks W μ = let res := stripRimHooks W (stripStep W μ)
      (res.1, μ.hookLength (0, μ.rowLen 0 - W) :: res.2) := by
  rw [stripRimHooks, dite_eq_left ⟨hW, hrow⟩]
@[simp] theorem stripRimHooks_bot (W : ℕ) : stripRimHooks W ⊥ = (⊥, []) := by
  by_cases hW : 1 ≤ W
  · exact stripRimHooks_of_lt (by rw [rowLen_bot]; omega)
  · rw [stripRimHooks, dite_eq_right (fun h ↦ hW h.1)]

private theorem stripRimHooks_ind {W : ℕ} (hW : 1 ≤ W)
    {P : YoungDiagram → YoungDiagram × List ℕ → Prop}
    (hbase : ∀ μ, μ.rowLen 0 < W → P μ (μ, []))
    (hstep : ∀ μ, W ≤ μ.rowLen 0 → P (stripStep W μ) (stripRimHooks W (stripStep W μ)) →
      P μ ((stripRimHooks W (stripStep W μ)).1,
        μ.hookLength (0, μ.rowLen 0 - W) :: (stripRimHooks W (stripStep W μ)).2))
    (μ : YoungDiagram) : P μ (stripRimHooks W μ) := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    by_cases hrow : W ≤ μ.rowLen 0
    · rw [stripRimHooks_of_le hW hrow]
      exact hstep μ hrow (ih _ (hn ▸ card_stripStep_lt hW hrow) _ rfl)
    · rw [stripRimHooks_of_lt (Nat.lt_of_not_le hrow)]; exact hbase μ (Nat.lt_of_not_le hrow)

theorem stripRimHooks_fst_rowLen_lt {W : ℕ} (hW : 1 ≤ W) (μ : YoungDiagram) :
    (stripRimHooks W μ).1.rowLen 0 < W :=
  stripRimHooks_ind hW (P := fun _ r ↦ r.1.rowLen 0 < W) (fun _ h ↦ h) (fun _ _ ih ↦ ih) μ
theorem stripRimHooks_fst_colLen_le (W : ℕ) (μ : YoungDiagram) :
    (stripRimHooks W μ).1.colLen 0 ≤ μ.colLen 0 := by
  by_cases hW : 1 ≤ W
  · exact stripRimHooks_ind hW (P := fun μ r ↦ r.1.colLen 0 ≤ μ.colLen 0)
      (fun _ _ ↦ le_rfl) (fun μ _ ih ↦ ih.trans (colLen_zero_stripStep_le W μ)) μ
  · rw [stripRimHooks, dite_eq_right (fun h ↦ hW h.1)]
theorem stripRimHooks_mem_bounds {W : ℕ} (hW : 1 ≤ W) (μ : YoungDiagram) {len : ℕ}
    (hlen : len ∈ (stripRimHooks W μ).2) : W ≤ len ∧ len ≤ W - 1 + μ.colLen 0 := by
  refine stripRimHooks_ind hW (P := fun μ r ↦ ∀ l ∈ r.2, W ≤ l ∧ l ≤ W - 1 + μ.colLen 0)
    (fun _ _ _ hm ↦ by simp at hm) (fun μ hrow ih l hl ↦ ?_) μ len hlen
  rcases List.mem_cons.mp hl with rfl | hm
  · have hcol := mem_iff_lt_colLen.mp (topHookCell_mem hW hrow)
    have hanti := μ.colLen_anti 0 (μ.rowLen 0 - W) (Nat.zero_le _)
    rw [hookLength_stripStep hW hrow]; omega
  · have hih := ih l hm; have hle := colLen_zero_stripStep_le W μ; omega

private theorem hookLength_stripStep_le {W : ℕ} (hW : 1 ≤ W) {μ : YoungDiagram}
    (hrow : W ≤ μ.rowLen 0) (hrow' : W ≤ (stripStep W μ).rowLen 0) :
    μ.hookLength (0, μ.rowLen 0 - W) ≤
      (stripStep W μ).hookLength (0, (stripStep W μ).rowLen 0 - W) := by
  set ν := stripStep W μ
  have hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (μ.colLen (μ.rowLen 0 - W) - 1) + W :=
    rowLen_stripStep_cond hW hrow
  have hcol1 := mem_iff_lt_colLen.mp (topHookCell_mem hW hrow)
  have hcol2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega :
    ν.rowLen 0 - W < ν.rowLen (μ.colLen (μ.rowLen 0 - W) - 1)))
  rw [hookLength_stripStep hW hrow, hookLength_stripStep hW hrow']; omega

theorem stripRimHooks_sortedLE {W : ℕ} (hW : 1 ≤ W) (μ : YoungDiagram) :
    (stripRimHooks W μ).2.SortedLE := by
  refine (stripRimHooks_ind hW (P := fun μ r ↦ r.2.SortedLE ∧ (∀ hrow : W ≤ μ.rowLen 0,
      ∀ l ∈ r.2, μ.hookLength (0, μ.rowLen 0 - W) ≤ l))
    (fun _ h ↦ ⟨List.Pairwise.nil.sortedLE, fun hrow ↦ absurd hrow (not_le_of_gt h)⟩)
    (fun μ hrow ih ↦ ?_) μ).1
  have htail : ∀ l ∈ (stripRimHooks W (stripStep W μ)).2,
      μ.hookLength (0, μ.rowLen 0 - W) ≤ l := fun l hl ↦ by
    by_cases hrow' : W ≤ (stripStep W μ).rowLen 0
    · exact (hookLength_stripStep_le hW hrow hrow').trans (ih.2 hrow' l hl)
    · rw [stripRimHooks_of_lt (Nat.lt_of_not_le hrow')] at hl; simp at hl
  exact ⟨(List.pairwise_cons.mpr ⟨htail, ih.1.pairwise⟩).sortedLE, fun _ l hl ↦ by
    rcases List.mem_cons.mp hl with rfl | hm; exacts [le_rfl, htail l hm]⟩

theorem card_eq_stripRimHooks_sum {W : ℕ} (hW : 1 ≤ W) (μ : YoungDiagram) :
    μ.card = (stripRimHooks W μ).1.card + (stripRimHooks W μ).2.sum :=
  stripRimHooks_ind hW (P := fun μ r ↦ μ.card = r.1.card + r.2.sum)
    (fun _ _ ↦ by simp) (fun μ hrow ih ↦ by
      have hstep := card_stripStep_add hW hrow; dsimp only at ih ⊢; rw [List.sum_cons]; omega) μ

/-- Row lengths after adding a rim hook of arm length `W - 1` and size `len` to `ν`. -/
def addRimHookRowLen (W len : ℕ) (ν : YoungDiagram) (i : ℕ) : ℕ :=
  let c := len - W + 1
  if i = 0 then ν.rowLen (c - 1) + W else if i < c then ν.rowLen (i - 1) + 1 else ν.rowLen i
theorem addRimHookRowLen_def (W len : ℕ) (ν : YoungDiagram) (i : ℕ) :
    addRimHookRowLen W len ν i = let c := len - W + 1
      if i = 0 then ν.rowLen (c - 1) + W
      else if i < c then ν.rowLen (i - 1) + 1 else ν.rowLen i := (rfl)

theorem addRimHookRowLen_anti {W len : ℕ} {ν : YoungDiagram}
    (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    Antitone (addRimHookRowLen W len ν) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [addRimHookRowLen_def, addRimHookRowLen_def]; dsimp only; rw [Nat.add_sub_cancel]
  rcases i with _ | i <;>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  · split_ifs
    · exact hcond
    · rw [show len - W = 0 by omega]; exact (ν.rowLen_anti 0 1 (Nat.zero_le 1)).trans (by omega)
  · have h1 := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
    have h3 := ν.rowLen_anti (i + 1) (i + 1 + 1) (Nat.le_succ (i + 1)); split_ifs <;> omega

/-- Inverse step to `stripStep`: adds a rim hook of arm length `W - 1` and size `len` to `ν`. -/
def addRimHookStep (W len : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  if h : 1 ≤ W ∧ W ≤ len ∧ ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W then
    ofRowLensFin (fun i : Fin (max (ν.colLen 0) (len - W + 1)) ↦ addRimHookRowLen W len ν i)
      (fun _ _ hij ↦ addRimHookRowLen_anti h.2.2 hij)
  else ν
theorem addRimHookStep_def (W len : ℕ) (ν : YoungDiagram) : addRimHookStep W len ν =
    if h : 1 ≤ W ∧ W ≤ len ∧ ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W then
      ofRowLensFin (fun i : Fin (max (ν.colLen 0) (len - W + 1)) ↦ addRimHookRowLen W len ν i)
        (fun _ _ hij ↦ addRimHookRowLen_anti h.2.2 hij)
    else ν := (rfl)

theorem rowLen_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W) (hlen : W ≤ len)
    (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) (i : ℕ) :
    (addRimHookStep W len ν).rowLen i = addRimHookRowLen W len ν i := by
  rw [addRimHookStep_def, dite_eq_left ⟨hW, hlen, hcond⟩]
  by_cases hi : i < max (ν.colLen 0) (len - W + 1)
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi' : max (ν.colLen 0) (len - W + 1) ≤ i := Nat.not_lt.mp hi
    have hzero := rowLen_ofRowLensFin_eq_zero_of_le
      (fun k : Fin (max (ν.colLen 0) (len - W + 1)) ↦ addRimHookRowLen W len ν k)
      (fun _ _ hij ↦ addRimHookRowLen_anti hcond hij) hi'
    rw [hzero, addRimHookRowLen_def]; dsimp only
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact (rowLen_eq_zero_of_colLen_le (by omega)).symm

private theorem rowLen_zero_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W)
    (hlen : W ≤ len) (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    (addRimHookStep W len ν).rowLen 0 = ν.rowLen (len - W) + W := by
  rw [rowLen_addRimHookStep hW hlen hcond, addRimHookRowLen_def]; simp

private theorem colLen_zero_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W)
    (hlen : W ≤ len) (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    (addRimHookStep W len ν).colLen 0 = max (ν.colLen 0) (len - W + 1) := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_addRimHookStep hW hlen hcond,
    addRimHookRowLen_def]; dsimp only
  split_ifs; exacts [by omega, by omega, by rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; omega]

private theorem hookLength_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W)
    (hlen : W ≤ len) (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    (addRimHookStep W len ν).hookLength (0, (addRimHookStep W len ν).rowLen 0 - W) = len := by
  set μ := addRimHookStep W len ν
  have h0 : μ.rowLen 0 = ν.rowLen (len - W) + W := rowLen_zero_addRimHookStep hW hlen hcond
  have hcol : μ.colLen (μ.rowLen 0 - W) = len - W + 1 := by
    rw [show μ.rowLen 0 - W = ν.rowLen (len - W) by omega]
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_addRimHookStep hW hlen hcond,
      addRimHookRowLen_def]; dsimp only; rw [Nat.add_sub_cancel]
    split_ifs; · omega
    · have := ν.rowLen_anti (i - 1) (len - W) (by omega); omega
    · have := ν.rowLen_anti (len - W) i (by omega); omega
  rw [hookLength_stripStep hW (by omega : W ≤ μ.rowLen 0), hcol]; omega

private theorem stripStep_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W)
    (hlen : W ≤ len) (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    stripStep W (addRimHookStep W len ν) = ν := by
  set μ := addRimHookStep W len ν
  have h0 : μ.rowLen 0 = ν.rowLen (len - W) + W := rowLen_zero_addRimHookStep hW hlen hcond
  have hx := topHookCell_mem hW (by omega : W ≤ μ.rowLen 0)
  have hcol : μ.colLen (μ.rowLen 0 - W) = len - W + 1 := by
    have hh : μ.hookLength (0, μ.rowLen 0 - W) = len := hookLength_addRimHookStep hW hlen hcond
    rw [hookLength_stripStep hW (by omega : W ≤ μ.rowLen 0)] at hh
    have := mem_iff_lt_colLen.mp hx; omega
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [stripStep_of_le (by omega : W ≤ μ.rowLen 0), rowLen_removeRimHook hx,
    removeRimHookRowLen_def]; dsimp only; rw [hcol]
  have hr1 : μ.rowLen (i + 1) = addRimHookRowLen W len ν (i + 1) :=
    rowLen_addRimHookStep hW hlen hcond (i + 1)
  have hr0 : μ.rowLen i = addRimHookRowLen W len ν i :=
    rowLen_addRimHookStep hW hlen hcond i
  rw [addRimHookRowLen_def] at hr1 hr0; dsimp only at hr1 hr0
  simp only [Nat.add_sub_cancel] at hr1 hr0
  by_cases h1 : i + 1 < len - W + 1
  · simp only [Nat.not_lt_zero, h1, ↓reduceIte] at hr1 ⊢
    rw [ite_eq_right_iff.mpr (by omega)] at hr1; omega
  · by_cases h2 : i + 1 = len - W + 1
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      rw [show len - W = i by omega] at h0; omega
    · simp only [Nat.not_lt_zero, h1, h2, ↓reduceIte] at hr0 ⊢
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hr0; exact hr0

theorem addRimHookStep_stripStep {W : ℕ} {μ : YoungDiagram} (hW : 1 ≤ W) (hrow : W ≤ μ.rowLen 0) :
    addRimHookStep W (μ.hookLength (0, μ.rowLen 0 - W)) (stripStep W μ) = μ := by
  set len := μ.hookLength (0, μ.rowLen 0 - W); set ν := stripStep W μ
  have hx := topHookCell_mem hW hrow; have hcol := mem_iff_lt_colLen.mp hx
  have hlen_eq : len = W + μ.colLen (μ.rowLen 0 - W) - 1 := hookLength_stripStep hW hrow
  have hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W := by
    rw [show len - W = μ.colLen (μ.rowLen 0 - W) - 1 by omega]
    exact rowLen_stripStep_cond hW hrow
  have hν : ν = μ.removeRimHook (0, μ.rowLen 0 - W) := stripStep_of_le hrow
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_addRimHookStep hW (by omega) hcond, addRimHookRowLen_def]; dsimp only
  rw [show len - W + 1 - 1 = μ.colLen (μ.rowLen 0 - W) - 1 by omega,
    show len - W + 1 = μ.colLen (μ.rowLen 0 - W) by omega,
    hν, rowLen_removeRimHook hx, rowLen_removeRimHook hx, rowLen_removeRimHook hx,
    removeRimHookRowLen_def, removeRimHookRowLen_def, removeRimHookRowLen_def]; dsimp only
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte, Nat.not_lt_zero]; split_ifs <;> omega
  · by_cases hic : i < μ.colLen (μ.rowLen 0 - W)
    · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hic)
      simp only [hi0, hic, ↓reduceIte, Nat.not_lt_zero, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      omega
    · simp only [hi0, hic, ↓reduceIte, Nat.not_lt_zero]; split_ifs <;> omega

theorem card_addRimHookStep {W len : ℕ} {ν : YoungDiagram} (hW : 1 ≤ W) (hlen : W ≤ len)
    (hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (len - W) + W) :
    (addRimHookStep W len ν).card = ν.card + len := by
  have h0 := rowLen_zero_addRimHookStep hW hlen hcond
  have hcard := card_stripStep_add hW (by omega : W ≤ (addRimHookStep W len ν).rowLen 0)
  rw [stripStep_addRimHookStep hW hlen hcond, hookLength_addRimHookStep hW hlen hcond] at hcard
  exact hcard.symm

private theorem stripRimHooks_foldr_spec (W : ℕ) (hW : 1 ≤ W) (R : YoungDiagram)
    (hR : R.rowLen 0 < W) :
    ∀ hs : List ℕ, hs.SortedLE → (∀ h ∈ hs, W ≤ h) →
      let μ := hs.foldr (addRimHookStep W) R
      (∀ h', W ≤ h' → (∀ h ∈ hs, h' ≤ h) → μ.rowLen 0 + 1 ≤ μ.rowLen (h' - W) + W) ∧
      μ.colLen 0 ≤ max (R.colLen 0) (hs.foldr (fun h m ↦ max (h - W + 1) m) 0) ∧
      stripRimHooks W μ = (R, hs) := by
  intro hs; induction hs with
  | nil => intro _ _; exact ⟨fun _ _ _ ↦ by simp; omega, by simp, stripRimHooks_of_lt hR⟩
  | cons h₀ t ih =>
    intro hsort hall; obtain ⟨hle_t, hp_t⟩ := List.pairwise_cons.mp hsort.pairwise
    have hh₀ : W ≤ h₀ := hall h₀ List.mem_cons_self
    obtain ⟨ih_cond, _, ih_strip⟩ :=
      ih hp_t.sortedLE (fun h hh ↦ hall h (List.mem_cons_of_mem h₀ hh))
    set ν := t.foldr (addRimHookStep W) R
    have hcond : ν.rowLen 0 + 1 ≤ ν.rowLen (h₀ - W) + W := ih_cond h₀ hh₀ hle_t
    set μ := addRimHookStep W h₀ ν
    have hμ0 : μ.rowLen 0 = ν.rowLen (h₀ - W) + W := rowLen_zero_addRimHookStep hW hh₀ hcond
    refine ⟨fun h' hh' hle' ↦ ?_, ?_, ?_⟩
    · have hh'0 := hle' h₀ List.mem_cons_self; change μ.rowLen 0 + 1 ≤ μ.rowLen (h' - W) + W
      rcases Nat.eq_or_lt_of_le hh' with rfl | hlt'
      · simp; omega
      · have hμ_sub : μ.rowLen (h' - W) = ν.rowLen (h' - W - 1) + 1 := by
          rw [rowLen_addRimHookStep hW hh₀ hcond, addRimHookRowLen_def]; dsimp only
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        have := ν.rowLen_anti (h' - W - 1) (h₀ - W) (by omega); omega
    · simp only [List.foldr_cons]; rw [colLen_zero_addRimHookStep hW hh₀ hcond]; omega
    · simp only [List.foldr_cons]; rw [stripRimHooks_of_le hW (by omega : W ≤ μ.rowLen 0),
        stripStep_addRimHookStep hW hh₀ hcond, hookLength_addRimHookStep hW hh₀ hcond, ih_strip]

private theorem foldr_stripRimHooks_eq {W : ℕ} (hW : 1 ≤ W) (μ : YoungDiagram) :
    (stripRimHooks W μ).2.foldr (addRimHookStep W) (stripRimHooks W μ).1 = μ :=
  stripRimHooks_ind hW (P := fun μ r ↦ r.2.foldr (addRimHookStep W) r.1 = μ)
    (fun _ _ ↦ rfl) (fun μ hrow ih ↦ by
      dsimp only [List.foldr_cons]; rw [ih]; exact addRimHookStep_stripStep hW hrow) μ

private theorem foldr_max_le {m : ℕ} :
    ∀ hs : List ℕ, (∀ h ∈ hs, h ≤ m) → hs.foldr (fun h acc ↦ max h acc) 0 ≤ m := by
  intro hs hle; induction hs with
  | nil => simp
  | cons a t ih =>
    exact max_le (hle a List.mem_cons_self) (ih fun b hb ↦ hle b (List.mem_cons_of_mem a hb))

/-- Rim-hook stripping bijection `Ψ^(a)` (`[Takagi2026, Prop. 12]`). -/
def psiEquiv (k a : ℕ) :
    {α : YoungDiagram // α.colLen 0 ≤ k} ≃
      {R : YoungDiagram // R.colLen 0 ≤ k ∧ R.rowLen 0 ≤ k + a} ×
        {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * k + a ∧ ∀ p ∈ Q.rowLens, k + a < p} where
  toFun α :=
    let res := stripRimHooks (k + a + 1) α.1; have hW : 1 ≤ k + a + 1 := by omega
    let Q := ofRowLens res.2.reverse
      (List.pairwise_reverse.mpr (stripRimHooks_sortedLE hW α.1).pairwise).sortedGE
    have hQ_rl : Q.rowLens = res.2.reverse := rowLens_ofRowLens_eq_self fun p hp ↦ by
      have := stripRimHooks_mem_bounds hW α.1 (List.mem_reverse.mp hp); omega
    (⟨res.1, (stripRimHooks_fst_colLen_le _ _).trans α.2,
      Nat.lt_succ_iff.mp (stripRimHooks_fst_rowLen_lt hW α.1)⟩,
     ⟨Q, by
       by_cases hlen : 0 < Q.rowLens.length
       · have hm : Q.rowLen 0 ∈ Q.rowLens := get_rowLens ▸ List.getElem_mem hlen
         rw [hQ_rl, List.mem_reverse] at hm
         have hb := stripRimHooks_mem_bounds hW α.1 hm; have hα := α.2; omega
       · rw [length_rowLens] at hlen; rw [rowLen_eq_zero_of_colLen_le (by omega)]; omega,
      fun p hp ↦ by
       rw [hQ_rl, List.mem_reverse] at hp; have := stripRimHooks_mem_bounds hW α.1 hp; omega⟩)
  invFun p :=
    let R := p.1.1; let Q := p.2.1; let hs := Q.rowLens.reverse
    have hW : 1 ≤ k + a + 1 := by omega
    have hle : ∀ h ∈ hs, h - (k + a + 1) + 1 ≤ k := fun h hh ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hh)
      have hgt := p.2.2.2 _ (List.getElem_mem hi); rw [get_rowLens] at hgt ⊢
      have := (Q.rowLen_anti 0 i i.zero_le).trans p.2.2.1; omega
    have hspec := (stripRimHooks_foldr_spec (k + a + 1) hW R (Nat.lt_succ_of_le p.1.2.2) hs
      (List.pairwise_reverse.mpr Q.rowLens_sorted.pairwise).sortedLE
      (fun h hh ↦ p.2.2.2 h (List.mem_reverse.mp hh))).2.1
    have hfold : hs.foldr (fun h m ↦ max (h - (k + a + 1) + 1) m) 0 ≤ k := by
      simpa [List.foldr_map] using
        foldr_max_le (hs.map fun h ↦ h - (k + a + 1) + 1) (by simpa using hle)
    ⟨hs.foldr (addRimHookStep (k + a + 1)) R, hspec.trans (max_le p.1.2.1 hfold)⟩
  left_inv α := by
    ext1; dsimp only; have hW : 1 ≤ k + a + 1 := by omega
    have hQ_pos : ∀ p ∈ (stripRimHooks (k + a + 1) α.1).2.reverse, 0 < p := fun p hp ↦ by
      have := stripRimHooks_mem_bounds hW α.1 (List.mem_reverse.mp hp); omega
    rw [rowLens_ofRowLens_eq_self hQ_pos, List.reverse_reverse]; exact foldr_stripRimHooks_eq hW α.1
  right_inv := by
    rintro ⟨⟨R, hRc, hRr⟩, ⟨Q, hQr, hQgt⟩⟩; have hW : 1 ≤ k + a + 1 := by omega
    have hstrip := (stripRimHooks_foldr_spec (k + a + 1) hW R (Nat.lt_succ_of_le hRr)
      Q.rowLens.reverse (List.pairwise_reverse.mpr Q.rowLens_sorted.pairwise).sortedLE
      (fun h hh ↦ hQgt h (List.mem_reverse.mp hh))).2.2
    refine Prod.ext (Subtype.ext (congrArg Prod.fst hstrip))
      (Subtype.ext (rowLen_injective (funext fun i ↦ ?_)))
    dsimp only; rw [← getD_rowLens, rowLens_ofRowLens_eq_self fun p hp ↦ by
      have := stripRimHooks_mem_bounds hW _ (List.mem_reverse.mp hp); omega, ← getD_rowLens]
    simpa [List.reverse_reverse] using
      congrArg (fun l : List ℕ ↦ l.reverse.getD i 0) (congrArg Prod.snd hstrip)

@[simp] theorem psiEquiv_fst (k a : ℕ) (α : {α : YoungDiagram // α.colLen 0 ≤ k}) :
    ((psiEquiv k a α).1 : YoungDiagram) = (stripRimHooks (k + a + 1) α.1).1 := (rfl)
@[simp] theorem rowLens_psiEquiv_snd (k a : ℕ) (α : {α : YoungDiagram // α.colLen 0 ≤ k}) :
    ((psiEquiv k a α).2 : YoungDiagram).rowLens = (stripRimHooks (k + a + 1) α.1).2.reverse := by
  simp only [psiEquiv, Equiv.coe_fn_mk]
  exact rowLens_ofRowLens_eq_self fun p hp ↦ by
    have := stripRimHooks_mem_bounds (by omega : 1 ≤ k + a + 1) α.1 (List.mem_reverse.mp hp); omega
@[simp] theorem psiEquiv_symm_apply (k a : ℕ)
    (p : {R : YoungDiagram // R.colLen 0 ≤ k ∧ R.rowLen 0 ≤ k + a} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * k + a ∧ ∀ p ∈ Q.rowLens, k + a < p}) :
    ((psiEquiv k a).symm p : YoungDiagram) =
      p.2.1.rowLens.reverse.foldr (addRimHookStep (k + a + 1)) p.1.1 := (rfl)
theorem card_psiEquiv (k a : ℕ) (α : {α : YoungDiagram // α.colLen 0 ≤ k}) :
    α.1.card = (psiEquiv k a α).1.1.card + (psiEquiv k a α).2.1.card := by
  have hcard := card_eq_stripRimHooks_sum (by omega : 1 ≤ k + a + 1) α.1
  rw [← sum_rowLens_eq_card (psiEquiv k a α).2.1, rowLens_psiEquiv_snd, List.sum_reverse]
  simpa only [psiEquiv_fst] using hcard

/-! ### 3. Residual Diagram `R_a(μ)` and Insertion Data `Q_a(μ)` -/

/-- Residual Young diagram `R_a(μ) = Ψ₁^(a)(A_a(μ))`. -/
def residualDiag (a : Fin 2) (μ : YoungDiagram) : YoungDiagram :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).1.1
theorem residualDiag_def (a : Fin 2) (μ : YoungDiagram) :
    residualDiag a μ = (stripRimHooks (durfeeRect a μ + a.val + 1) (wing a μ)).1 := (rfl)
theorem residualDiag_colLen_le (a : Fin 2) (μ : YoungDiagram) :
    (residualDiag a μ).colLen 0 ≤ durfeeRect a μ :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).1.2.1
theorem residualDiag_rowLen_le (a : Fin 2) (μ : YoungDiagram) :
    (residualDiag a μ).rowLen 0 ≤ durfeeRect a μ + a.val :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).1.2.2
@[simp] theorem residualDiag_bot (a : Fin 2) : residualDiag a ⊥ = ⊥ := by simp [residualDiag_def]

/-- Partition `Ψ₂^(a)(A_a(μ))` encoding stripped rim-hook sizes. -/
def psi2Wing (a : Fin 2) (μ : YoungDiagram) : YoungDiagram :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).2.1
theorem psi2Wing_def (a : Fin 2) (μ : YoungDiagram) :
    psi2Wing a μ = (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).2.1 := (rfl)
theorem psi2Wing_rowLen_le (a : Fin 2) (μ : YoungDiagram) :
    (psi2Wing a μ).rowLen 0 ≤ 2 * durfeeRect a μ + a.val :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).2.2.1
theorem gt_of_mem_rowLens_psi2Wing (a : Fin 2) (μ : YoungDiagram) {p : ℕ}
    (hp : p ∈ (psi2Wing a μ).rowLens) : durfeeRect a μ + a.val < p :=
  (psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩).2.2.2 p hp
@[simp] theorem psi2Wing_bot (a : Fin 2) : psi2Wing a ⊥ = ⊥ := by
  have h : (psi2Wing a ⊥).rowLens = [] := by
    rw [psi2Wing_def, rowLens_psiEquiv_snd]; dsimp only; rw [wing_bot, stripRimHooks_bot]; rfl
  refine rowLen_injective (funext fun i ↦ ?_); rw [← getD_rowLens, h, rowLen_bot]; rfl

/-- Insertion data `Q_a(μ) = Ψ₂^(a)(A_a(μ)) ∪ L_a(μ)`. -/
def insertData (a : Fin 2) (μ : YoungDiagram) : YoungDiagram :=
  joinParts (psi2Wing a μ) (legDiag a μ)
theorem insertData_def (a : Fin 2) (μ : YoungDiagram) :
    insertData a μ = joinParts (psi2Wing a μ) (legDiag a μ) := (rfl)

private theorem rowLen_zero_joinParts_le {μ ν : YoungDiagram} {m : ℕ}
    (hμ : μ.rowLen 0 ≤ m) (hν : ν.rowLen 0 ≤ m) : (joinParts μ ν).rowLen 0 ≤ m := by
  by_contra! hlt
  have hcol : 0 < (joinParts μ ν).colLen m := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt)
  have hm (κ : YoungDiagram) (hκ : κ.rowLen 0 ≤ m) : κ.colLen m = 0 := by
    by_contra hne
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)); omega
  rw [colLen_joinParts, hm μ hμ, hm ν hν] at hcol; omega

theorem insertData_rowLen_le (a : Fin 2) (μ : YoungDiagram) :
    (insertData a μ).rowLen 0 ≤ 2 * durfeeRect a μ + a.val := by
  rw [insertData_def]; exact rowLen_zero_joinParts_le (psi2Wing_rowLen_le a μ)
    ((legDiag_rowLen_le a μ).trans (by omega))
@[simp] theorem insertData_bot (a : Fin 2) : insertData a ⊥ = ⊥ := by simp [insertData_def]

theorem card_eq_durfeeRect_add_residual_add_insertData (a : Fin 2) (μ : YoungDiagram) :
    μ.card = durfeeRect a μ * (durfeeRect a μ + a.val) +
      (residualDiag a μ).card + (insertData a μ).card := by
  have h1 := card_eq_durfeeRect_add_wing_add_leg a μ
  have h2 := card_psiEquiv (durfeeRect a μ) a.val ⟨wing a μ, wing_colLen_le a μ⟩
  change (wing a μ).card = (residualDiag a μ).card + (psi2Wing a μ).card at h2
  rw [insertData_def, card_joinParts]; omega

private def filterParts (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) : YoungDiagram :=
  ofRowLens (Q.rowLens.filter (fun x ↦ decide (P x))) (Q.rowLens_sorted.pairwise.filter _).sortedGE
private theorem rowLens_filterParts (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) :
    (filterParts P Q).rowLens = Q.rowLens.filter (fun x ↦ decide (P x)) :=
  rowLens_ofRowLens_eq_self fun x hx ↦ Q.pos_of_mem_rowLens x (List.mem_of_mem_filter hx)
private theorem rowMult_filterParts (P : ℕ → Prop) [DecidablePred P] (Q : YoungDiagram) (k : ℕ) :
    (filterParts P Q).rowMult k = if P k then Q.rowMult k else 0 := by
  rw [rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, rowLens_filterParts,
    Multiset.coe_count, Multiset.coe_count]
  split_ifs with h
  · rw [List.count_filter (p := fun x ↦ decide (P x)) (decide_eq_true h)]
  · exact List.count_eq_zero.mpr fun hm ↦ h (of_decide_eq_true (List.mem_filter.mp hm).2)
private theorem filterParts_rowLen_le {P : ℕ → Prop} [DecidablePred P] {M : ℕ}
    {Q : YoungDiagram} (hM : ∀ p ∈ Q.rowLens, P p → p ≤ M) : (filterParts P Q).rowLen 0 ≤ M := by
  by_cases hlen : 0 < (filterParts P Q).rowLens.length
  · have hm : (filterParts P Q).rowLen 0 ∈ (filterParts P Q).rowLens :=
      get_rowLens ▸ List.getElem_mem hlen
    rw [rowLens_filterParts, List.mem_filter] at hm; exact hM _ hm.1 (of_decide_eq_true hm.2)
  · rw [length_rowLens] at hlen; rw [rowLen_eq_zero_of_colLen_le (by omega)]; exact Nat.zero_le _
private theorem filterParts_gt_rowLen_le {m M : ℕ} {Q : YoungDiagram} (hQ : Q.rowLen 0 ≤ M) :
    (filterParts (m < ·) Q).rowLen 0 ≤ M :=
  filterParts_rowLen_le fun _ hp _ ↦ by
    obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hp
    rw [get_rowLens]; exact (Q.rowLen_anti 0 i i.zero_le).trans hQ
private theorem gt_of_mem_rowLens_filterParts_gt (m : ℕ) (Q : YoungDiagram) {p : ℕ}
    (hp : p ∈ (filterParts (m < ·) Q).rowLens) : m < p := by
  rw [rowLens_filterParts, List.mem_filter] at hp; simpa using hp.2

/-- Sigma bundle for the Durfee rectangle decomposition `(d, R, Q)`. -/
abbrev DecompSigma (a : Fin 2) :=
  Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + a.val} ×
    {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val}
private theorem psiEquiv_congr_dom {k₁ k₂ a : ℕ} (hk : k₁ = k₂) {α₁ α₂ : YoungDiagram}
    (hα : α₁ = α₂) (h1 : α₁.colLen 0 ≤ k₁) (h2 : α₂.colLen 0 ≤ k₂) :
    (psiEquiv k₁ a ⟨α₁, h1⟩).1.1 = (psiEquiv k₂ a ⟨α₂, h2⟩).1.1 ∧
      (psiEquiv k₁ a ⟨α₁, h1⟩).2.1 = (psiEquiv k₂ a ⟨α₂, h2⟩).2.1 := by
  subst hk hα; exact ⟨rfl, rfl⟩
private theorem sigma_proj_eq {a : Fin 2} {d₁ d₂ : ℕ}
    {p₁ : {R : YoungDiagram // R.colLen 0 ≤ d₁ ∧ R.rowLen 0 ≤ d₁ + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d₁ + a.val}}
    {p₂ : {R : YoungDiagram // R.colLen 0 ≤ d₂ ∧ R.rowLen 0 ≤ d₂ + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d₂ + a.val}}
    (h : (⟨d₁, p₁⟩ : DecompSigma a) = ⟨d₂, p₂⟩) : p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 := by
  obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp h; dsimp only at hp; obtain rfl := eq_of_heq hp
  exact ⟨rfl, rfl⟩
private theorem sigma_ext_mk {a : Fin 2} {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {p₁ : {R : YoungDiagram // R.colLen 0 ≤ d₁ ∧ R.rowLen 0 ≤ d₁ + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d₁ + a.val}}
    {p₂ : {R : YoungDiagram // R.colLen 0 ≤ d₂ ∧ R.rowLen 0 ≤ d₂ + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d₂ + a.val}}
    (h1 : p₁.1.1 = p₂.1.1) (h2 : p₁.2.1 = p₂.2.1) :
    (⟨d₁, p₁⟩ : DecompSigma a) = ⟨d₂, p₂⟩ := by
  subst hd; exact congrArg (Sigma.mk _) (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

/-- Bijective decomposition `μ ↦ ⟨durfeeRect a μ, (residualDiag a μ, insertData a μ)⟩`. -/
def partitionDecompEquiv (a : Fin 2) : YoungDiagram ≃ DecompSigma a where
  toFun μ := ⟨durfeeRect a μ,
    (⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩,
     ⟨insertData a μ, insertData_rowLen_le a μ⟩)⟩
  invFun x :=
    let α := (psiEquiv x.1 a.val).symm (x.2.1, ⟨filterParts (x.1 + a.val < ·) x.2.2.1,
      filterParts_gt_rowLen_le x.2.2.2,
      fun _ hp ↦ gt_of_mem_rowLens_filterParts_gt (x.1 + a.val) x.2.2.1 hp⟩)
    ofDurfeeRectDecomp a x.1 α.1 (filterParts (· ≤ x.1 + a.val) x.2.2.1) α.2
      (filterParts_rowLen_le fun _ _ h ↦ h)
  left_inv μ := by
    dsimp only; let d := durfeeRect a μ
    have hQ₁ : filterParts (d + a.val < ·) (insertData a μ) = psi2Wing a μ := by
      refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
      rw [rowMult_filterParts, insertData_def, rowMult_joinParts]; split_ifs with hk
      · rw [rowMult_eq_zero_of_rowLen_zero_lt (lt_of_le_of_lt (legDiag_rowLen_le a μ) hk), add_zero]
      · by_contra hne; have hpos : 0 < (psi2Wing a μ).rowMult k := by omega
        exact hk (gt_of_mem_rowLens_psi2Wing a μ
          (Multiset.count_pos.mp (rowMult_eq_count_rowLens _ _ ▸ hpos)))
    have hβ : filterParts (· ≤ d + a.val) (insertData a μ) = legDiag a μ := by
      refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
      rw [rowMult_filterParts, insertData_def, rowMult_joinParts]; split_ifs with hk
      · have h0 : (psi2Wing a μ).rowMult k = 0 := by
          rw [rowMult_eq_count_rowLens]; refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
          have := gt_of_mem_rowLens_psi2Wing a μ hm; omega
        rw [h0, zero_add]
      · exact (rowMult_eq_zero_of_rowLen_zero_lt
          ((legDiag_rowLen_le a μ).trans_lt (Nat.lt_of_not_le hk))).symm
    let p_left : {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + a.val} ×
        {Q₁ : YoungDiagram // Q₁.rowLen 0 ≤ 2 * d + a.val ∧
          ∀ p ∈ Q₁.rowLens, d + a.val < p} :=
      (⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩,
       ⟨filterParts (d + a.val < ·) (insertData a μ),
        filterParts_gt_rowLen_le (insertData_rowLen_le a μ),
        fun _ hp ↦ gt_of_mem_rowLens_filterParts_gt (d + a.val) (insertData a μ) hp⟩)
    have hα : ((psiEquiv d a.val).symm p_left).1 = wing a μ := by
      rw [show p_left = psiEquiv d a.val ⟨wing a μ, wing_colLen_le a μ⟩ from
        Prod.ext rfl (Subtype.ext hQ₁), Equiv.symm_apply_apply]
    have hcongr : ∀ {α₁ α₂ β₁ β₂ : YoungDiagram} {hα₁ hα₂ hβ₁ hβ₂},
        α₁ = α₂ → β₁ = β₂ → ofDurfeeRectDecomp a d α₁ β₁ hα₁ hβ₁ =
          ofDurfeeRectDecomp a d α₂ β₂ hα₂ hβ₂ := by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    exact (hcongr hα hβ).trans (ofDurfeeRectDecomp_durfeeRect a μ)
  right_inv x := by
    rcases x with ⟨d, ⟨R, Q⟩⟩; dsimp only
    let Q₁ : {Q₁ : YoungDiagram // Q₁.rowLen 0 ≤ 2 * d + a.val ∧
        ∀ p ∈ Q₁.rowLens, d + a.val < p} :=
      ⟨filterParts (d + a.val < ·) Q.1, filterParts_gt_rowLen_le Q.2,
        fun _ hp ↦ gt_of_mem_rowLens_filterParts_gt (d + a.val) Q.1 hp⟩
    let α := (psiEquiv d a.val).symm (R, Q₁)
    let μ := ofDurfeeRectDecomp a d α.1 (filterParts (· ≤ d + a.val) Q.1) α.2
      (filterParts_rowLen_le fun _ _ h ↦ h)
    have hd : durfeeRect a μ = d := durfeeRect_ofDurfeeRectDecomp a d _ _ _ _
    have hc := psiEquiv_congr_dom (a := a.val) hd (wing_ofDurfeeRectDecomp a d _ _ _ _)
      (wing_colLen_le a μ) α.2
    have hp := (psiEquiv d a.val).apply_symm_apply (R, Q₁)
    have hR_eq : residualDiag a μ = R.1 := by rw [residualDiag, hc.1, hp]
    have hQ_eq : insertData a μ = Q.1 := by
      rw [insertData_def, show psi2Wing a μ = Q₁.1 by rw [psi2Wing, hc.2, hp],
        legDiag_ofDurfeeRectDecomp]; refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
      rw [rowMult_joinParts, rowMult_filterParts, rowMult_filterParts]; split_ifs <;> omega
    exact sigma_ext_mk hd hR_eq hQ_eq

@[simp] theorem partitionDecompEquiv_apply (a : Fin 2) (μ : YoungDiagram) :
    partitionDecompEquiv a μ = ⟨durfeeRect a μ,
      (⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩,
       ⟨insertData a μ, insertData_rowLen_le a μ⟩)⟩ := (rfl)
@[simp] theorem durfeeRect_partitionDecompEquiv_symm (a : Fin 2)
    (x : Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val}) :
    durfeeRect a ((partitionDecompEquiv a).symm x) = x.1 :=
  (Sigma.ext_iff.mp ((partitionDecompEquiv a).apply_symm_apply x)).1
@[simp] theorem residualDiag_partitionDecompEquiv_symm (a : Fin 2)
    (x : Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val}) :
    residualDiag a ((partitionDecompEquiv a).symm x) = x.2.1.1 :=
  (sigma_proj_eq ((partitionDecompEquiv a).apply_symm_apply x)).1
@[simp] theorem insertData_partitionDecompEquiv_symm (a : Fin 2)
    (x : Σ d : ℕ, {R : YoungDiagram // R.colLen 0 ≤ d ∧ R.rowLen 0 ≤ d + a.val} ×
      {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val}) :
    insertData a ((partitionDecompEquiv a).symm x) = x.2.2.1 :=
  (sigma_proj_eq ((partitionDecompEquiv a).apply_symm_apply x)).2

/-! ### 4. `fStat`, `sqrank`, `rerank`, `PSq`, and `PRe` -/

/-- Partition statistic `f^(a)(μ) = max_{0 ≤ i ≤ d} (y_i - x_{i+1}) - 1`. -/
def fStat (a : Fin 2) (μ : YoungDiagram) : ℕ :=
  let R := residualDiag a μ; let d := R.durfee
  (Finset.range (d + 1)).sup fun i ↦
    (if i = 0 then durfeeRect a μ else R.frobeniusLeg (i - 1)) -
      (if i < d then R.frobeniusArm i + 1 else 0)
theorem fStat_def (a : Fin 2) (μ : YoungDiagram) :
    fStat a μ = let R := residualDiag a μ; let d := R.durfee
      (Finset.range (d + 1)).sup fun i ↦
        (if i = 0 then durfeeRect a μ else R.frobeniusLeg (i - 1)) -
          (if i < d then R.frobeniusArm i + 1 else 0) := (rfl)

theorem fStat_eq_int (a : Fin 2) (μ : YoungDiagram) : (fStat a μ : ℤ) =
    let R := residualDiag a μ; let d := R.durfee
    (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩ fun i ↦
      ((if i = 0 then durfeeRect a μ else R.frobeniusLeg (i - 1) : ℕ) : ℤ) -
        (if i < d then (R.frobeniusArm i : ℤ) else -1) - 1 := by
  set R := residualDiag a μ; set d := R.durfee
  let hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
  let fN := fun i ↦ (if i = 0 then durfeeRect a μ else R.frobeniusLeg (i - 1)) -
    (if i < d then R.frobeniusArm i + 1 else 0)
  let fZ : ℕ → ℤ := fun i ↦ ((if i = 0 then durfeeRect a μ else R.frobeniusLeg (i - 1) : ℕ) : ℤ) -
    (if i < d then (R.frobeniusArm i : ℤ) else -1) - 1
  have hnn : 0 ≤ (Finset.range (d + 1)).sup' hne fZ :=
    (by simp only [fZ, lt_irrefl, ↓reduceIte]; omega : 0 ≤ fZ d).trans
      (Finset.le_sup' fZ (Finset.mem_range.mpr (Nat.lt_succ_self d)))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i hi ↦ ?_)
  · have hsup : (Finset.range (d + 1)).sup fN ≤ ((Finset.range (d + 1)).sup' hne fZ).toNat :=
      Finset.sup_le fun i hi ↦ by
        have := Finset.le_sup' fZ hi
        have : (fN i : ℤ) ≤ max 0 (fZ i) := by simp only [fN, fZ]; split_ifs <;> omega
        omega
    rw [fStat_def]; exact (Int.ofNat_le.mpr hsup).trans (Int.toNat_of_nonneg hnn).le
  · have hle : (fN i : ℤ) ≤ (fStat a μ : ℤ) :=
      fStat_def a μ ▸ Int.ofNat_le.mpr (Finset.le_sup (f := fN) hi)
    exact (by simp only [fN, fZ]; split_ifs <;> omega : fZ i ≤ (fN i : ℤ)).trans hle

theorem fStat_le_durfeeRect (a : Fin 2) (μ : YoungDiagram) : fStat a μ ≤ durfeeRect a μ := by
  rw [fStat_def]; refine Finset.sup_le fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hpos; · simp
  · have := ((residualDiag a μ).colLen_anti 0 (i - 1) (Nat.zero_le _)).trans
      (residualDiag_colLen_le a μ)
    rw [ite_eq_right_iff.mpr (by omega), frobeniusLeg_eq_colLen_sub]; omega
@[simp] theorem fStat_bot (a : Fin 2) : fStat a ⊥ = 0 := by
  have := fStat_le_durfeeRect a ⊥; rw [durfeeRect_bot] at this; omega
theorem fStat_eq_durfeeRect_of_residualDiag_bot {a : Fin 2} {μ : YoungDiagram}
    (hR : residualDiag a μ = ⊥) : fStat a μ = durfeeRect a μ := by simp [fStat_def, hR]

/-- `sqrank(μ) = f^(0)(μ)` from `[Takagi2026]` and §2.2. -/
def sqrank (μ : YoungDiagram) : ℕ := fStat 0 μ
theorem sqrank_def (μ : YoungDiagram) : sqrank μ = fStat 0 μ := (rfl)
/-- `rerank(μ) = f^(1)(μ)` from `[Takagi2026]` and §2.2. -/
def rerank (μ : YoungDiagram) : ℕ := fStat 1 μ
theorem rerank_def (μ : YoungDiagram) : rerank μ = fStat 1 μ := (rfl)
/-- The set `𝒫_sq(n, r)` of partitions of `n` with `sqrank = r`. -/
abbrev PSq (n r : ℕ) : Type := {p : Nat.Partition n // sqrank (ofPartition p) = r}
/-- The set `𝒫_re(n, r')` of partitions of `n` with `rerank = r'`. -/
abbrev PRe (n r' : ℕ) : Type := {p : Nat.Partition n // rerank (ofPartition p) = r'}

private theorem rowLen_ofRowLensFin_lt {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i : ℕ}
    (hi : i < n) : (ofRowLensFin f hf).rowLen i = f ⟨i, hi⟩ := rowLen_ofRowLensFin f hf ⟨i, hi⟩
private def diag3 (a b c : ℕ) (hab : b ≤ a := by decide) (hbc : c ≤ b := by decide) :
    YoungDiagram :=
  ofRowLensFin ![a, b, c] (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp [hab, hbc])
private theorem diag3_def (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b) :
    diag3 a b c hab hbc = ofRowLensFin ![a, b, c]
      (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp [hab, hbc]) := (rfl)
private theorem rowLen_diag3_lt {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : i < 3) :
    (diag3 a b c hab hbc).rowLen i = ![a, b, c] ⟨i, hi⟩ := by
  rw [diag3_def, rowLen_ofRowLensFin_lt hi]
private theorem rowLen_diag3_ge {a b c : ℕ} {hab : b ≤ a} {hbc : c ≤ b} {i : ℕ} (hi : 3 ≤ i) :
    (diag3 a b c hab hbc).rowLen i = 0 := by
  rw [diag3_def, rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
private theorem wing3_eq {a : Fin 2} {μ : YoungDiagram} (hd : durfeeRect a μ = 3) {b₀ b₁ b₂ : ℕ}
    (hb₀ : μ.rowLen 0 - (3 + a.val) = b₀) (hb₁ : μ.rowLen 1 - (3 + a.val) = b₁)
    (hb₂ : μ.rowLen 2 - (3 + a.val) = b₂) (h12 : b₁ ≤ b₀ := by decide)
    (h23 : b₂ ≤ b₁ := by decide) : wing a μ = diag3 b₀ b₁ b₂ h12 h23 := by
  refine rowLen_injective (funext fun i ↦ ?_); rw [rowLen_wing, hd]
  rcases i with _ | _ | _ | i
  · rw [rowLen_diag3_lt (by decide)]; exact hb₀
  · rw [rowLen_diag3_lt (by decide)]; exact hb₁
  · rw [rowLen_diag3_lt (by decide)]; exact hb₂
  · rw [ite_eq_right_iff.mpr (by omega), rowLen_diag3_ge (by omega)]

private theorem stripStep_diag3 {W a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ a₀ := by decide) (ha₁ : a₁ ≤ a₀ := by decide) (ha₂ : a₂ ≤ a₁ := by decide)
    (hb₁ : b₁ ≤ b₀ := by decide) (hb₂ : b₂ ≤ b₁ := by decide)
    (heq : ∀ i : Fin 3,
      let c := (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card
      (if i.val + 1 < c then ![a₀, a₁, a₂] ⟨min (i.val + 1) 2, by omega⟩ - 1
       else if i.val + 1 = c then a₀ - W else ![a₀, a₁, a₂] i) = ![b₀, b₁, b₂] i := by decide) :
    stripStep W (diag3 a₀ a₁ a₂ ha₁ ha₂) = diag3 b₀ b₁ b₂ hb₁ hb₂ := by
  set d := diag3 a₀ a₁ a₂ ha₁ ha₂
  have hle : W ≤ d.rowLen 0 := by rw [rowLen_diag3_lt (by decide)]; exact hrow
  have hc : d.colLen (a₀ - W) =
      (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card := by
    change (ofRowLensFin ![a₀, a₁, a₂] _).colLen _ = _; exact colLen_ofRowLensFin _ _ _
  have hcc : (Finset.univ.filter fun k : Fin 3 ↦ a₀ - W < ![a₀, a₁, a₂] k).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [stripStep_of_le hle]; refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_removeRimHook (topHookCell_mem hW hle), removeRimHookRowLen_def]
  have hd0 : d.rowLen 0 = a₀ := by rw [rowLen_diag3_lt (by decide)]; rfl
  rw [hd0, hc, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt_zero i))]
  rcases lt_or_ge i 3 with hi | hi
  · have hstep := heq ⟨i, hi⟩; dsimp only at hstep
    rw [rowLen_diag3_lt hi, rowLen_diag3_lt hi, ← hstep]
    split_ifs with h1 h2
    · rw [rowLen_diag3_lt (by omega : i + 1 < 3)]; congr 2; ext; dsimp; omega
    · rfl
    · rfl
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      rowLen_diag3_ge hi, rowLen_diag3_ge hi]

private theorem stripRimHooks_step3 {W : ℕ} {d₁ d₂ : YoungDiagram} (hW : 1 ≤ W := by decide)
    (hrow : W ≤ d₁.rowLen 0 := by rw [rowLen_diag3_lt (by decide)]; decide)
    (hstep : stripStep W d₁ = d₂) : (stripRimHooks W d₁).1 = (stripRimHooks W d₂).1 := by
  rw [stripRimHooks_of_le hW hrow, hstep]
private theorem durfeeRect_eq3 {a : Fin 2} {μ : YoungDiagram}
    (hhi : μ.rowLen 3 ≤ 3 + a.val) (hlo : 2 + a.val < μ.rowLen 2) : durfeeRect a μ = 3 :=
  le_antisymm (by rw [← not_lt, lt_durfeeRect_iff, mem_iff_lt_rowLen]; omega)
    (by have := lt_durfeeRect_iff.mpr (mem_iff_lt_rowLen.mpr hlo); omega)

/-- Verification of Example 1 / Figure 2 on `λ = (15, 10, 6, 3, 2, 1, 1)`. -/
theorem witness_example_38 :
    let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    sqrank μ = 1 ∧ rerank μ = 3 ∧ Nonempty (PSq 38 1) ∧ Nonempty (PRe 38 3) := by
  let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hr {i : ℕ} (hi : i < 7) : μ.rowLen i = ![15, 10, 6, 3, 2, 1, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin_lt hi
  have hd0 : durfeeRect 0 μ = 3 := durfeeRect_eq3
    (by rw [hr (by decide)]; decide) (by rw [hr (by decide)]; decide)
  have hd1 : durfeeRect 1 μ = 3 := durfeeRect_eq3
    (by rw [hr (by decide)]; decide) (by rw [hr (by decide)]; decide)
  have hw0 : wing 0 μ = diag3 12 7 3 :=
    wing3_eq hd0 (by rw [hr (by decide)]; rfl) (by rw [hr (by decide)]; rfl)
      (by rw [hr (by decide)]; rfl)
  have hres0 : residualDiag 0 μ = diag3 3 2 2 := by
    rw [residualDiag_def, hd0, hw0,
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 8) (b₁ := 7) (b₂ := 3)),
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 6) (b₁ := 4) (b₂ := 3)),
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 3) (b₁ := 2) (b₂ := 2)),
      stripRimHooks_of_lt (by rw [rowLen_diag3_lt (by decide)]; decide)]
  have hsq : sqrank μ = 1 := by
    rw [sqrank_def, fStat_def, hd0, hres0, diag3_def]
    set R := ofRowLensFin ![3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp)
    have hRd : R.durfee = 2 := by
      rw [← durfeeRect_zero]; refine le_antisymm
        (by rw [← not_lt, lt_durfeeRect_iff, mem_iff_lt_rowLen,
              rowLen_ofRowLensFin_lt (by decide)]; decide)
        (by have := lt_durfeeRect_iff (a := 0).mpr (mem_iff_lt_rowLen.mpr
              (by rw [rowLen_ofRowLensFin_lt (by decide)]; decide : 1 + 0 < R.rowLen 1)); omega)
    have ha0 : R.frobeniusArm 0 = 2 := by
      rw [frobeniusArm_eq_rowLen_sub, rowLen_ofRowLensFin_lt (by decide)]; rfl
    have ha1 : R.frobeniusArm 1 = 0 := by
      rw [frobeniusArm_eq_rowLen_sub, rowLen_ofRowLensFin_lt (by decide)]; rfl
    have hl0 : R.frobeniusLeg 0 = 2 := by
      rw [frobeniusLeg_eq_colLen_sub, colLen_ofRowLensFin]; decide
    have hl1 : R.frobeniusLeg 1 = 1 := by
      rw [frobeniusLeg_eq_colLen_sub, colLen_ofRowLensFin]; decide
    dsimp only; rw [hRd, show Finset.range (2 + 1) = {0, 1, 2} by decide]
    simp [ha0, ha1, hl0, hl1]
  have hw1 : wing 1 μ = diag3 11 6 2 :=
    wing3_eq hd1 (by rw [hr (by decide)]; rfl) (by rw [hr (by decide)]; rfl)
      (by rw [hr (by decide)]; rfl)
  have hbot0 : diag3 0 0 0 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot]; rcases i with _ | _ | _ | i
    · rw [rowLen_diag3_lt (by decide)]; rfl
    · rw [rowLen_diag3_lt (by decide)]; rfl
    · rw [rowLen_diag3_lt (by decide)]; rfl
    · exact rowLen_diag3_ge (by omega))
  have hres1 : residualDiag 1 μ = ⊥ := by
    rw [residualDiag_def, hd1, hw1,
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 6) (b₁ := 6) (b₂ := 2)),
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 5) (b₁ := 1) (b₂ := 1)),
      stripRimHooks_step3 (hstep := stripStep_diag3 (b₀ := 0) (b₁ := 0) (b₂ := 0)),
      hbot0, stripRimHooks_bot]
  have hre : rerank μ = 3 := by
    rw [rerank_def, fStat_eq_durfeeRect_of_residualDiag_bot hres1, hd1]
  have hcard : μ.card = 38 := by rw [card_ofRowLensFin]; decide
  let p : (38 : ℕ).Partition := μ.toPartition hcard
  have hofp : ofPartition p = μ := ofPartition_toPartition hcard
  exact ⟨hsq, hre, ⟨⟨p, by rw [hofp]; exact hsq⟩⟩, ⟨⟨p, by rw [hofp]; exact hre⟩⟩⟩

end Papers.arxiv_2605_30806
