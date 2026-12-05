module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya P. Das, Durgesh Kumar, "A Quantum
   Latin Square of Order Six with Cardinality 29", arXiv:2608.12607,
   https://arxiv.org/abs/2608.12607. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.QuantumLatinSquare.OrderSixSpectrum
public import Papers.arxiv_2608_12607.Preliminaries
public import Papers.arxiv_2608_12607.Separation

/-!
# Order-Six Cardinality Spectrum (Corollary 4.1)

Bridges the paper's `QuantumLatinSquare` and `qlsSpectrum` definitions with the general
projective ray-count spectrum results in
`PaperLib.Combinatorics.QuantumLatinSquare.OrderSixSpectrum`, and combines Theorem 1.1
(`exists_real_qls6_card_29`, cardinality `29`) with the general `n + 1` obstruction (proved
unconditionally in Lean) and the attainability hypotheses from the cited preprints of Zhang,
Lv, and Cao (`arXiv:2607.19969v2`, Table 6) and Xu (`arXiv:2607.11800v3`, Theorems 3–7 and
Corollary 1) to characterize `Spec(QLS(6)) = {6, 8, 9, ..., 36}`.

## Main declarations

- `QuantumLatinSquare.card_eq_projectiveRayCard`: identifies `Φ.card` with
  `QuantumLatinSquare.projectiveRayCard`.
- `mem_qlsSpectrum_iff_exists_orthonormal`: translates `c ∈ qlsSpectrum n` into the
  orthonormal-array existence form used in `OrderSixSpectrum`.
- `mem_qlsSpectrum_six_of_card_29`, `six_mem_qlsSpectrum_six`, `seven_not_mem_qlsSpectrum_six`,
  `qlsSpectrum_six_subset`: unconditional order-six spectrum results (`29 ∈ Spec(QLS(6))`,
  `6 ∈ Spec(QLS(6))`, `7 ∉ Spec(QLS(6))`, and `Spec(QLS(6)) ⊆ {6, 8, ..., 36}`).
- `mem_qlsSpectrum_six_iff`, `qlsSpectrum_six_eq`: Corollary 4.1.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`), Section 4:
- Corollary : `mem_qlsSpectrum_six_iff`, `qlsSpectrum_six_eq`.

## Formalization Notes

None.
-/

public section

namespace QuantumLatinSquare

noncomputable abbrev projectiveRayCard {𝕜 : Type*} {E : Type*} {ι κ : Type*}
    [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype κ]
    (Φ : ι → κ → E) (hne : ∀ i j, Φ i j ≠ 0) : ℕ :=
  PaperLib.QuantumLatinSquare.projectiveRayCard (𝕜 := 𝕜) Φ hne

def ZhangLvCao2026Table6Hypothesis : Prop :=
  ∀ c : ℕ, 8 ≤ c → c ≤ 23 →
    ∃ Φ : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0,
        PaperLib.QuantumLatinSquare.projectiveRayCard (𝕜 := ℂ) Φ hne = c

def Xu2026Order6CardinalitiesHypothesis : Prop :=
  ∀ c : ℕ, 24 ≤ c → c ≤ 36 → c ≠ 29 →
    ∃ Φ : Fin 6 → Fin 6 → EuclideanSpace ℂ (Fin 6),
      (∀ i, Orthonormal ℂ (Φ i)) ∧
      (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
      ∃ hne : ∀ i j, Φ i j ≠ 0,
        PaperLib.QuantumLatinSquare.projectiveRayCard (𝕜 := ℂ) Φ hne = c

end QuantumLatinSquare

namespace Papers.arxiv_2608_12607

/-- `QuantumLatinSquare.card` coincides with `_root_.QuantumLatinSquare.projectiveRayCard` over
`ℂ`. -/
theorem QuantumLatinSquare.card_eq_projectiveRayCard {n : ℕ} (Φ : QuantumLatinSquare n) :
    Φ.card = _root_.QuantumLatinSquare.projectiveRayCard (𝕜 := ℂ) Φ.entries Φ.entry_ne_zero := by
  classical
  rw [Φ.card_def]
  dsimp only [_root_.QuantumLatinSquare.projectiveRayCard]
  rw [PaperLib.QuantumLatinSquare.projectiveRayCard_eq_card_image (𝕜 := ℂ)]
  rfl

/-- Membership in `qlsSpectrum n` is equivalent to the existence of an `n × n` array in
`EuclideanSpace ℂ (Fin n)` with orthonormal rows and columns having `projectiveRayCard = c`. -/
theorem mem_qlsSpectrum_iff_exists_orthonormal {n c : ℕ} :
    c ∈ qlsSpectrum n ↔
      ∃ Φ : Fin n → Fin n → EuclideanSpace ℂ (Fin n),
        (∀ i, Orthonormal ℂ (Φ i)) ∧
        (∀ j, Orthonormal ℂ (fun i ↦ Φ i j)) ∧
        ∃ hne : ∀ i j, Φ i j ≠ 0,
          _root_.QuantumLatinSquare.projectiveRayCard (𝕜 := ℂ) Φ hne = c := by
  rw [mem_qlsSpectrum_iff]
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨Φ.entries, Φ.row_orthonormal, Φ.col_orthonormal, Φ.entry_ne_zero,
      Φ.card_eq_projectiveRayCard.symm⟩
  · rintro ⟨entries, hrow, hcol, hne, hcard⟩
    refine ⟨⟨entries, hrow, hcol⟩, ?_⟩
    rw [QuantumLatinSquare.card_eq_projectiveRayCard]
    exact hcard

/-- Unconditional witness that `29 ∈ qlsSpectrum 6` via `Phi29` (Theorem 1.1). -/
theorem mem_qlsSpectrum_six_of_card_29 : 29 ∈ qlsSpectrum 6 :=
  mem_qlsSpectrum_iff 6 29 |>.mpr ⟨Phi29, Phi29_card⟩

/-- Unconditional witness that `6 ∈ qlsSpectrum 6` via the order-six cyclic shift array. -/
theorem six_mem_qlsSpectrum_six : 6 ∈ qlsSpectrum 6 :=
  mem_qlsSpectrum_iff_exists_orthonormal.mpr
    PaperLib.QuantumLatinSquare.exists_orthonormal_rayCard_six

/-- Unconditional obstruction showing `7 ∉ qlsSpectrum 6` (Zhang, Wang, and Ji 2026,
Lemma 3.1). -/
theorem seven_not_mem_qlsSpectrum_six : 7 ∉ qlsSpectrum 6 := by
  intro h7
  exact PaperLib.QuantumLatinSquare.not_exists_orthonormal_rayCard_seven
    (mem_qlsSpectrum_iff_exists_orthonormal.mp h7)

/-- Unconditional inclusion `Spec(QLS(6)) ⊆ {c : ℕ | 6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7}`. -/
theorem qlsSpectrum_six_subset : qlsSpectrum 6 ⊆ { c : ℕ | 6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7 } := by
  intro c hc
  obtain ⟨Φ, hrow, _, hne, rfl⟩ := mem_qlsSpectrum_iff_exists_orthonormal.mp hc
  refine ⟨PaperLib.QuantumLatinSquare.le_projectiveRayCard_of_orthonormal_rows Φ hrow hne, ?_, ?_⟩
  · exact (PaperLib.QuantumLatinSquare.projectiveRayCard_le_sq (𝕜 := ℂ) Φ hne).trans (by decide)
  · exact PaperLib.QuantumLatinSquare.projectiveRayCard_ne_succ_of_orthonormal_rows Φ hrow hne

/-- Corollary 4.1, pointwise form: conditional on the order-six
attainability results of Zhang, Lv, and Cao (`arXiv:2607.19969v2`, Table 6) and Xu
(`arXiv:2607.11800v3`, Theorems 3–7 and Corollary 1), a quantum Latin square of order six exists
with cardinality `c` if and only if `6 ≤ c ≤ 36` and `c ≠ 7`. -/
theorem mem_qlsSpectrum_six_iff
    (hZ : _root_.QuantumLatinSquare.ZhangLvCao2026Table6Hypothesis)
    (hX : _root_.QuantumLatinSquare.Xu2026Order6CardinalitiesHypothesis)
    (c : ℕ) :
    c ∈ qlsSpectrum 6 ↔ 6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7 := by
  constructor
  · exact fun hc ↦ qlsSpectrum_six_subset hc
  · rintro ⟨h6, h36, h7⟩
    by_cases hc6 : c = 6
    · subst hc6; exact six_mem_qlsSpectrum_six
    · by_cases hc29 : c = 29
      · subst hc29; exact mem_qlsSpectrum_six_of_card_29
      · by_cases hc23 : c ≤ 23
        · exact mem_qlsSpectrum_iff_exists_orthonormal.mpr (hZ c (by omega) hc23)
        · exact mem_qlsSpectrum_iff_exists_orthonormal.mpr (hX c (by omega) h36 hc29)

/-- Corollary 4.1, set-equality form: conditional on the order-six
attainability results of Zhang, Lv, and Cao (`arXiv:2607.19969v2`, Table 6) and Xu
(`arXiv:2607.11800v3`, Theorems 3–7 and Corollary 1),
`Spec(QLS(6)) = {c : ℕ | 6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7}`. -/
theorem qlsSpectrum_six_eq
    (hZ : _root_.QuantumLatinSquare.ZhangLvCao2026Table6Hypothesis)
    (hX : _root_.QuantumLatinSquare.Xu2026Order6CardinalitiesHypothesis) :
    qlsSpectrum 6 = { c : ℕ | 6 ≤ c ∧ c ≤ 36 ∧ c ≠ 7 } := by
  ext c
  exact mem_qlsSpectrum_six_iff hZ hX c

end Papers.arxiv_2608_12607
