module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_03203.Basic

/-!
# Translation Normalization, Enumeration Types, and Row–Column Rotational Bijection

This module develops lattice translation equivalence (`TransEquiv`), canonical bottom-left cell
normalization (`IsNormalized`, `normalizePolyomino`), finite normalized subtypes and enumeration
counts (`RowConvexPolyomino`, `ColConvexPolyomino`, `rowConvexCount`, `colConvexCount`), equivalence
with the lattice translation quotient, and the $90^\circ$ clockwise rotational bijection between
row-convex and column-convex polyominoes from Sections 3 and 4 of Vincenzo M.
Scarrica, *A Partition-Based Generating Function for Row-Convex Polyominoes* (`arXiv:2605.03203v1`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.translateBy`, `Papers.arxiv_2605_03203.TransEquiv`,
  `Papers.arxiv_2605_03203.IsNormalized`, `Papers.arxiv_2605_03203.normalizePolyomino`,
  `Papers.arxiv_2605_03203.transEquiv_iff_normalizePolyomino_eq`: lattice translation equivalence
  and canonical bottom-left normalization.
- `Papers.arxiv_2605_03203.RowConvexPolyomino`, `Papers.arxiv_2605_03203.ColConvexPolyomino`,
  `Papers.arxiv_2605_03203.rowConvexCount`, `Papers.arxiv_2605_03203.colConvexCount`,
  `Papers.arxiv_2605_03203.rowConvexQuotientEquiv`,
  `Papers.arxiv_2605_03203.rowConvexCount_eq_card_quotient`: finite normalized subtypes via
  $\ell_1$ bounding boxes and equivalence with the translation quotient.
- `Papers.arxiv_2605_03203.rowConvexEquivColConvex`,
  `Papers.arxiv_2605_03203.rowConvexCount_eq_colConvexCount`: $90^\circ$ clockwise rotational
  bijection and count equality between row-convex and column-convex polyominoes of area $N$.

## Source correspondence

- `main.tex`:
  - Section 3 (line 213, $S(n)$ as enumeration of row-convex polyominoes of area $n$ up to
    translation): `RowConvexPolyomino`, `rowConvexCount`, `rowConvexQuotientEquiv`,
    `rowConvexCount_eq_card_quotient`.
  - Section 4, Corollary 4.2 (lines 496–508): `ColConvexPolyomino`,
    `colConvexCount`, `rowConvexEquivColConvex`, `rowConvexCount_eq_colConvexCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

/-! ### Lattice Translation Equivalence and Canonical Normalization -/

section Normalization

private lemma mem_map_gridIso (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ))
    (c : ℤ × ℤ) : c ∈ P.map e.toEquiv.toEmbedding ↔ e.symm c ∈ P :=
  Finset.mem_map_equiv

/-- Translate a finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ by the
offset $t \in \mathbb{Z} \times \mathbb{Z}$, sending each cell $c \in P$ to $c + t$. -/
@[nolint defsWithUnderscore]
def translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map (gridTranslateIso t).toEquiv.toEmbedding

lemma translateBy_def (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    translateBy t P = P.map (gridTranslateIso t).toEquiv.toEmbedding := by rfl

@[simp, grind =] lemma mem_translateBy {t : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} :
    c ∈ translateBy t P ↔ c - t ∈ P := by
  rw [translateBy_def, mem_map_gridIso, gridTranslateIso_symm_apply]

lemma add_mem_translateBy {t : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} :
    c + t ∈ translateBy t P ↔ c ∈ P := by
  rw [mem_translateBy, add_sub_cancel_right]

@[simp, grind =] lemma card_translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (translateBy t P).card = P.card := by
  rw [translateBy_def]; exact Finset.card_map _

@[simp, grind =] lemma translateBy_empty (t : ℤ × ℤ) : translateBy t ∅ = ∅ := by
  simp [translateBy_def]

@[simp, grind =] lemma translateBy_zero (P : Finset (ℤ × ℤ)) : translateBy 0 P = P := by
  ext c; simp

lemma translateBy_add (s t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    translateBy s (translateBy t P) = translateBy (s + t) P := by
  ext c; simp only [mem_translateBy, sub_sub, add_comm s t]

@[simp, grind =] lemma translateBy_neg_cancel (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    translateBy (-t) (translateBy t P) = P := by
  rw [translateBy_add, neg_add_cancel, translateBy_zero]

@[simp, grind =] lemma translateBy_nonempty {t : ℤ × ℤ} {P : Finset (ℤ × ℤ)} :
    (translateBy t P).Nonempty ↔ P.Nonempty := by
  rw [translateBy_def]; exact Finset.map_nonempty

lemma isPolyomino_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsPolyomino (translateBy t P) ↔ IsPolyomino P := by
  rw [translateBy_def]; exact isPolyomino_map_iff (gridTranslateIso t) P

lemma isRowConvex_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsRowConvex (translateBy t P) ↔ IsRowConvex P := by
  rw [translateBy_def]; exact isRowConvex_map_translate_iff t P

lemma isColConvex_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsColConvex (translateBy t P) ↔ IsColConvex P := by
  rw [translateBy_def]; exact isColConvex_map_translate_iff t P

lemma isRowConvexPolyomino_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (translateBy t P) ↔ IsRowConvexPolyomino P := by
  simp only [isRowConvexPolyomino_iff, isPolyomino_translateBy_iff, isRowConvex_translateBy_iff]

lemma isColConvexPolyomino_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsColConvexPolyomino (translateBy t P) ↔ IsColConvexPolyomino P := by
  simp only [isColConvexPolyomino_iff, isPolyomino_translateBy_iff, isColConvex_translateBy_iff]

lemma isConvexPolyomino_translateBy_iff (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    IsConvexPolyomino (translateBy t P) ↔ IsConvexPolyomino P := by
  simp only [isConvexPolyomino_iff, isPolyomino_translateBy_iff, isRowConvex_translateBy_iff,
    isColConvex_translateBy_iff]

/-- Two finite lattice configurations $P, Q \subseteq \mathbb{Z} \times \mathbb{Z}$ are *translation
equivalent* (`TransEquiv P Q`) if $Q = \mathrm{translateBy}\, t\, P$ for some
$t \in \mathbb{Z} \times \mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def TransEquiv (P Q : Finset (ℤ × ℤ)) : Prop :=
  ∃ t : ℤ × ℤ, translateBy t P = Q

lemma transEquiv_def (P Q : Finset (ℤ × ℤ)) :
    TransEquiv P Q = (∃ t : ℤ × ℤ, translateBy t P = Q) := by rfl

@[simp, grind =] lemma transEquiv_iff {P Q : Finset (ℤ × ℤ)} :
    TransEquiv P Q ↔ ∃ t : ℤ × ℤ, translateBy t P = Q := by rfl

lemma transEquiv_refl (P : Finset (ℤ × ℤ)) : TransEquiv P P :=
  transEquiv_iff.mpr ⟨0, translateBy_zero P⟩

lemma TransEquiv.symm {P Q : Finset (ℤ × ℤ)} (h : TransEquiv P Q) : TransEquiv Q P := by
  obtain ⟨t, rfl⟩ := transEquiv_iff.mp h
  exact transEquiv_iff.mpr ⟨-t, translateBy_neg_cancel t P⟩

lemma TransEquiv.trans {P Q R : Finset (ℤ × ℤ)} (h₁ : TransEquiv P Q) (h₂ : TransEquiv Q R) :
    TransEquiv P R := by
  obtain ⟨t₁, rfl⟩ := transEquiv_iff.mp h₁
  obtain ⟨t₂, rfl⟩ := transEquiv_iff.mp h₂
  exact transEquiv_iff.mpr ⟨t₂ + t₁, (translateBy_add t₂ t₁ P).symm⟩

/-- `TransEquiv` is an equivalence relation on `Finset (ℤ × ℤ)`. -/
theorem equivalence_transEquiv : Equivalence TransEquiv :=
  ⟨transEquiv_refl, TransEquiv.symm, TransEquiv.trans⟩

/-- The `Setoid` of finite lattice configurations modulo lattice translation. -/
@[nolint defsWithUnderscore]
def transEquivSetoid : Setoid (Finset (ℤ × ℤ)) where
  r := TransEquiv
  iseqv := equivalence_transEquiv

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is *canonically
normalized* (`IsNormalized P`) if its bottom-most row lies at $y = 0$ and the leftmost cell of row
$y = 0$ lies at $(0, 0)$. -/
@[nolint defsWithUnderscore]
def IsNormalized (P : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ P ∧ (∀ c ∈ P, 0 ≤ c.2) ∧ (∀ x : ℤ, (x, 0) ∈ P → 0 ≤ x)

lemma isNormalized_def (P : Finset (ℤ × ℤ)) :
    IsNormalized P = ((0, 0) ∈ P ∧ (∀ c ∈ P, 0 ≤ c.2) ∧ (∀ x : ℤ, (x, 0) ∈ P → 0 ≤ x)) := by rfl

@[simp, grind =] lemma isNormalized_iff {P : Finset (ℤ × ℤ)} :
    IsNormalized P ↔ (0, 0) ∈ P ∧ (∀ c ∈ P, 0 ≤ c.2) ∧ (∀ x : ℤ, (x, 0) ∈ P → 0 ≤ x) := by rfl

lemma IsNormalized.zero_mem {P : Finset (ℤ × ℤ)} (hP : IsNormalized P) : (0, 0) ∈ P :=
  (isNormalized_iff.mp hP).1

lemma IsNormalized.snd_nonneg {P : Finset (ℤ × ℤ)} (hP : IsNormalized P) {c : ℤ × ℤ} (hc : c ∈ P) :
    0 ≤ c.2 := (isNormalized_iff.mp hP).2.1 c hc

lemma IsNormalized.fst_nonneg_of_snd_zero {P : Finset (ℤ × ℤ)} (hP : IsNormalized P) {x : ℤ}
    (hx : (x, 0) ∈ P) : 0 ≤ x := (isNormalized_iff.mp hP).2.2 x hx

lemma IsNormalized.nonempty {P : Finset (ℤ × ℤ)} (hP : IsNormalized P) : P.Nonempty :=
  ⟨(0, 0), hP.zero_mem⟩

/-- Computable decidability of `IsNormalized`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsNormalized (P : Finset (ℤ × ℤ)) : Decidable (IsNormalized P) :=
  decidable_of_iff ((0, 0) ∈ P ∧ (∀ c ∈ P, 0 ≤ c.2) ∧ (∀ c ∈ P, c.2 = 0 → 0 ≤ c.1)) (by
    rw [isNormalized_iff]
    exact ⟨fun ⟨h0, hy, hx⟩ ↦ ⟨h0, hy, fun x hx0 ↦ hx (x, 0) hx0 rfl⟩,
     fun ⟨h0, hy, hx⟩ ↦ ⟨h0, hy, fun c hc hc0 ↦ hx c.1 (by rwa [← hc0])⟩⟩)

/-- At most one configuration in each translation orbit satisfies `IsNormalized`. -/
theorem eq_of_isNormalized_of_transEquiv {P Q : Finset (ℤ × ℤ)} (hP : IsNormalized P)
    (hQ : IsNormalized Q) (hPQ : TransEquiv P Q) : P = Q := by
  obtain ⟨⟨dx, dy⟩, rfl⟩ := transEquiv_iff.mp hPQ
  have hmemQ : (dx, dy) ∈ translateBy (dx, dy) P := by
    simpa using add_mem_translateBy (t := (dx, dy)) (c := (0, 0)).mpr hP.zero_mem
  have hdy_nonneg : 0 ≤ dy := hQ.snd_nonneg hmemQ
  have hmemP : (-dx, -dy) ∈ P := by
    have h0 := hQ.zero_mem
    rw [mem_translateBy] at h0; simpa using h0
  have hdy_le : 0 ≤ -dy := hP.snd_nonneg hmemP
  have hdy : dy = 0 := by omega
  subst hdy
  have hdx_nonneg : 0 ≤ dx := hQ.fst_nonneg_of_snd_zero hmemQ
  have hdx_le : 0 ≤ -dx := hP.fst_nonneg_of_snd_zero (by simpa using hmemP)
  have hdx : dx = 0 := by omega
  subst hdx
  exact (translateBy_zero P).symm

/-- Canonical translation normalization of $P \subseteq \mathbb{Z} \times \mathbb{Z}$, shifting
`anchorCell P` to the origin $(0, 0)$. -/
@[nolint defsWithUnderscore]
def normalizePolyomino (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  translateBy (-anchorCell P) P

lemma normalizePolyomino_def (P : Finset (ℤ × ℤ)) :
    normalizePolyomino P = translateBy (-anchorCell P) P := by rfl

@[simp, grind =] lemma card_normalizePolyomino (P : Finset (ℤ × ℤ)) :
    (normalizePolyomino P).card = P.card := by
  rw [normalizePolyomino_def, card_translateBy]

@[simp, grind =] lemma normalizePolyomino_empty : normalizePolyomino ∅ = ∅ := by
  rw [normalizePolyomino_def, translateBy_empty]

@[simp, grind =] lemma normalizePolyomino_nonempty {P : Finset (ℤ × ℤ)} :
    (normalizePolyomino P).Nonempty ↔ P.Nonempty := by
  rw [normalizePolyomino_def, translateBy_nonempty]

lemma transEquiv_normalizePolyomino (P : Finset (ℤ × ℤ)) :
    TransEquiv P (normalizePolyomino P) :=
  transEquiv_iff.mpr ⟨-anchorCell P, (normalizePolyomino_def P).symm⟩

/-- For every nonempty configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$,
`normalizePolyomino P` satisfies `IsNormalized`. -/
theorem isNormalized_normalizePolyomino {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    IsNormalized (normalizePolyomino P) := by
  rw [isNormalized_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [normalizePolyomino_def, mem_translateBy]
    have h0 : ((0 : ℤ), (0 : ℤ)) - -anchorCell P = anchorCell P := by ext <;> simp
    rw [h0]; exact anchorCell_mem hP
  · intro c hc
    rw [normalizePolyomino_def, mem_translateBy, sub_neg_eq_add] at hc
    have hle := anchorCell_snd_le hc
    simp only [Prod.snd_add] at hle; omega
  · intro x hx
    rw [normalizePolyomino_def, mem_translateBy, sub_neg_eq_add] at hx
    have hle := anchorCell_fst_le_of_snd_eq hx (by simp)
    simp only [Prod.fst_add] at hle; omega

lemma IsNormalized.normalizePolyomino_eq {P : Finset (ℤ × ℤ)} (hP : IsNormalized P) :
    normalizePolyomino P = P :=
  eq_of_isNormalized_of_transEquiv (isNormalized_normalizePolyomino hP.nonempty) hP
    (transEquiv_normalizePolyomino P).symm

/-- Two configurations $P$ and $Q$ are translation equivalent if and only if their canonical
normalizations coincide. -/
theorem transEquiv_iff_normalizePolyomino_eq {P Q : Finset (ℤ × ℤ)} :
    TransEquiv P Q ↔ normalizePolyomino P = normalizePolyomino Q := by
  constructor
  · intro hPQ
    by_cases hP : P.Nonempty
    · obtain ⟨t, rfl⟩ := transEquiv_iff.mp hPQ
      have hQ : (translateBy t P).Nonempty := translateBy_nonempty.mpr hP
      have hPt : TransEquiv P (translateBy t P) := transEquiv_iff.mpr ⟨t, rfl⟩
      exact eq_of_isNormalized_of_transEquiv (isNormalized_normalizePolyomino hP)
        (isNormalized_normalizePolyomino hQ)
        ((transEquiv_normalizePolyomino P).symm.trans
          (hPt.trans (transEquiv_normalizePolyomino (translateBy t P))))
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      subst hP
      obtain ⟨t, rfl⟩ := transEquiv_iff.mp hPQ
      simp
  · intro heq
    exact (transEquiv_normalizePolyomino P).trans
      (heq ▸ (transEquiv_normalizePolyomino Q).symm)

@[simp, grind =] lemma normalizePolyomino_translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    normalizePolyomino (translateBy t P) = normalizePolyomino P :=
  (transEquiv_iff_normalizePolyomino_eq.mp (transEquiv_iff.mpr ⟨t, rfl⟩)).symm

@[simp, grind =] lemma normalizePolyomino_idem (P : Finset (ℤ × ℤ)) :
    normalizePolyomino (normalizePolyomino P) = normalizePolyomino P := by
  rw [normalizePolyomino_def P, normalizePolyomino_translateBy, ← normalizePolyomino_def]

lemma isRowConvexPolyomino_normalizePolyomino_iff (P : Finset (ℤ × ℤ)) :
    IsRowConvexPolyomino (normalizePolyomino P) ↔ IsRowConvexPolyomino P := by
  rw [normalizePolyomino_def]; exact isRowConvexPolyomino_translateBy_iff (-anchorCell P) P

lemma isColConvexPolyomino_normalizePolyomino_iff (P : Finset (ℤ × ℤ)) :
    IsColConvexPolyomino (normalizePolyomino P) ↔ IsColConvexPolyomino P := by
  rw [normalizePolyomino_def]; exact isColConvexPolyomino_translateBy_iff (-anchorCell P) P

lemma isConvexPolyomino_normalizePolyomino_iff (P : Finset (ℤ × ℤ)) :
    IsConvexPolyomino (normalizePolyomino P) ↔ IsConvexPolyomino P := by
  rw [normalizePolyomino_def]; exact isConvexPolyomino_translateBy_iff (-anchorCell P) P

end Normalization

/-! ### Finite Enumeration Subtypes, Counts, and Rotational Bijection -/

section EnumerationTypes

/-- Every cell $(x, y)$ of a normalized polyomino $P$ of cardinality $N$ has $\ell_1$ norm
$|x| + |y| < N$, and hence $P \subseteq [-N, N] \times [0, N]$. -/
theorem subset_boundingBox_of_isPolyomino_isNormalized {P : Finset (ℤ × ℤ)} {N : ℕ}
    (hpoly : IsPolyomino P) (hcard : P.card = N) (hnorm : IsNormalized P) :
    P ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (0 : ℤ) (N : ℤ) := by
  intro c hc
  obtain ⟨w⟩ := hpoly.connected ⟨(0, 0), hnorm.zero_mem⟩ ⟨c, hc⟩
  let q := w.toPath
  let incl : polyominoGraph P →g gridGraphZ2 := ⟨Subtype.val, fun h ↦ h⟩
  have hdist : c.1.natAbs + c.2.natAbs ≤ q.1.length := by
    have h0 := natAbs_sub_le_walk_length (q.1.map incl)
    rw [SimpleGraph.Walk.length_map] at h0
    change ((0 : ℤ) - c.1).natAbs + ((0 : ℤ) - c.2).natAbs ≤ q.1.length at h0
    simpa using h0
  have hlen : q.1.length < N := by
    have hlt : q.1.length < Fintype.card P := q.2.length_lt
    rwa [Fintype.card_coe, hcard] at hlt
  have hy0 : 0 ≤ c.2 := hnorm.snd_nonneg hc
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega

/-- The type of canonically normalized row-convex polyominoes of area $N$. -/
@[nolint defsWithUnderscore]
abbrev RowConvexPolyomino (N : ℕ) : Type :=
  {P : Finset (ℤ × ℤ) // IsRowConvexPolyomino P ∧ P.card = N ∧ IsNormalized P}

/-- The type of canonically normalized column-convex polyominoes of area $N$. -/
@[nolint defsWithUnderscore]
abbrev ColConvexPolyomino (N : ℕ) : Type :=
  {P : Finset (ℤ × ℤ) // IsColConvexPolyomino P ∧ P.card = N ∧ IsNormalized P}

/-- Computable `Fintype` instance on `RowConvexPolyomino` via the $[-N, N] \times [0, N]$
bounding box. -/
@[nolint defsWithUnderscore]
instance instFintypeRowConvexPolyomino (N : ℕ) : Fintype (RowConvexPolyomino N) :=
  Fintype.subtype
    (((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (0 : ℤ) (N : ℤ)).powerset).filter
      fun P ↦ IsRowConvexPolyomino P ∧ P.card = N ∧ IsNormalized P)
    fun P ↦ by
      simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
      exact fun ⟨hrc, hcard, hnorm⟩ ↦
        subset_boundingBox_of_isPolyomino_isNormalized hrc.isPolyomino hcard hnorm

/-- Computable `Fintype` instance on `ColConvexPolyomino` via the $[-N, N] \times [0, N]$
bounding box. -/
@[nolint defsWithUnderscore]
instance instFintypeColConvexPolyomino (N : ℕ) : Fintype (ColConvexPolyomino N) :=
  Fintype.subtype
    (((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (0 : ℤ) (N : ℤ)).powerset).filter
      fun P ↦ IsColConvexPolyomino P ∧ P.card = N ∧ IsNormalized P)
    fun P ↦ by
      simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
      exact fun ⟨hcc, hcard, hnorm⟩ ↦
        subset_boundingBox_of_isPolyomino_isNormalized hcc.isPolyomino hcard hnorm

/-- The number $S_{\mathrm{row}}(N)$ of row-convex polyominoes of area $N$ up to lattice
translation. -/
@[nolint defsWithUnderscore]
def rowConvexCount (N : ℕ) : ℕ := Fintype.card (RowConvexPolyomino N)

lemma rowConvexCount_def (N : ℕ) : rowConvexCount N = Fintype.card (RowConvexPolyomino N) := by rfl

@[simp, grind =] lemma rowConvexCount_zero : rowConvexCount 0 = 0 := by
  rw [rowConvexCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨P, hrc, hcard, _⟩ ↦
    Finset.card_ne_zero_of_mem hrc.isPolyomino.nonempty.choose_spec hcard⟩

/-- The number $S_{\mathrm{col}}(N)$ of column-convex polyominoes of area $N$ up to lattice
translation. -/
@[nolint defsWithUnderscore]
def colConvexCount (N : ℕ) : ℕ := Fintype.card (ColConvexPolyomino N)

lemma colConvexCount_def (N : ℕ) : colConvexCount N = Fintype.card (ColConvexPolyomino N) := by rfl

@[simp, grind =] lemma colConvexCount_zero : colConvexCount 0 = 0 := by
  rw [colConvexCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨P, hcc, hcard, _⟩ ↦
    Finset.card_ne_zero_of_mem hcc.isPolyomino.nonempty.choose_spec hcard⟩

/-- Translation `Setoid` on unnormalized row-convex polyominoes of area $N$. -/
@[nolint defsWithUnderscore]
def rowConvexTransSetoid (N : ℕ) :
    Setoid {P : Finset (ℤ × ℤ) // IsRowConvexPolyomino P ∧ P.card = N} :=
  Setoid.comap Subtype.val transEquivSetoid

/-- Canonical equivalence between the translation quotient of unnormalized row-convex polyominoes of
area $N$ and `RowConvexPolyomino N`. -/
@[nolint defsWithUnderscore]
def rowConvexQuotientEquiv (N : ℕ) :
    Quotient (rowConvexTransSetoid N) ≃ RowConvexPolyomino N where
  toFun := Quotient.lift
    (fun P ↦ ⟨normalizePolyomino P.1,
      (isRowConvexPolyomino_normalizePolyomino_iff P.1).mpr P.2.1,
      (card_normalizePolyomino P.1).trans P.2.2,
      isNormalized_normalizePolyomino P.2.1.isPolyomino.nonempty⟩)
    fun P Q hPQ ↦ Subtype.ext
      ((transEquiv_iff_normalizePolyomino_eq (P := P.1) (Q := Q.1)).mp hPQ)
  invFun P := Quotient.mk (rowConvexTransSetoid N) ⟨P.1, P.2.1, P.2.2.1⟩
  left_inv := Quotient.ind fun P ↦ Quotient.sound
    (transEquiv_normalizePolyomino P.1).symm
  right_inv P := Subtype.ext P.2.2.2.normalizePolyomino_eq

@[simp, grind =] lemma rowConvexQuotientEquiv_mk (N : ℕ)
    (P : {P : Finset (ℤ × ℤ) // IsRowConvexPolyomino P ∧ P.card = N}) :
    (rowConvexQuotientEquiv N (Quotient.mk (rowConvexTransSetoid N) P)).1 =
      normalizePolyomino P.1 := by rfl

@[simp, grind =] lemma rowConvexQuotientEquiv_symm_apply (N : ℕ) (P : RowConvexPolyomino N) :
    (rowConvexQuotientEquiv N).symm P =
      Quotient.mk (rowConvexTransSetoid N) ⟨P.1, P.2.1, P.2.2.1⟩ := by rfl

/-- Computable `Fintype` instance on the translation quotient of row-convex polyominoes of area
$N$. -/
@[nolint defsWithUnderscore]
instance instFintypeRowConvexQuotient (N : ℕ) : Fintype (Quotient (rowConvexTransSetoid N)) :=
  Fintype.ofEquiv (RowConvexPolyomino N) (rowConvexQuotientEquiv N).symm

/-- `rowConvexCount N` equals the cardinality of the translation quotient of
`{P // IsRowConvexPolyomino P ∧ P.card = N}`. -/
theorem rowConvexCount_eq_card_quotient (N : ℕ) :
    rowConvexCount N = Fintype.card (Quotient (rowConvexTransSetoid N)) :=
  (rowConvexCount_def N).trans (Fintype.card_congr (rowConvexQuotientEquiv N).symm)

private lemma map_rotate90_translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (translateBy t P).map gridRotate90Iso.toEquiv.toEmbedding =
      translateBy (gridRotate90Iso t) (P.map gridRotate90Iso.toEquiv.toEmbedding) := by
  ext c
  simp only [mem_map_gridIso, mem_translateBy, gridRotate90Iso_apply, gridRotate90Iso_symm_apply]
  have heq : (c.2, -c.1) - t = ((c - (-t.2, t.1)).2, -(c - (-t.2, t.1)).1) :=
    Prod.ext (by simp) (by dsimp; omega)
  rw [heq]

private lemma map_rotate90_symm_translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (translateBy t P).map gridRotate90Iso.symm.toEquiv.toEmbedding =
      translateBy (gridRotate90Iso.symm t) (P.map gridRotate90Iso.symm.toEquiv.toEmbedding) := by
  ext c
  simp only [mem_map_gridIso, RelIso.symm_symm, mem_translateBy, gridRotate90Iso_apply,
    gridRotate90Iso_symm_apply]
  have heq : (-c.2, c.1) - t = (-(c - (t.2, -t.1)).2, (c - (t.2, -t.1)).1) :=
    Prod.ext (by dsimp; omega) (by simp)
  rw [heq]

private lemma map_rotate90_symm_map_rotate90 (P : Finset (ℤ × ℤ)) :
    (P.map gridRotate90Iso.toEquiv.toEmbedding).map gridRotate90Iso.symm.toEquiv.toEmbedding =
      P := by
  ext c
  rw [mem_map_gridIso, mem_map_gridIso]
  simp

private lemma map_rotate90_map_rotate90_symm (P : Finset (ℤ × ℤ)) :
    (P.map gridRotate90Iso.symm.toEquiv.toEmbedding).map gridRotate90Iso.toEquiv.toEmbedding =
      P := by
  ext c
  rw [mem_map_gridIso, mem_map_gridIso]
  simp

/-- Bijection $\Psi$ between normalized row-convex polyominoes of area $N$ and normalized
column-convex polyominoes of area $N$, induced by $90^\circ$ clockwise rotation
(`gridRotate90Iso.symm`, $(x, y) \mapsto (y, -x)$) followed by canonical translation
normalization. -/
@[nolint defsWithUnderscore]
def rowConvexEquivColConvex (N : ℕ) : RowConvexPolyomino N ≃ ColConvexPolyomino N where
  toFun P :=
    ⟨normalizePolyomino (P.1.map gridRotate90Iso.symm.toEquiv.toEmbedding),
     (isColConvexPolyomino_normalizePolyomino_iff _).mpr
       ((isColConvexPolyomino_map_rotate90_symm_iff P.1).mpr P.2.1),
     by rw [card_normalizePolyomino, Finset.card_map, P.2.2.1],
     isNormalized_normalizePolyomino (Finset.map_nonempty.mpr P.2.1.isPolyomino.nonempty)⟩
  invFun Q :=
    ⟨normalizePolyomino (Q.1.map gridRotate90Iso.toEquiv.toEmbedding),
     (isRowConvexPolyomino_normalizePolyomino_iff _).mpr
       ((isRowConvexPolyomino_map_rotate90_iff Q.1).mpr Q.2.1),
     by rw [card_normalizePolyomino, Finset.card_map, Q.2.2.1],
     isNormalized_normalizePolyomino (Finset.map_nonempty.mpr Q.2.1.isPolyomino.nonempty)⟩
  left_inv P := by
    apply Subtype.ext; dsimp only
    rw [normalizePolyomino_def (P.1.map gridRotate90Iso.symm.toEquiv.toEmbedding),
      map_rotate90_translateBy, map_rotate90_map_rotate90_symm,
      normalizePolyomino_translateBy, P.2.2.2.normalizePolyomino_eq]
  right_inv Q := by
    apply Subtype.ext; dsimp only
    rw [normalizePolyomino_def (Q.1.map gridRotate90Iso.toEquiv.toEmbedding),
      map_rotate90_symm_translateBy, map_rotate90_symm_map_rotate90,
      normalizePolyomino_translateBy, Q.2.2.2.normalizePolyomino_eq]

@[simp, grind =] lemma rowConvexEquivColConvex_apply (N : ℕ) (P : RowConvexPolyomino N) :
    (rowConvexEquivColConvex N P).1 =
      normalizePolyomino (P.1.map gridRotate90Iso.symm.toEquiv.toEmbedding) := by rfl

@[simp, grind =] lemma rowConvexEquivColConvex_symm_apply (N : ℕ) (Q : ColConvexPolyomino N) :
    ((rowConvexEquivColConvex N).symm Q).1 =
      normalizePolyomino (Q.1.map gridRotate90Iso.toEquiv.toEmbedding) := by rfl

/-- The number of row-convex polyominoes of area $N$ equals the number of column-convex polyominoes
of area $N$ for every $N \in \mathbb{N}$. -/
theorem rowConvexCount_eq_colConvexCount (N : ℕ) : rowConvexCount N = colConvexCount N := by
  rw [rowConvexCount_def, colConvexCount_def]
  exact Fintype.card_congr (rowConvexEquivColConvex N)

end EnumerationTypes

end Papers.arxiv_2605_03203
