module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_03203.Examples
public import Papers.arxiv_2605_03203.PartitionEnumeration

/-!
# Vertical-Axis Mirror Symmetry, Orbit Counting, and Row-Length Parity Characterization

This module formalizes vertical-axis mirror reflection on normalized row-convex polyominoes,
equivalence classes of row-convex polyominoes up to mirror reflection, Burnside's orbit-counting
identity, and the row-length parity characterization of mirror-symmetric configurations (including
counterexamples and the repaired formula for all-even-row configurations) from Section 5 of
Vincenzo M. Scarrica, *A Partition-Based Generating Function for Row-Convex Polyominoes*
(`arXiv:2605.03203v1`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_03203.reflectXRowConvex`,
  `Papers.arxiv_2605_03203.involutive_reflectXRowConvex`,
  `Papers.arxiv_2605_03203.reflectXRowConvexEquiv`,
  `Papers.arxiv_2605_03203.IsMirrorSymmetric`: vertical-axis mirror reflection on
  `RowConvexPolyomino N`, its involution structure, and the mirror-symmetry predicate.
- `Papers.arxiv_2605_03203.MirrorEquiv`,
  `Papers.arxiv_2605_03203.DistinctRowConvexPolyomino`,
  `Papers.arxiv_2605_03203.distinctRowConvexCount`,
  `Papers.arxiv_2605_03203.symmetricRowConvexCount`,
  `Papers.arxiv_2605_03203.two_mul_distinctRowConvexCount`: mirror-reflection quotient type,
  enumeration counts $S_{\mathrm{distinct}}(N)$ and $S_{\mathrm{sym}}(N)$, and the orbit identity
  $2 S_{\mathrm{distinct}}(N) = S_{\mathrm{row}}(N) + S_{\mathrm{sym}}(N)$.
- `Papers.arxiv_2605_03203.HasSameRowParity`,
  `Papers.arxiv_2605_03203.not_isMirrorSymmetric_of_not_hasSameRowParity`,
  `Papers.arxiv_2605_03203.two_mul_card_mixedParity_orbits`,
  `Papers.arxiv_2605_03203.odd_card_twoRowShifts_of_odd`,
  `Papers.arxiv_2605_03203.existsUnique_mirrorSymmetric_of_hasSameRowParity`,
  `Papers.arxiv_2605_03203.symmetricRowConvexCount_eq_card_sameParity`: exact parity analysis of
  mirror-symmetric row-convex polyominoes across mixed-parity, odd-row, and same-parity fibers.
- `Papers.arxiv_2605_03203.tetrominoORowConvex`,
  `Papers.arxiv_2605_03203.isMirrorSymmetric_tetrominoORowConvex`,
  `Papers.arxiv_2605_03203.evenPodiumHexomino6`,
  `Papers.arxiv_2605_03203.isMirrorSymmetric_evenPodiumHexomino6`,
  `Papers.arxiv_2605_03203.card_evenRowConvex_four_and_orbits`: counterexamples showing that
  all-even-row polyominoes admit mirror-symmetric elements and odd fiber counts.

## Source correspondence

- `main.tex`:
  - Section 5 (lines 513–515, vertical-axis reflection of row-convex polyominoes):
    `reflectXRowConvex`, `involutive_reflectXRowConvex`, `reflectXRowConvexEquiv`.
  - Section 5, first item (lines 518–519, all-even-length rows): `tetrominoORowConvex`,
    `isMirrorSymmetric_tetrominoORowConvex`, `evenPodiumHexomino6`,
    `isMirrorSymmetric_evenPodiumHexomino6`, `card_evenRowConvex_four_and_orbits`, and repaired
    same-parity characterization `existsUnique_mirrorSymmetric_of_hasSameRowParity`.
  - Section 5, second item (lines 520–522, mixed-parity contiguous rows):
    `not_isMirrorSymmetric_of_mixed_adjacent_parity`,
    `not_isMirrorSymmetric_of_not_hasSameRowParity`, `two_mul_card_mixedParity_orbits`.
  - Section 5, third item (lines 523–525, two odd-length rows): `odd_card_twoRowShifts_of_odd`,
    `existsUnique_twoRow_mirrorSymmetric_of_odd`.

## Formalization Notes

- **Section 5, first bullet (lines 518–519)**: The statement asserts that if all rows of a
  row-convex polyomino have even length, then every reflected polyomino is distinct from its
  original and the total count can be exactly halved. Because two even row lengths $L_1, L_2$ still
  give an odd shift count $L_1 + L_2 - 1$ with a unique half-integer-centered alignment
  $d = (L_1 - L_2) / 2$, every all-even row-length composition admits a unique mirror-symmetric
  polyomino up to translation (`existsUnique_mirrorSymmetric_of_hasSameRowParity`). Concretely, the
  $2 \times 2$ square `tetrominoORowConvex` ($N = 4$, rows $[2, 2]$) and the unequal-row hexomino
  `evenPodiumHexomino6` ($N = 6$, rows $[2, 4]$, shift count $5$) are fixed by
  `reflectXRowConvex` (`isMirrorSymmetric_tetrominoORowConvex`,
  `isMirrorSymmetric_evenPodiumHexomino6`), and at $N = 4$ the $4$ all-even-row polyominoes form
  $3 \ne 4 / 2$ mirror-equivalence classes (`card_evenRowConvex_four_and_orbits`). Exact halving
  holds instead on the mixed-parity locus (`two_mul_card_mixedParity_orbits`).
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

/-! ### Vertical-Axis Mirror Reflection and Orbit-Counting Identity -/

section ReflectionQuotient

private lemma mem_map_gridIso (e : gridGraphZ2 ≃g gridGraphZ2) (P : Finset (ℤ × ℤ))
    (c : ℤ × ℤ) : c ∈ P.map e.toEquiv.toEmbedding ↔ e.symm c ∈ P :=
  Finset.mem_map_equiv

private lemma mem_map_reflectX {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} :
    c ∈ P.map gridReflectXIso.toEquiv.toEmbedding ↔ (-c.1, c.2) ∈ P := by
  rw [mem_map_gridIso, gridReflectXIso_symm_apply]

private lemma map_reflectX_translateBy (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    (translateBy t P).map gridReflectXIso.toEquiv.toEmbedding =
      translateBy (-t.1, t.2) (P.map gridReflectXIso.toEquiv.toEmbedding) := by
  ext ⟨x, y⟩
  simp only [mem_map_reflectX, mem_translateBy]
  have heq : (-x, y) - t = (-((x, y) - (-t.1, t.2)).1, ((x, y) - (-t.1, t.2)).2) :=
    Prod.ext (by dsimp; omega) rfl
  rw [heq]

private lemma map_reflectX_involutive (P : Finset (ℤ × ℤ)) :
    (P.map gridReflectXIso.toEquiv.toEmbedding).map gridReflectXIso.toEquiv.toEmbedding = P := by
  ext ⟨x, y⟩; rw [mem_map_reflectX, mem_map_reflectX]; simp

/-- Vertical-axis mirror reflection $(x, y) \mapsto (-x, y)$ followed by canonical translation
normalization on `RowConvexPolyomino N`. -/
@[nolint defsWithUnderscore]
def reflectXRowConvex {N : ℕ} (P : RowConvexPolyomino N) : RowConvexPolyomino N :=
  ⟨normalizePolyomino (P.1.map gridReflectXIso.toEquiv.toEmbedding),
   (isRowConvexPolyomino_normalizePolyomino_iff _).mpr
     ((isRowConvexPolyomino_map_reflectX_iff P.1).mpr P.2.1),
   by rw [card_normalizePolyomino, Finset.card_map, P.2.2.1],
   isNormalized_normalizePolyomino (Finset.map_nonempty.mpr P.2.1.isPolyomino.nonempty)⟩

lemma reflectXRowConvex_def {N : ℕ} (P : RowConvexPolyomino N) :
    (reflectXRowConvex P).1 =
      normalizePolyomino (P.1.map gridReflectXIso.toEquiv.toEmbedding) := by rfl

@[simp, grind =] lemma coe_reflectXRowConvex {N : ℕ} (P : RowConvexPolyomino N) :
    (reflectXRowConvex P).1 =
      normalizePolyomino (P.1.map gridReflectXIso.toEquiv.toEmbedding) := by rfl

/-- `reflectXRowConvex` is an involution on `RowConvexPolyomino N`. -/
theorem involutive_reflectXRowConvex (N : ℕ) :
    Function.Involutive (reflectXRowConvex (N := N)) := fun P ↦ by
  apply Subtype.ext
  rw [coe_reflectXRowConvex, coe_reflectXRowConvex,
    normalizePolyomino_def (P.1.map gridReflectXIso.toEquiv.toEmbedding),
    map_reflectX_translateBy, map_reflectX_involutive, normalizePolyomino_translateBy,
    P.2.2.2.normalizePolyomino_eq]

@[simp, grind =] lemma reflectXRowConvex_reflectXRowConvex {N : ℕ} (P : RowConvexPolyomino N) :
    reflectXRowConvex (reflectXRowConvex P) = P :=
  involutive_reflectXRowConvex N P

/-- Self-inverse permutation of `RowConvexPolyomino N` induced by vertical-axis mirror
reflection. -/
@[nolint defsWithUnderscore]
def reflectXRowConvexEquiv (N : ℕ) : Equiv.Perm (RowConvexPolyomino N) :=
  (involutive_reflectXRowConvex N).toPerm reflectXRowConvex

@[simp, grind =] lemma reflectXRowConvexEquiv_apply {N : ℕ} (P : RowConvexPolyomino N) :
    reflectXRowConvexEquiv N P = reflectXRowConvex P :=
  congrFun (Function.Involutive.coe_toPerm (involutive_reflectXRowConvex N)) P

/-- Geometric characterization: `reflectXRowConvex P = Q` if and only if the unnormalized vertical
reflection of $P$ is a lattice translate of $Q$. -/
theorem reflectXRowConvex_eq_iff_transEquiv {N : ℕ} (P Q : RowConvexPolyomino N) :
    reflectXRowConvex P = Q ↔
      TransEquiv (P.1.map gridReflectXIso.toEquiv.toEmbedding) Q.1 := by
  rw [Subtype.ext_iff, coe_reflectXRowConvex, transEquiv_iff_normalizePolyomino_eq,
    Q.2.2.2.normalizePolyomino_eq]

/-- A normalized row-convex polyomino $P$ is *mirror-symmetric* (`IsMirrorSymmetric P`) if it is
fixed by `reflectXRowConvex` (equivalently, invariant under vertical-axis reflection up to lattice
translation). -/
@[nolint defsWithUnderscore]
def IsMirrorSymmetric {N : ℕ} (P : RowConvexPolyomino N) : Prop :=
  reflectXRowConvex P = P

lemma isMirrorSymmetric_def {N : ℕ} (P : RowConvexPolyomino N) :
    IsMirrorSymmetric P = (reflectXRowConvex P = P) := by rfl

@[simp, grind =] lemma isMirrorSymmetric_iff {N : ℕ} {P : RowConvexPolyomino N} :
    IsMirrorSymmetric P ↔ reflectXRowConvex P = P := by rfl

/-- Computable `Decidable` instance on `IsMirrorSymmetric P`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsMirrorSymmetric {N : ℕ} (P : RowConvexPolyomino N) :
    Decidable (IsMirrorSymmetric P) :=
  decidable_of_iff (reflectXRowConvex P = P) isMirrorSymmetric_iff.symm

/-- `P` is mirror-symmetric if and only if its vertical-axis reflection is translation-equivalent to
`P`. -/
theorem isMirrorSymmetric_iff_transEquiv {N : ℕ} (P : RowConvexPolyomino N) :
    IsMirrorSymmetric P ↔ TransEquiv (P.1.map gridReflectXIso.toEquiv.toEmbedding) P.1 := by
  rw [isMirrorSymmetric_iff, reflectXRowConvex_eq_iff_transEquiv]

/-- Equivalence relation identifying a normalized row-convex polyomino with its vertical-axis
mirror image. -/
@[nolint defsWithUnderscore]
def MirrorEquiv {N : ℕ} (P Q : RowConvexPolyomino N) : Prop :=
  P = Q ∨ reflectXRowConvex P = Q

lemma mirrorEquiv_def {N : ℕ} (P Q : RowConvexPolyomino N) :
    MirrorEquiv P Q = (P = Q ∨ reflectXRowConvex P = Q) := by rfl

@[simp, grind =] lemma mirrorEquiv_iff {N : ℕ} {P Q : RowConvexPolyomino N} :
    MirrorEquiv P Q ↔ P = Q ∨ reflectXRowConvex P = Q := by rfl

/-- Computable `DecidableRel` instance on `MirrorEquiv`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelMirrorEquiv (N : ℕ) : DecidableRel (MirrorEquiv (N := N)) :=
  fun P Q ↦ inferInstanceAs (Decidable (P = Q ∨ reflectXRowConvex P = Q))

/-- `MirrorEquiv` is an equivalence relation on `RowConvexPolyomino N`. -/
theorem equivalence_mirrorEquiv (N : ℕ) : Equivalence (MirrorEquiv (N := N)) where
  refl P := Or.inl rfl
  symm := by
    rintro P Q (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by rw [← h, reflectXRowConvex_reflectXRowConvex])
  trans := by
    rintro P Q R (rfl | hPQ) (rfl | hQR)
    · exact Or.inl rfl
    · exact Or.inr hQR
    · exact Or.inr hPQ
    · exact Or.inl (by rw [← hQR, ← hPQ, reflectXRowConvex_reflectXRowConvex])

/-- Setoid of normalized row-convex polyominoes of area $N$ modulo vertical-axis mirror
reflection. -/
@[nolint defsWithUnderscore]
def mirrorEquivSetoid (N : ℕ) : Setoid (RowConvexPolyomino N) where
  r := MirrorEquiv
  iseqv := equivalence_mirrorEquiv N

/-- Quotient type of distinct row-convex polyominoes of area $N$ up to lattice translation and
vertical-axis mirror reflection. -/
@[nolint defsWithUnderscore]
abbrev DistinctRowConvexPolyomino (N : ℕ) : Type :=
  Quotient (mirrorEquivSetoid N)

/-- Computable `Fintype` instance on `DistinctRowConvexPolyomino N`. -/
@[nolint defsWithUnderscore]
instance instFintypeDistinctRowConvexPolyomino (N : ℕ) :
    Fintype (DistinctRowConvexPolyomino N) :=
  @Quotient.fintype _ _ (mirrorEquivSetoid N)
    (fun P Q ↦ inferInstanceAs (Decidable (P = Q ∨ reflectXRowConvex P = Q)))

/-- Number $S_{\mathrm{distinct}}(N)$ of distinct row-convex polyominoes of area $N$ up to
vertical-axis mirror reflection. -/
@[nolint defsWithUnderscore]
def distinctRowConvexCount (N : ℕ) : ℕ :=
  Fintype.card (DistinctRowConvexPolyomino N)

lemma distinctRowConvexCount_def (N : ℕ) :
    distinctRowConvexCount N = Fintype.card (DistinctRowConvexPolyomino N) := by rfl

@[simp, grind =] lemma distinctRowConvexCount_zero : distinctRowConvexCount 0 = 0 := by
  rw [distinctRowConvexCount_def, Fintype.card_eq_zero_iff]
  exact ⟨Quotient.ind fun P ↦
    Finset.card_ne_zero_of_mem P.2.1.isPolyomino.nonempty.choose_spec P.2.2.1⟩

/-- Number $S_{\mathrm{sym}}(N)$ of mirror-symmetric normalized row-convex polyominoes of area
$N$. -/
@[nolint defsWithUnderscore]
def symmetricRowConvexCount (N : ℕ) : ℕ :=
  Fintype.card {P : RowConvexPolyomino N // IsMirrorSymmetric P}

lemma symmetricRowConvexCount_def (N : ℕ) :
    symmetricRowConvexCount N =
      Fintype.card {P : RowConvexPolyomino N // IsMirrorSymmetric P} := by rfl

private lemma two_mul_card_quotient_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    {τ : α → α} (hτ : Function.Involutive τ) (s : Setoid α) [Fintype (Quotient s)]
    (hs : ∀ x y : α, s.r x y ↔ x = y ∨ τ x = y) :
    2 * Fintype.card (Quotient s) = Fintype.card α + Fintype.card {x : α // τ x = x} := by
  classical
  have hpart :
      (Finset.univ : Finset α).card + (Finset.univ.filter fun x : α ↦ τ x = x).card =
        ∑ x : α, if τ x = x then 2 else 1 := by
    rw [Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> rfl
  have hfib :
      ∑ _q : Quotient s, (2 : ℕ) = ∑ x : α, if τ x = x then 2 else 1 := by
    have hsplit := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset (Quotient s))) (g := Quotient.mk s)
      (f := fun x : α ↦ if τ x = x then 2 else 1) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hsplit]
    refine Finset.sum_congr rfl (Quotient.ind fun x _ ↦ ?_)
    have hset :
        (Finset.univ.filter fun y : α ↦ Quotient.mk s y = Quotient.mk s x) = {x, τ x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hs]
      exact ⟨by rintro (rfl | hy); exacts [Or.inl rfl, Or.inr (by rw [← hy, hτ y])],
        by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (hτ x)]⟩
    rw [hset]
    by_cases hfix : τ x = x
    · simp [hfix]
    · have hne : x ≠ τ x := fun h ↦ hfix h.symm
      rw [Finset.sum_pair hne]
      have hfix' : τ (τ x) ≠ τ x := by rw [hτ x]; exact hne
      simp [hfix, hfix']
  rw [← Finset.card_univ (α := α), Fintype.card_subtype, hpart, ← hfib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- Burnside's orbit-counting identity for vertical-axis mirror reflection:
$2 S_{\mathrm{distinct}}(N) = S_{\mathrm{row}}(N) + S_{\mathrm{sym}}(N)$ for all
$N \in \mathbb{N}$. -/
theorem two_mul_distinctRowConvexCount (N : ℕ) :
    2 * distinctRowConvexCount N = rowConvexCount N + symmetricRowConvexCount N := by
  rw [distinctRowConvexCount_def, rowConvexCount_def, symmetricRowConvexCount_def]
  have h := two_mul_card_quotient_of_involutive (involutive_reflectXRowConvex N)
    (mirrorEquivSetoid N) (fun _ _ ↦ Iff.rfl)
  simpa [isMirrorSymmetric_def] using h

/-- Every reflection orbit contains at least one and at most two normalized polyominoes:
$S_{\mathrm{row}}(N) \le 2 S_{\mathrm{distinct}}(N)$ and
$S_{\mathrm{distinct}}(N) \le S_{\mathrm{row}}(N)$. -/
theorem distinctRowConvexCount_le_and_two_mul_ge (N : ℕ) :
    rowConvexCount N ≤ 2 * distinctRowConvexCount N ∧
      distinctRowConvexCount N ≤ rowConvexCount N := by
  have hburn := two_mul_distinctRowConvexCount N
  have hsym_le : symmetricRowConvexCount N ≤ rowConvexCount N := by
    rw [symmetricRowConvexCount_def, rowConvexCount_def]
    exact Fintype.card_subtype_le _
  omega

end ReflectionQuotient

/-! ### Row-Stacking Coordinates of Mirror Reflection and Exact Parity Characterization -/

section ParityCharacterization

/-- Reflected admissible shift vector on `c : Composition N` ($N \ge 1$), sending row $i$ from
offset $s_i$ to $c_0 - c_i - s_i$. -/
@[nolint defsWithUnderscore]
def reflectXAdmissibleShifts {N : ℕ} (hN : 1 ≤ N) (c : Composition N)
    (s : AdmissibleRowShifts c) : AdmissibleRowShifts c :=
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  ⟨fun i ↦ (c.blocksFun ⟨0, hlen⟩ : ℤ) - (c.blocksFun i : ℤ) - s.1 i,
   isAdmissibleListShift_iff.mpr ⟨fun i hi ↦ by
      have hi0 : i = ⟨0, hlen⟩ := Fin.ext hi
      subst hi0
      have h0 : s.1 ⟨0, hlen⟩ = 0 := (isAdmissibleListShift_iff.mp s.2).1 ⟨0, hlen⟩ rfl
      rw [h0]; omega,
    fun k hk ↦ by
      have hstep := (isAdmissibleListShift_iff.mp s.2).2 k hk
      rw [mem_twoRowShifts] at hstep ⊢
      have hg0 : c.blocksFun ⟨k, Nat.lt_of_succ_lt hk⟩ =
          c.blocks[k]'(Nat.lt_of_succ_lt hk) := rfl
      have hg1 : c.blocksFun ⟨k + 1, hk⟩ = c.blocks[k + 1]'hk := rfl
      rw [hg0, hg1]; omega⟩⟩

private lemma stackRows_reflectXAdmissibleShifts {N : ℕ} (hN : 1 ≤ N) (c : Composition N)
    (s : AdmissibleRowShifts c) :
    normalizePolyomino ((stackRows c s.1).map gridReflectXIso.toEquiv.toEmbedding) =
      stackRows c (reflectXAdmissibleShifts hN c s).1 := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  have hs0 : s.1 ⟨0, hlen⟩ = 0 := (isAdmissibleListShift_iff.mp s.2).1 ⟨0, hlen⟩ rfl
  have hb0 : 1 ≤ c.blocksFun ⟨0, hlen⟩ := c.one_le_blocksFun ⟨0, hlen⟩
  have hne : ((stackRows c s.1).map gridReflectXIso.toEquiv.toEmbedding).Nonempty :=
    Finset.map_nonempty.mpr ⟨(0, 0), mem_stackRows.mpr ⟨⟨0, hlen⟩, rfl, by omega, by dsimp; omega⟩⟩
  refine eq_of_isNormalized_of_transEquiv (isNormalized_normalizePolyomino hne)
    (isNormalized_stackRows hN c (reflectXAdmissibleShifts hN c s)) ?_
  refine (transEquiv_normalizePolyomino _).symm.trans (transEquiv_iff.mpr
    ⟨((c.blocksFun ⟨0, hlen⟩ : ℤ) - 1, 0), ?_⟩)
  ext ⟨x, y⟩
  simp only [mem_translateBy, mem_map_reflectX, mem_stackRows, reflectXAdmissibleShifts]
  constructor
  · rintro ⟨i, hy, h1, h2⟩
    refine ⟨i, ?_, ?_, ?_⟩ <;> (dsimp at hy h1 h2 ⊢; omega)
  · rintro ⟨i, hy, h1, h2⟩
    refine ⟨i, ?_, ?_, ?_⟩ <;> (dsimp at hy h1 h2 ⊢; omega)

/-- Under `rowConvexEquivSigmaShifts`, `reflectXRowConvex` preserves the row-length composition `c`
and acts on shifts by `reflectXAdmissibleShifts`. -/
theorem rowConvexEquivSigmaShifts_reflectX {N : ℕ} (hN : 1 ≤ N) (c : Composition N)
    (s : AdmissibleRowShifts c) :
    reflectXRowConvex ((rowConvexEquivSigmaShifts hN).symm ⟨c, s⟩) =
      (rowConvexEquivSigmaShifts hN).symm ⟨c, reflectXAdmissibleShifts hN c s⟩ := by
  apply Subtype.ext
  rw [coe_reflectXRowConvex, rowConvexEquivSigmaShifts_symm_apply,
    rowConvexEquivSigmaShifts_symm_apply, stackRows_reflectXAdmissibleShifts]

/-- Vertical-axis mirror reflection preserves the bottom-to-top row-length composition of every
normalized row-convex polyomino. -/
@[simp, grind =] theorem polyominoComposition_reflectXRowConvex {N : ℕ}
    (P : RowConvexPolyomino N) :
    polyominoComposition (reflectXRowConvex P) = polyominoComposition P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact False.elim
      (Finset.card_ne_zero_of_mem P.2.1.isPolyomino.nonempty.choose_spec P.2.2.1)
  · obtain ⟨⟨c, s⟩, rfl⟩ := (rowConvexEquivSigmaShifts hN).symm.surjective P
    rw [rowConvexEquivSigmaShifts_reflectX, ← rowConvexEquivSigmaShifts_apply_fst hN,
      ← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma reflectXAdmissibleShifts_eq_self_iff {N : ℕ} (hN : 1 ≤ N) (c : Composition N)
    (s : AdmissibleRowShifts c) :
    reflectXAdmissibleShifts hN c s = s ↔
      ∀ (k : ℕ) (hk : k + 1 < c.length),
        2 * (s.1 ⟨k + 1, hk⟩ - s.1 ⟨k, Nat.lt_of_succ_lt hk⟩) =
          (c.blocks[k]'(Nat.lt_of_succ_lt hk) : ℤ) - (c.blocks[k + 1]'hk : ℤ) := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  have hs0 : s.1 ⟨0, hlen⟩ = 0 := (isAdmissibleListShift_iff.mp s.2).1 ⟨0, hlen⟩ rfl
  rw [Subtype.ext_iff, funext_iff]
  constructor
  · intro h k hk
    have hk0 := h ⟨k, Nat.lt_of_succ_lt hk⟩
    have hk1 := h ⟨k + 1, hk⟩
    dsimp [reflectXAdmissibleShifts] at hk0 hk1
    have hg0 : c.blocksFun ⟨k, Nat.lt_of_succ_lt hk⟩ = c.blocks[k]'(Nat.lt_of_succ_lt hk) := rfl
    have hg1 : c.blocksFun ⟨k + 1, hk⟩ = c.blocks[k + 1]'hk := rfl
    rw [hg0] at hk0; rw [hg1] at hk1; omega
  · intro h ⟨m, hm⟩
    dsimp [reflectXAdmissibleShifts]
    suffices h2 : 2 * s.1 ⟨m, hm⟩ = (c.blocksFun ⟨0, hlen⟩ : ℤ) - (c.blocksFun ⟨m, hm⟩ : ℤ) by
      omega
    induction m with
    | zero => rw [hs0]; omega
    | succ k ih =>
      have hk0 : k < c.length := Nat.lt_of_succ_lt hm
      have hstep := h k hm
      have hg0 : c.blocksFun ⟨k, hk0⟩ = c.blocks[k]'hk0 := rfl
      have hg1 : c.blocksFun ⟨k + 1, hm⟩ = c.blocks[k + 1]'hm := rfl
      have ih' := ih hk0
      rw [← hg0, ← hg1] at hstep; omega

/-- Predicate asserting that all row lengths of `c : Composition N` have the same parity. -/
@[nolint defsWithUnderscore]
def HasSameRowParity {N : ℕ} (c : Composition N) : Prop :=
  ∀ x ∈ c.blocks, ∀ y ∈ c.blocks, x % 2 = y % 2

lemma hasSameRowParity_def {N : ℕ} (c : Composition N) :
    HasSameRowParity c = (∀ x ∈ c.blocks, ∀ y ∈ c.blocks, x % 2 = y % 2) := by rfl

@[simp, grind =] lemma hasSameRowParity_iff {N : ℕ} {c : Composition N} :
    HasSameRowParity c ↔ ∀ x ∈ c.blocks, ∀ y ∈ c.blocks, x % 2 = y % 2 := by rfl

/-- Computable `Decidable` instance on `HasSameRowParity c`. -/
@[nolint defsWithUnderscore]
instance instDecidableHasSameRowParity {N : ℕ} (c : Composition N) :
    Decidable (HasSameRowParity c) :=
  inferInstanceAs (Decidable (∀ x ∈ c.blocks, ∀ y ∈ c.blocks, x % 2 = y % 2))

private lemma hasSameRowParity_iff_adj {N : ℕ} (c : Composition N) :
    HasSameRowParity c ↔
      ∀ (k : ℕ) (hk : k + 1 < c.length),
        (c.blocks[k]'(Nat.lt_of_succ_lt hk)) % 2 = (c.blocks[k + 1]'hk) % 2 := by
  rw [hasSameRowParity_iff]
  constructor
  · intro h k hk
    exact h _ (List.getElem_mem _) _ (List.getElem_mem _)
  · intro h x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have h0 : ∀ (m : ℕ) (hm : m < c.blocks.length),
        c.blocks[m]'hm % 2 = c.blocks[0]'(Nat.zero_lt_of_lt hm) % 2 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (h k hk).symm.trans (ih (Nat.lt_of_succ_lt hk))
    have h0' : c.blocks[0]'(Nat.zero_lt_of_lt hi) = c.blocks[0]'(Nat.zero_lt_of_lt hj) := rfl
    rw [h0 i hi, h0 j hj, h0']

/-- If two contiguous rows of $P$ have mixed parity, then $P$ is not mirror-symmetric
(`reflectXRowConvex P ≠ P`). -/
theorem not_isMirrorSymmetric_of_mixed_adjacent_parity {N : ℕ} (P : RowConvexPolyomino N)
    {k : ℕ} (hk : k + 1 < (polyominoComposition P).length)
    (hmix : ((polyominoComposition P).blocks[k]'(Nat.lt_of_succ_lt hk)) % 2 ≠
      ((polyominoComposition P).blocks[k + 1]'hk) % 2) :
    ¬ IsMirrorSymmetric P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact False.elim
      (Finset.card_ne_zero_of_mem P.2.1.isPolyomino.nonempty.choose_spec P.2.2.1)
  · obtain ⟨⟨c, s⟩, rfl⟩ := (rowConvexEquivSigmaShifts hN).symm.surjective P
    intro hsym
    have hc : polyominoComposition ((rowConvexEquivSigmaShifts hN).symm ⟨c, s⟩) = c := by
      rw [← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply]
    have hk' : k + 1 < c.length := hc ▸ hk
    have hmix' : (c.blocks[k]'(Nat.lt_of_succ_lt hk')) % 2 ≠ (c.blocks[k + 1]'hk') % 2 := by
      convert hmix using 2 <;> simp [hc]
    rw [isMirrorSymmetric_iff, rowConvexEquivSigmaShifts_reflectX] at hsym
    have hrefl : reflectXAdmissibleShifts hN c s = s :=
      eq_of_heq (Sigma.mk.inj ((rowConvexEquivSigmaShifts hN).symm.injective hsym)).2
    have hstep := (reflectXAdmissibleShifts_eq_self_iff hN c s).mp hrefl k hk'
    omega

/-- If `polyominoComposition P` does not have uniform row parity, then `P` is strictly distinct
from its vertical-axis reflection. -/
theorem not_isMirrorSymmetric_of_not_hasSameRowParity {N : ℕ} (P : RowConvexPolyomino N)
    (h : ¬ HasSameRowParity (polyominoComposition P)) : ¬ IsMirrorSymmetric P := by
  rw [hasSameRowParity_iff_adj] at h
  push Not at h
  obtain ⟨k, hk, hmix⟩ := h
  exact not_isMirrorSymmetric_of_mixed_adjacent_parity P hk hmix

/-- Subtype of normalized row-convex polyominoes of area $N$ whose row lengths do not all have the
same parity (equivalently, have at least one contiguous mixed-parity pair). -/
@[nolint defsWithUnderscore]
abbrev MixedParityRowConvex (N : ℕ) : Type :=
  {P : RowConvexPolyomino N // ¬ HasSameRowParity (polyominoComposition P)}

/-- Mirror equivalence restricted to `MixedParityRowConvex N`. -/
@[nolint defsWithUnderscore]
def mixedParityMirrorSetoid (N : ℕ) : Setoid (MixedParityRowConvex N) :=
  Setoid.comap Subtype.val (mirrorEquivSetoid N)

/-- Computable `Fintype` instance on the mirror quotient of `MixedParityRowConvex N`. -/
@[nolint defsWithUnderscore]
instance instFintypeQuotientMixedParity (N : ℕ) :
    Fintype (Quotient (mixedParityMirrorSetoid N)) :=
  @Quotient.fintype _ _ (mixedParityMirrorSetoid N)
    (fun P Q ↦ inferInstanceAs (Decidable (MirrorEquiv P.1 Q.1)))

/-- Exact halving on the mixed-parity locus: the number of mirror-reflection classes of
mixed-parity row-convex polyominoes of area $N$ is exact half of `Fintype.card
(MixedParityRowConvex N)`. -/
theorem two_mul_card_mixedParity_orbits (N : ℕ) :
    2 * Fintype.card (Quotient (mixedParityMirrorSetoid N)) =
      Fintype.card (MixedParityRowConvex N) := by
  let τ : MixedParityRowConvex N → MixedParityRowConvex N := fun P ↦
    ⟨reflectXRowConvex P.1, by rw [polyominoComposition_reflectXRowConvex]; exact P.2⟩
  have hτ : Function.Involutive τ := fun P ↦
    Subtype.ext (reflectXRowConvex_reflectXRowConvex P.1)
  have hburn := two_mul_card_quotient_of_involutive hτ (mixedParityMirrorSetoid N)
    (fun P Q ↦ by
      change MirrorEquiv P.1 Q.1 ↔ P = Q ∨ τ P = Q
      simp only [mirrorEquiv_iff, Subtype.ext_iff, τ])
  have hfix0 : Fintype.card {P : MixedParityRowConvex N // τ P = P} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨P, hP⟩ ↦
      not_isMirrorSymmetric_of_not_hasSameRowParity P.1 P.2 (congrArg Subtype.val hP)⟩
  rw [hburn, hfix0, add_zero]

/-- Unique mirror-symmetric shift vector for a composition `c` with uniform row-length parity:
$s_i = (c_0 - c_i) / 2$. -/
@[nolint defsWithUnderscore]
def sameParitySymmetricShift {N : ℕ} (hN : 1 ≤ N) (c : Composition N)
    (hpar : HasSameRowParity c) : AdmissibleRowShifts c :=
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  ⟨fun i ↦ ((c.blocksFun ⟨0, hlen⟩ : ℤ) - (c.blocksFun i : ℤ)) / 2,
   isAdmissibleListShift_iff.mpr ⟨fun i hi ↦ by
      have hi0 : i = ⟨0, hlen⟩ := Fin.ext hi
      subst hi0; simp,
    fun k hk ↦ by
      have hk0 : k < c.length := Nat.lt_of_succ_lt hk
      have hp0 := (hasSameRowParity_iff.mp hpar) _ (c.blocksFun_mem_blocks ⟨0, hlen⟩)
        _ (c.blocksFun_mem_blocks ⟨k, hk0⟩)
      have hp1 := (hasSameRowParity_iff.mp hpar) _ (c.blocksFun_mem_blocks ⟨0, hlen⟩)
        _ (c.blocksFun_mem_blocks ⟨k + 1, hk⟩)
      have hb0 : 1 ≤ c.blocksFun ⟨k, hk0⟩ := c.one_le_blocksFun ⟨k, hk0⟩
      have hb1 : 1 ≤ c.blocksFun ⟨k + 1, hk⟩ := c.one_le_blocksFun ⟨k + 1, hk⟩
      have hg0 : c.blocksFun ⟨k, hk0⟩ = c.blocks[k]'hk0 := rfl
      have hg1 : c.blocksFun ⟨k + 1, hk⟩ = c.blocks[k + 1]'hk := rfl
      rw [mem_twoRowShifts, ← hg0, ← hg1]; omega⟩⟩

private lemma reflectXAdmissibleShifts_sameParitySymmetricShift {N : ℕ} (hN : 1 ≤ N)
    (c : Composition N) (hpar : HasSameRowParity c) :
    reflectXAdmissibleShifts hN c (sameParitySymmetricShift hN c hpar) =
      sameParitySymmetricShift hN c hpar := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  rw [reflectXAdmissibleShifts_eq_self_iff]
  intro k hk
  have hk0 : k < c.length := Nat.lt_of_succ_lt hk
  have hp0 := (hasSameRowParity_iff.mp hpar) _ (c.blocksFun_mem_blocks ⟨0, hlen⟩)
    _ (c.blocksFun_mem_blocks ⟨k, hk0⟩)
  have hp1 := (hasSameRowParity_iff.mp hpar) _ (c.blocksFun_mem_blocks ⟨0, hlen⟩)
    _ (c.blocksFun_mem_blocks ⟨k + 1, hk⟩)
  have hg0 : c.blocksFun ⟨k, hk0⟩ = c.blocks[k]'hk0 := rfl
  have hg1 : c.blocksFun ⟨k + 1, hk⟩ = c.blocks[k + 1]'hk := rfl
  dsimp [sameParitySymmetricShift]; rw [← hg0, ← hg1]; omega

/-- For $N \ge 1$ and any ordered composition `c : Composition N` whose parts all have the same
parity, there exists a unique mirror-symmetric normalized row-convex polyomino with row-length
composition `c`. -/
theorem existsUnique_mirrorSymmetric_of_hasSameRowParity {N : ℕ} (hN : 1 ≤ N)
    {c : Composition N} (hpar : HasSameRowParity c) :
    ∃! P : RowConvexPolyomino N, polyominoComposition P = c ∧ IsMirrorSymmetric P := by
  let s₀ := sameParitySymmetricShift hN c hpar
  have hs₀_fix := reflectXAdmissibleShifts_sameParitySymmetricShift hN c hpar
  let P₀ := (rowConvexEquivSigmaShifts hN).symm ⟨c, s₀⟩
  refine ⟨P₀, ⟨?_, ?_⟩, fun P ⟨hcP, hsymP⟩ ↦ ?_⟩
  · rw [← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply]
  · rw [isMirrorSymmetric_iff]
    dsimp [P₀]
    rw [rowConvexEquivSigmaShifts_reflectX, hs₀_fix]
  · obtain ⟨⟨c', s⟩, rfl⟩ := (rowConvexEquivSigmaShifts hN).symm.surjective P
    have hc' : c' = c := by
      rwa [← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply] at hcP
    subst c'
    rw [isMirrorSymmetric_iff, rowConvexEquivSigmaShifts_reflectX] at hsymP
    have hs_fix : reflectXAdmissibleShifts hN c s = s :=
      eq_of_heq (Sigma.mk.inj ((rowConvexEquivSigmaShifts hN).symm.injective hsymP)).2
    have hs_eq : s = s₀ := by
      apply Subtype.ext; ext ⟨m, hm⟩
      have hlen : 0 < c.length := c.length_pos_iff.mpr hN
      have h1 : (c.blocksFun ⟨0, hlen⟩ : ℤ) - (c.blocksFun ⟨m, hm⟩ : ℤ) - s.1 ⟨m, hm⟩ =
          s.1 ⟨m, hm⟩ := congrFun (congrArg Subtype.val hs_fix) ⟨m, hm⟩
      have h2 : (c.blocksFun ⟨0, hlen⟩ : ℤ) - (c.blocksFun ⟨m, hm⟩ : ℤ) - s₀.1 ⟨m, hm⟩ =
          s₀.1 ⟨m, hm⟩ := congrFun (congrArg Subtype.val hs₀_fix) ⟨m, hm⟩
      omega
    subst s; rfl

/-- When two row lengths $L_1, L_2 \ge 1$ are both odd, the number of admissible two-row shifts
$L_1 + L_2 - 1$ is odd. -/
theorem odd_card_twoRowShifts_of_odd {L₁ L₂ : ℕ} (h₁ : Odd L₁) (h₂ : Odd L₂) :
    Odd (twoRowShifts L₁ L₂).card := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  rw [card_twoRowShifts (by omega) (by omega)]
  exact ⟨a + b, by omega⟩

/-- Two-row ordered composition $[L_1, L_2]$ of $L_1 + L_2$ for $L_1, L_2 \ge 1$. -/
@[nolint defsWithUnderscore]
def twoRowComposition {L₁ L₂ : ℕ} (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) : Composition (L₁ + L₂) where
  blocks := [L₁, L₂]
  blocks_pos {x} hx := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  blocks_sum := by simp

/-- For any two odd row lengths $L_1, L_2$, there exists a unique mirror-symmetric normalized
row-convex polyomino with two-row composition $[L_1, L_2]$. -/
theorem existsUnique_twoRow_mirrorSymmetric_of_odd {L₁ L₂ : ℕ} (h₁ : Odd L₁) (h₂ : Odd L₂) :
    ∃! P : RowConvexPolyomino (L₁ + L₂),
      polyominoComposition P = twoRowComposition h₁.pos h₂.pos ∧ IsMirrorSymmetric P := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  refine existsUnique_mirrorSymmetric_of_hasSameRowParity (by omega) ?_
  rw [hasSameRowParity_iff]
  intro x hx y hy
  simp only [twoRowComposition, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-- For every $N \ge 1$, the number of mirror-symmetric normalized row-convex polyominoes of area
$N$ equals the number of ordered compositions of $N$ whose parts all have the same parity. -/
theorem symmetricRowConvexCount_eq_card_sameParity {N : ℕ} (hN : 1 ≤ N) :
    symmetricRowConvexCount N = Fintype.card {c : Composition N // HasSameRowParity c} := by
  rw [symmetricRowConvexCount_def]
  refine Fintype.card_congr
    { toFun := fun P ↦ ⟨polyominoComposition P.1, by
        by_contra hnp
        exact not_isMirrorSymmetric_of_not_hasSameRowParity P.1 hnp P.2⟩
      invFun := fun c ↦
        let huniq := existsUnique_mirrorSymmetric_of_hasSameRowParity hN c.2
        ⟨huniq.choose, huniq.choose_spec.1.2⟩
      left_inv := fun P ↦ by
        apply Subtype.ext
        have hpar : HasSameRowParity (polyominoComposition P.1) := by
          by_contra hnp
          exact not_isMirrorSymmetric_of_not_hasSameRowParity P.1 hnp P.2
        exact ((existsUnique_mirrorSymmetric_of_hasSameRowParity hN hpar).choose_spec.2
          P.1 ⟨rfl, P.2⟩).symm
      right_inv := fun c ↦ by
        apply Subtype.ext
        exact (existsUnique_mirrorSymmetric_of_hasSameRowParity hN c.2).choose_spec.1.1 }

end ParityCharacterization

/-! ### Counterexamples for All-Even-Row Configurations -/

section EvenRowCounterexamples

/-- The $2 \times 2$ square `tetrominoO` packaged as an element of `RowConvexPolyomino 4`. -/
@[nolint defsWithUnderscore]
def tetrominoORowConvex : RowConvexPolyomino 4 :=
  ⟨tetrominoO,
   isRowConvexPolyomino_iff.mpr
     ⟨isConvexPolyomino_tetrominoO.isPolyomino, isConvexPolyomino_tetrominoO.isRowConvex⟩,
   card_tetrominoO,
   isNormalized_tetrominoO⟩

/-- Counterexample to Section 5, first bullet at $N = 4$: all rows of `tetrominoORowConvex` have
even length ($[2, 2]$), yet `tetrominoORowConvex` is fixed by vertical-axis mirror reflection. -/
theorem isMirrorSymmetric_tetrominoORowConvex :
    (polyominoComposition tetrominoORowConvex).blocks = [2, 2] ∧
      IsMirrorSymmetric tetrominoORowConvex := by
  let c22 := twoRowComposition (L₁ := 2) (L₂ := 2) (by omega) (by omega)
  have hpar : HasSameRowParity c22 := by
    rw [hasSameRowParity_iff]; intro x hx y hy
    simp only [c22, twoRowComposition, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hP : tetrominoORowConvex =
      (rowConvexEquivSigmaShifts (by omega)).symm
        ⟨c22, sameParitySymmetricShift (by omega) c22 hpar⟩ := by
    apply Subtype.ext; ext ⟨x, y⟩
    simp only [tetrominoORowConvex, tetrominoO_def, rowConvexEquivSigmaShifts_symm_apply,
      mem_stackRows, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨0, by simp [c22, twoRowComposition, Composition.length]⟩, rfl,
          by simp [sameParitySymmetricShift], by simp [sameParitySymmetricShift, c22,
            twoRowComposition, Composition.blocksFun]⟩
      · exact ⟨⟨0, by simp [c22, twoRowComposition, Composition.length]⟩, rfl,
          by simp [sameParitySymmetricShift], by simp [sameParitySymmetricShift, c22,
            twoRowComposition, Composition.blocksFun]⟩
      · exact ⟨⟨1, by simp [c22, twoRowComposition, Composition.length]⟩, rfl,
          by simp [sameParitySymmetricShift, c22, twoRowComposition, Composition.blocksFun],
          by simp [sameParitySymmetricShift, c22, twoRowComposition, Composition.blocksFun]⟩
      · exact ⟨⟨1, by simp [c22, twoRowComposition, Composition.length]⟩, rfl,
          by simp [sameParitySymmetricShift, c22, twoRowComposition, Composition.blocksFun],
          by simp [sameParitySymmetricShift, c22, twoRowComposition, Composition.blocksFun]⟩
    · rintro ⟨⟨k, hk⟩, hy, h1, h2⟩
      have hk2 : k < 2 := by simpa [c22, twoRowComposition, Composition.length] using hk
      have hb0 : c22.blocksFun ⟨0, by simp [c22, twoRowComposition, Composition.length]⟩ = 2 := rfl
      rcases k with _ | _ | k
      · dsimp [sameParitySymmetricShift] at hy h1 h2
        rw [hb0] at h1 h2; omega
      · have hb1 : c22.blocksFun ⟨1, hk⟩ = 2 := rfl
        dsimp [sameParitySymmetricShift] at hy h1 h2
        rw [hb0, hb1] at h1 h2; omega
      · omega
  refine ⟨?_, ?_⟩
  · rw [hP, ← rowConvexEquivSigmaShifts_apply_fst (by omega), Equiv.apply_symm_apply]; rfl
  · rw [isMirrorSymmetric_iff, hP, rowConvexEquivSigmaShifts_reflectX,
      reflectXAdmissibleShifts_sameParitySymmetricShift]

/-- Normalized 6-cell podium hexomino with unequal even row lengths $[2, 4]$ and top-row offset
$-1$: $\{(0, 0), (1, 0), (-1, 1), (0, 1), (1, 1), (2, 1)\}$. -/
@[nolint defsWithUnderscore]
def evenPodiumHexomino6 : RowConvexPolyomino 6 :=
  (rowConvexEquivSigmaShifts (by omega)).symm
    ⟨twoRowComposition (L₁ := 2) (L₂ := 4) (by omega) (by omega),
     sameParitySymmetricShift (by omega)
       (twoRowComposition (L₁ := 2) (L₂ := 4) (by omega) (by omega))
       (by
         rw [hasSameRowParity_iff]
         intro x hx y hy
         simp only [twoRowComposition, List.mem_cons, List.not_mem_nil, or_false] at hx hy
         rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega)⟩

private lemma card_composition_fiber {N : ℕ} (hN : 1 ≤ N) (c : Composition N) :
    Fintype.card {P : RowConvexPolyomino N // polyominoComposition P = c} = compShiftProd c := by
  rw [← card_admissibleRowShifts hN c, ← Finset.card_univ, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (s : AdmissibleRowShifts c) _ ↦
      ⟨(rowConvexEquivSigmaShifts hN).symm ⟨c, s⟩, by
        rw [← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply]⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s₁ _ s₂ _ heq ↦ by
      have h1 := (rowConvexEquivSigmaShifts hN).symm.injective (congrArg Subtype.val heq)
      exact eq_of_heq (Sigma.mk.inj h1).2)
    (fun ⟨P, hP⟩ _ ↦ by
      obtain ⟨⟨c', s⟩, rfl⟩ := (rowConvexEquivSigmaShifts hN).symm.surjective P
      have hc' : c' = c := by
        rwa [← rowConvexEquivSigmaShifts_apply_fst hN, Equiv.apply_symm_apply] at hP
      cases hc'
      exact ⟨s, Finset.mem_univ _, rfl⟩)

/-- Counterexample with unequal even row lengths ($[2, 4]$, $N = 6$): all rows of
`evenPodiumHexomino6` have even length, yet `evenPodiumHexomino6` is mirror-symmetric, and its
row-length fiber has odd cardinality $5$. -/
theorem isMirrorSymmetric_evenPodiumHexomino6 :
    (polyominoComposition evenPodiumHexomino6).blocks = [2, 4] ∧
      IsMirrorSymmetric evenPodiumHexomino6 ∧
      Fintype.card {P : RowConvexPolyomino 6 //
        polyominoComposition P =
          twoRowComposition (L₁ := 2) (L₂ := 4) (by omega) (by omega)} = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evenPodiumHexomino6, ← rowConvexEquivSigmaShifts_apply_fst (by omega),
      Equiv.apply_symm_apply]; rfl
  · rw [isMirrorSymmetric_iff, evenPodiumHexomino6, rowConvexEquivSigmaShifts_reflectX,
      reflectXAdmissibleShifts_sameParitySymmetricShift]
  · rw [card_composition_fiber (N := 6) (by omega)
      (twoRowComposition (L₁ := 2) (L₂ := 4) (by omega) (by omega)), compShiftProd_def]
    change listShiftProd [2, 4] = 5
    simp [listShiftProd_cons_cons, listShiftProd_singleton]

/-- Subtype of normalized row-convex polyominoes of area $N$ whose rows all have even length. -/
@[nolint defsWithUnderscore]
abbrev AllEvenRowConvex (N : ℕ) : Type :=
  {P : RowConvexPolyomino N // ∀ x ∈ (polyominoComposition P).blocks, Even x}

/-- Mirror equivalence restricted to `AllEvenRowConvex N`. -/
@[nolint defsWithUnderscore]
def allEvenRowMirrorSetoid (N : ℕ) : Setoid (AllEvenRowConvex N) :=
  Setoid.comap Subtype.val (mirrorEquivSetoid N)

/-- Computable `Fintype` instance on the mirror quotient of `AllEvenRowConvex N`. -/
@[nolint defsWithUnderscore]
instance instFintypeQuotientAllEvenRow (N : ℕ) :
    Fintype (Quotient (allEvenRowMirrorSetoid N)) :=
  @Quotient.fintype _ _ (allEvenRowMirrorSetoid N)
    (fun P Q ↦ inferInstanceAs (Decidable (MirrorEquiv P.1 Q.1)))

/-- At $N = 4$, there are $4$ all-even-row normalized row-convex polyominoes ($[4]$ and the three
alignments of $[2, 2]$), $2$ of which are mirror-symmetric, forming $3 \ne 4 / 2$ mirror-equivalence
classes. -/
theorem card_evenRowConvex_four_and_orbits :
    Fintype.card (AllEvenRowConvex 4) = 4 ∧
      Fintype.card (Quotient (allEvenRowMirrorSetoid 4)) = 3 := by
  have heven_comp :
      ∀ c : Composition 4, (∀ x ∈ c.blocks, Even x) ↔ c.blocks = [4] ∨ c.blocks = [2, 2] := by
    intro c
    refine ⟨fun hall ↦ ?_, ?_⟩
    · rcases hbl : c.blocks with _ | ⟨a, rest⟩
      · have hs := c.blocks_sum; rw [hbl] at hs; simp at hs
      · obtain ⟨k, rfl⟩ := hall a (hbl ▸ List.mem_cons_self)
        have ha1 := c.blocks_pos (hbl ▸ List.mem_cons_self)
        have hs := c.blocks_sum; rw [hbl] at hs
        rcases rest with _ | ⟨b, tail⟩
        · simp only [List.sum_singleton] at hs
          left; have hk : k = 2 := by omega
          subst hk; rfl
        · obtain ⟨m, rfl⟩ := hall b (hbl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hb1 := c.blocks_pos (hbl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rcases tail with _ | ⟨d, _⟩
          · simp only [List.sum_cons, List.sum_nil] at hs
            right; congr <;> omega
          · exfalso
            have hd1 := c.blocks_pos
              (hbl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            simp only [List.sum_cons] at hs; omega
    · rintro (h | h) x hx <;> rw [h] at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨2, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨1, rfl⟩
  let c4 : Composition 4 := ⟨[4], by simp, by simp⟩
  let c22 : Composition 4 := ⟨[2, 2], by simp, by simp⟩
  have hc_ne : c4 ≠ c22 := fun h ↦ by have := congrArg Composition.blocks h; simp [c4, c22] at this
  have htot : Fintype.card (AllEvenRowConvex 4) = 4 := by
    have hpart :
        (Finset.univ : Finset (AllEvenRowConvex 4)).map ⟨Subtype.val, Subtype.val_injective⟩ =
          (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦ polyominoComposition P = c4) ∪
            (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦ polyominoComposition P = c22) := by
      ext P
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_union, Finset.mem_filter]
      have hex : (∃ a : AllEvenRowConvex 4, a.1 = P) ↔
          ∀ x ∈ (polyominoComposition P).blocks, Even x :=
        ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hP ↦ ⟨⟨P, hP⟩, rfl⟩⟩
      rw [hex, heven_comp (polyominoComposition P)]
      exact ⟨by rintro (h | h); exacts [Or.inl (Composition.ext h), Or.inr (Composition.ext h)],
        by rintro (h | h); exacts [Or.inl (congrArg Composition.blocks h),
          Or.inr (congrArg Composition.blocks h)]⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦ polyominoComposition P = c4)
        (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦ polyominoComposition P = c22) :=
      Finset.disjoint_left.mpr fun P h1 h2 ↦
        hc_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hc4 : (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦
        polyominoComposition P = c4).card = 1 := by
      rw [← Fintype.card_subtype, card_composition_fiber (by omega) c4, compShiftProd_def]
      change listShiftProd [4] = 1; simp
    have hc22 : (Finset.univ.filter fun P : RowConvexPolyomino 4 ↦
        polyominoComposition P = c22).card = 3 := by
      rw [← Fintype.card_subtype, card_composition_fiber (by omega) c22, compShiftProd_def]
      change listShiftProd [2, 2] = 3; simp
    have hmap := congrArg Finset.card hpart
    rw [Finset.card_map, Finset.card_univ, Finset.card_union_of_disjoint hdisj, hc4, hc22] at hmap
    exact hmap
  refine ⟨htot, ?_⟩
  let τ : AllEvenRowConvex 4 → AllEvenRowConvex 4 := fun P ↦
    ⟨reflectXRowConvex P.1, by rw [polyominoComposition_reflectXRowConvex]; exact P.2⟩
  have hτ : Function.Involutive τ := fun P ↦
    Subtype.ext (reflectXRowConvex_reflectXRowConvex P.1)
  have hburn := two_mul_card_quotient_of_involutive hτ (allEvenRowMirrorSetoid 4)
    (fun P Q ↦ by
      change MirrorEquiv P.1 Q.1 ↔ P = Q ∨ τ P = Q
      simp only [mirrorEquiv_iff, Subtype.ext_iff, τ])
  have hfix : Fintype.card {P : AllEvenRowConvex 4 // τ P = P} = 2 := by
    have hpar4 : HasSameRowParity c4 := by
      rw [hasSameRowParity_iff]; intro x hx y hy
      simp only [c4, List.mem_singleton] at hx hy; subst hx hy; rfl
    have hpar22 : HasSameRowParity c22 := by
      rw [hasSameRowParity_iff]; intro x hx y hy
      simp only [c22, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
    let u4 := existsUnique_mirrorSymmetric_of_hasSameRowParity (by omega) hpar4
    let u22 := existsUnique_mirrorSymmetric_of_hasSameRowParity (by omega) hpar22
    let p4 : {P : AllEvenRowConvex 4 // τ P = P} :=
      ⟨⟨u4.choose, (heven_comp _).mpr (Or.inl (congrArg Composition.blocks u4.choose_spec.1.1))⟩,
       Subtype.ext u4.choose_spec.1.2⟩
    let p22 : {P : AllEvenRowConvex 4 // τ P = P} :=
      ⟨⟨u22.choose, (heven_comp _).mpr (Or.inr (congrArg Composition.blocks u22.choose_spec.1.1))⟩,
       Subtype.ext u22.choose_spec.1.2⟩
    have huniv : (Finset.univ : Finset {P : AllEvenRowConvex 4 // τ P = P}) = {p4, p22} := by
      ext ⟨⟨P, hPeven⟩, hPfix⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsym : IsMirrorSymmetric P := congrArg Subtype.val hPfix
      rcases (heven_comp (polyominoComposition P)).mp hPeven with h4 | h22
      · left; apply Subtype.ext; apply Subtype.ext
        exact u4.choose_spec.2 P ⟨Composition.ext h4, hsym⟩
      · right; apply Subtype.ext; apply Subtype.ext
        exact u22.choose_spec.2 P ⟨Composition.ext h22, hsym⟩
    have hne : p4 ≠ p22 := fun h ↦ by
      have hp : u4.choose = u22.choose := congrArg (fun q ↦ q.1.1) h
      exact hc_ne (u4.choose_spec.1.1.symm.trans (hp ▸ u22.choose_spec.1.1))
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  rw [htot, hfix] at hburn; omega

end EvenRowCounterexamples

end Papers.arxiv_2605_03203
