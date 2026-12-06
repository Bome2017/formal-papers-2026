module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2605_03203.Normalization
public import Papers.arxiv_2605_03203.TransferSeries

/-!
# Row Shifts, Geometric Row-Stacking Bijection, and Polyomino Generating Function

This module formalizes two-row, three-row, and $r$-row horizontal shift configurations (Definitions
3.2–3.4), row permutations (Definition 3.5), the explicit bijection between normalized row-convex
polyominoes of area $N \ge 1$ (`RowConvexPolyomino N`) and ordered compositions equipped with valid
consecutive row offsets, the bridge `rowConvexCount N = compWeightSum N` (Section 6.1), and the
exact rational generating function, recurrence, and Table 1 counts directly for `rowConvexCount N`
(Theorem 6.1) from Vincenzo M. Scarrica, *A Partition-Based Generating Function
for Row-Convex Polyominoes* (`arXiv:2605.03203v1`, `main.tex`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.twoRowShifts`, `Papers.arxiv_2605_03203.card_twoRowShifts`,
  `Papers.arxiv_2605_03203.threeRowShifts`, `Papers.arxiv_2605_03203.card_threeRowShifts`:
  admissible two-row and three-row horizontal shift sets and their cardinalities $L_1 + L_2 - 1$
  and $(L_1 + L_2 - 1)(L_2 + L_3 - 1)$.
- `Papers.arxiv_2605_03203.AdmissibleListShifts`,
  `Papers.arxiv_2605_03203.card_admissibleListShifts`,
  `Papers.arxiv_2605_03203.AdmissibleRowShifts`, `Papers.arxiv_2605_03203.stackRows`,
  `Papers.arxiv_2605_03203.rowConvexEquivSigmaShifts`: explicit geometric row-stacking bijection
  between `RowConvexPolyomino N` and `(c : Composition N) × AdmissibleRowShifts c`.
- `Papers.arxiv_2605_03203.rowConvexCount_eq_compWeightSum`: exact equality
  $S_{\mathrm{row}}(N) = \sum_{c \in \mathrm{Composition}(N)} \prod_{i=1}^{\ell(c)-1}
  (c_i + c_{i+1} - 1)$ for all $N \ge 1$.
- `Papers.arxiv_2605_03203.permuteComposition`,
  `Papers.arxiv_2605_03203.ofComposition_permuteComposition`: permutation of polyomino row
  lengths preserving total area and underlying integer partition.
- `Papers.arxiv_2605_03203.rowConvexGenFun`,
  `Papers.arxiv_2605_03203.rowConvexGenFun_eq_mul_inv`,
  `Papers.arxiv_2605_03203.rowConvexCount_recurrence`,
  `Papers.arxiv_2605_03203.rowConvexCount_one` through
  `rowConvexCount_twelve`: Theorem 6.1 and Table 1 directly on `rowConvexCount`.

## Source correspondence

- `main.tex`:
  - Section 3, Definitions 3.2–3.5 (lines 336–444): `twoRowShifts`, `card_twoRowShifts`,
    `threeRowShifts`, `card_threeRowShifts`, `AdmissibleListShifts`, `card_admissibleListShifts`,
    `permuteComposition`, `fig8_row_permutation_shift_counts`.
  - Section 4, Theorem 4.1 proof steps (1) & (3) (lines 478–489) and Section 6.1 (lines 548–558):
    `rowConvexEquivSigmaShifts`, `rowConvexCount_eq_compWeightSum`.
  - Section 6.3, Theorem 6.1 (lines 621–627) and Table 1 (lines 637–658): `rowConvexGenFun`,
    `rowConvexGenFun_eq_compGenFun`, `rowConvexGenFun_eq_mul_inv`, `rowConvexCount_recurrence`,
    `rowConvexCount_one` through `rowConvexCount_twelve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03203

open Combinatorics.Grid

/-! ### Two-Row and Three-Row Horizontal Shifts (Definitions 3.2 and 3.3) -/

section RowShifts

/-- Horizontal row of length $L$ at vertical coordinate $y$ starting at column $s$:
$[s, s + L) \times \{y\}$. -/
@[nolint defsWithUnderscore]
def horizRow (s : ℤ) (L : ℕ) (y : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Ico s (s + (L : ℤ))).map ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩

lemma horizRow_def (s : ℤ) (L : ℕ) (y : ℤ) :
    horizRow s L y =
      (Finset.Ico s (s + (L : ℤ))).map ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by rfl

@[simp, grind =] lemma mem_horizRow {s : ℤ} {L : ℕ} {y : ℤ} {c : ℤ × ℤ} :
    c ∈ horizRow s L y ↔ c.2 = y ∧ s ≤ c.1 ∧ c.1 < s + (L : ℤ) := by
  rcases c with ⟨x, y'⟩
  rw [horizRow_def, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ha
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨hy, h1, h2⟩
    dsimp at hy h1 h2
    subst hy
    exact ⟨x, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩

@[simp, grind =] lemma card_horizRow (s : ℤ) (L : ℕ) (y : ℤ) :
    (horizRow s L y).card = L := by
  rw [horizRow_def, Finset.card_map, Int.card_Ico]
  omega

/-- The `Finset` of integer offsets $s \in [1 - L_2,\, L_1 - 1]$ for which a top row of length $L_2$
at $(s, 1)$ shares a vertical side with a fixed bottom row of length $L_1$ at $(0, 0)$. -/
@[nolint defsWithUnderscore]
def twoRowShifts (L₁ L₂ : ℕ) : Finset ℤ :=
  Finset.Icc (1 - (L₂ : ℤ)) ((L₁ : ℤ) - 1)

lemma twoRowShifts_def (L₁ L₂ : ℕ) :
    twoRowShifts L₁ L₂ = Finset.Icc (1 - (L₂ : ℤ)) ((L₁ : ℤ) - 1) := by rfl

@[simp, grind =] lemma mem_twoRowShifts {L₁ L₂ : ℕ} {s : ℤ} :
    s ∈ twoRowShifts L₁ L₂ ↔ 1 - (L₂ : ℤ) ≤ s ∧ s ≤ (L₁ : ℤ) - 1 := by
  rw [twoRowShifts_def, Finset.mem_Icc]

/-- Geometric characterization of `twoRowShifts`: for $L_1, L_2 \ge 1$, $s \in \mathrm{twoRowShifts}
\,L_1\,L_2$ if and only if some cell of `horizRow 0 L₁ 0` is grid-adjacent to some cell of
`horizRow s L₂ 1`. -/
theorem mem_twoRowShifts_iff_adj {L₁ L₂ : ℕ} (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (s : ℤ) :
    s ∈ twoRowShifts L₁ L₂ ↔
      ∃ u ∈ horizRow 0 L₁ 0, ∃ v ∈ horizRow s L₂ 1, gridGraphZ2.Adj u v := by
  rw [mem_twoRowShifts]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(max 0 s, 0), ?_, (max 0 s, 1), ?_, ?_⟩
    · rw [mem_horizRow]; exact ⟨rfl, le_max_left 0 s, by dsimp; omega⟩
    · rw [mem_horizRow]; exact ⟨rfl, le_max_right 0 s, by dsimp; omega⟩
    · rw [gridGraphZ2_adj]; omega
  · rintro ⟨⟨x₁, y₁⟩, hu, ⟨x₂, y₂⟩, hv, hadj⟩
    rw [mem_horizRow] at hu hv; rw [gridGraphZ2_adj_iff] at hadj; dsimp at hu hv; omega

/-- For $L_1, L_2 \ge 1$, the number of admissible horizontal shifts of a row of length $L_2$ over
a row of length $L_1$ is $L_1 + L_2 - 1$. -/
theorem card_twoRowShifts {L₁ L₂ : ℕ} (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    (twoRowShifts L₁ L₂).card = L₁ + L₂ - 1 := by
  rw [twoRowShifts_def, Int.card_Icc]; omega

/-- Admissible shift count for row lengths $L_1 = 4$ and $L_2 = 3$: $(4 + 3 - 1) = 6$. -/
theorem card_twoRowShifts_four_three : (twoRowShifts 4 3).card = 6 :=
  card_twoRowShifts (by omega) (by omega)

/-- The `Finset` of pairs of horizontal offsets $(s_2, s_3) \in \mathbb{Z}^2$ for three stacked rows
of lengths $L_1, L_2, L_3$ with $R_1$ fixed at $(0, 0)$, $R_2$ at $(s_2, 1)$ touching $R_1$, and
$R_3$ at $(s_3, 2)$ touching the effective base $R_1 \cup R_2$. -/
@[nolint defsWithUnderscore]
def threeRowShifts (L₁ L₂ L₃ : ℕ) : Finset (ℤ × ℤ) :=
  (twoRowShifts L₁ L₂).biUnion fun s₂ ↦
    (twoRowShifts L₂ L₃).map ⟨fun d ↦ (s₂, s₂ + d), fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).2⟩

lemma threeRowShifts_def (L₁ L₂ L₃ : ℕ) :
    threeRowShifts L₁ L₂ L₃ =
      (twoRowShifts L₁ L₂).biUnion fun s₂ ↦
        (twoRowShifts L₂ L₃).map
          ⟨fun d ↦ (s₂, s₂ + d), fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).2⟩ := by rfl

/-- Geometric characterization of `threeRowShifts`: $(s_2, s_3) \in \mathrm{threeRowShifts}\,L_1\,
L_2\,L_3$ if and only if $R_2 = \mathrm{horizRow}\,s_2\,L_2\,1$ touches $R_1 =
\mathrm{horizRow}\,0\,L_1\,0$ and $R_3 = \mathrm{horizRow}\,s_3\,L_3\,2$ touches $R_1 \cup R_2$. -/
theorem mem_threeRowShifts_iff_adj {L₁ L₂ L₃ : ℕ} (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃)
    (s₂ s₃ : ℤ) :
    (s₂, s₃) ∈ threeRowShifts L₁ L₂ L₃ ↔
      (∃ u ∈ horizRow 0 L₁ 0, ∃ v ∈ horizRow s₂ L₂ 1, gridGraphZ2.Adj u v) ∧
        (∃ u ∈ horizRow 0 L₁ 0 ∪ horizRow s₂ L₂ 1,
          ∃ w ∈ horizRow s₃ L₃ 2, gridGraphZ2.Adj u w) := by
  rw [threeRowShifts_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨s₂', hs₂, hmap⟩
    rw [Finset.mem_map] at hmap
    obtain ⟨d, hd, hpair⟩ := hmap; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨(mem_twoRowShifts_iff_adj h₁ h₂ s₂').mp hs₂, ?_⟩
    obtain ⟨u₀, hu₀, w₀, hw₀, hadj⟩ := (mem_twoRowShifts_iff_adj h₂ h₃ d).mp hd
    rw [mem_horizRow] at hu₀ hw₀
    refine ⟨(u₀.1 + s₂', 1), Finset.mem_union_right _ ?_, (w₀.1 + s₂', 2), ?_, ?_⟩
    · rw [mem_horizRow]; exact ⟨rfl, by omega, by omega⟩
    · rw [mem_horizRow]; exact ⟨rfl, by omega, by omega⟩
    · rw [gridGraphZ2_adj] at hadj ⊢; have hy : u₀.2 = 0 ∧ w₀.2 = 1 := ⟨hu₀.1, hw₀.1⟩; omega
  · rintro ⟨h12, u, hu, w, hw, hadj⟩
    refine ⟨s₂, (mem_twoRowShifts_iff_adj h₁ h₂ s₂).mpr h12, Finset.mem_map.mpr ?_⟩
    refine ⟨s₃ - s₂, (mem_twoRowShifts_iff_adj h₂ h₃ (s₃ - s₂)).mpr ?_,
      Prod.ext rfl (add_sub_cancel s₂ s₃)⟩
    rw [mem_horizRow] at hw; rw [gridGraphZ2_adj] at hadj
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rw [mem_horizRow] at hu1; omega
    · rw [mem_horizRow] at hu2
      refine ⟨(u.1 - s₂, 0), ?_, (w.1 - s₂, 1), ?_, ?_⟩
      · rw [mem_horizRow]; exact ⟨rfl, by omega, by omega⟩
      · rw [mem_horizRow]; exact ⟨rfl, by omega, by omega⟩
      · rw [gridGraphZ2_adj]; omega

/-- For $L_1, L_2, L_3 \ge 1$, the number of admissible three-row shifts is
$(L_1 + L_2 - 1)(L_2 + L_3 - 1)$. -/
theorem card_threeRowShifts {L₁ L₂ L₃ : ℕ} (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃) :
    (threeRowShifts L₁ L₂ L₃).card = (L₁ + L₂ - 1) * (L₂ + L₃ - 1) := by
  rw [threeRowShifts_def, Finset.card_biUnion]
  · simp_rw [Finset.card_map, card_twoRowShifts h₂ h₃, Finset.sum_const,
      card_twoRowShifts h₁ h₂, smul_eq_mul]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ hab ?_
    rw [Finset.mem_map] at hpa hpb
    obtain ⟨_, _, ea⟩ := hpa; obtain ⟨_, _, eb⟩ := hpb
    exact (Prod.mk.inj (ea.trans eb.symm)).1

/-- Admissible three-row shift count for $L_1 = 4, L_2 = 3, L_3 = 2$: $6 \cdot 4 = 24$. -/
theorem card_threeRowShifts_four_three_two : (threeRowShifts 4 3 2).card = 24 :=
  card_threeRowShifts (by omega) (by omega) (by omega)

end RowShifts

/-! ### Admissible $r$-Row Shift Sequences and Counting -/

section AdmissibleShifts

/-- Predicate asserting that $s : \mathrm{Fin}\,L.\mathrm{length} \to \mathbb{Z}$ is a normalized
admissible horizontal shift vector for row lengths $L = [L_0, \dots, L_{r-1}]$: row $0$ starts at
$0$, and consecutive rows $i$ and $i+1$ overlap horizontally
($s_{i+1} - s_i \in [1 - L_{i+1}, L_i - 1]$). -/
@[nolint defsWithUnderscore]
def IsAdmissibleListShift (L : List ℕ) (s : Fin L.length → ℤ) : Prop :=
  (∀ i : Fin L.length, i.1 = 0 → s i = 0) ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length),
      s ⟨i + 1, hi⟩ - s ⟨i, Nat.lt_of_succ_lt hi⟩ ∈
        twoRowShifts (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)

lemma isAdmissibleListShift_def (L : List ℕ) (s : Fin L.length → ℤ) :
    IsAdmissibleListShift L s =
      ((∀ i : Fin L.length, i.1 = 0 → s i = 0) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          s ⟨i + 1, hi⟩ - s ⟨i, Nat.lt_of_succ_lt hi⟩ ∈
            twoRowShifts (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)) := by rfl

@[simp, grind =] lemma isAdmissibleListShift_iff {L : List ℕ} {s : Fin L.length → ℤ} :
    IsAdmissibleListShift L s ↔
      (∀ i : Fin L.length, i.1 = 0 → s i = 0) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          s ⟨i + 1, hi⟩ - s ⟨i, Nat.lt_of_succ_lt hi⟩ ∈
            twoRowShifts (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi) := by rfl

/-- Subtype of admissible normalized row-shift vectors for a row-length list `L`. -/
@[nolint defsWithUnderscore]
abbrev AdmissibleListShifts (L : List ℕ) : Type :=
  {s : Fin L.length → ℤ // IsAdmissibleListShift L s}

/-- Equivalence showing that a single row has a unique normalized shift configuration (`0`). -/
@[nolint defsWithUnderscore]
def admissibleListShiftsSingletonEquiv (a : ℕ) : AdmissibleListShifts [a] ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ 0, isAdmissibleListShift_iff.mpr ⟨fun _ _ ↦ rfl, fun i hi ↦ by simp at hi⟩⟩
  left_inv s := by
    apply Subtype.ext; ext ⟨i, hi⟩
    have hi0 : i = 0 := by simp at hi; omega
    exact ((isAdmissibleListShift_iff.mp s.2).1 ⟨i, hi⟩ hi0).symm
  right_inv _ := rfl

/-- Recursive decomposition of admissible normalized row shifts on `a :: b :: t` into the first
relative shift `d ∈ twoRowShifts a b` and normalized row shifts on `b :: t`. -/
@[nolint defsWithUnderscore]
def admissibleListShiftsConsEquiv (a b : ℕ) (t : List ℕ) :
    AdmissibleListShifts (a :: b :: t) ≃
      {d : ℤ // d ∈ twoRowShifts a b} × AdmissibleListShifts (b :: t) where
  toFun s :=
    ⟨⟨s.1 ⟨1, by simp⟩, by
      have h0 : s.1 ⟨0, by simp⟩ = 0 := (isAdmissibleListShift_iff.mp s.2).1 ⟨0, by simp⟩ rfl
      have h1 := (isAdmissibleListShift_iff.mp s.2).2 0 (by simp)
      rwa [h0, sub_zero] at h1⟩,
     ⟨fun j ↦ s.1 j.succ - s.1 ⟨1, by simp⟩,
      isAdmissibleListShift_iff.mpr ⟨fun j hj ↦ by
        have hj1 : j.succ = ⟨1, by simp⟩ := Fin.ext (by simp [hj])
        rw [hj1, sub_self],
       fun i hi ↦ by
        have hi2 : i + 2 < (a :: b :: t).length := by simp only [List.length_cons] at hi ⊢; omega
        have hi1 : i + 1 < (a :: b :: t).length := Nat.lt_of_succ_lt hi2
        have hstep := (isAdmissibleListShift_iff.mp s.2).2 (i + 1) hi2
        have hsub : (s.1 ⟨i + 2, hi2⟩ - s.1 ⟨1, by simp⟩) -
            (s.1 ⟨i + 1, hi1⟩ - s.1 ⟨1, by simp⟩) =
            s.1 ⟨i + 2, hi2⟩ - s.1 ⟨i + 1, hi1⟩ := by ring
        dsimp only [Fin.succ]; rwa [hsub]⟩⟩⟩
  invFun p :=
    ⟨Fin.cons 0 (fun j ↦ p.1.1 + p.2.1 j),
     isAdmissibleListShift_iff.mpr ⟨fun i hi ↦ by
        have hi0 : i = 0 := Fin.ext hi; subst hi0; rfl,
       fun i hi ↦ by
        rcases i with _ | k
        · have h0 : p.2.1 ⟨0, by simp⟩ = 0 :=
            (isAdmissibleListShift_iff.mp p.2.2).1 ⟨0, by simp⟩ rfl
          change (p.1.1 + p.2.1 ⟨0, by simp⟩) - 0 ∈ twoRowShifts a b
          rw [h0, add_zero, sub_zero]; exact p.1.2
        · have hk : k + 1 < (b :: t).length := by simp only [List.length_cons] at hi ⊢; omega
          have hstep := (isAdmissibleListShift_iff.mp p.2.2).2 k hk
          change (p.1.1 + p.2.1 ⟨k + 1, hk⟩) - (p.1.1 + p.2.1 ⟨k, Nat.lt_of_succ_lt hk⟩) ∈ _
          rwa [add_sub_add_left_eq_sub]⟩⟩
  left_inv s := by
    apply Subtype.ext; ext ⟨i, hi⟩
    rcases i with _ | k
    · symm; exact (isAdmissibleListShift_iff.mp s.2).1 ⟨0, hi⟩ rfl
    · change s.1 ⟨1, by simp⟩ + (s.1 ⟨k + 1, hi⟩ - s.1 ⟨1, by simp⟩) = s.1 ⟨k + 1, hi⟩; ring
  right_inv p := by
    rcases p with ⟨⟨d, hd⟩, ⟨s', hs'⟩⟩
    have h0 : s' ⟨0, by simp⟩ = 0 := (isAdmissibleListShift_iff.mp hs').1 ⟨0, by simp⟩ rfl
    ext
    · change d + s' ⟨0, by simp⟩ = d; rw [h0, add_zero]
    · rename_i j
      change (d + s' j) - (d + s' ⟨0, by simp⟩) = s' j
      rw [h0, add_zero, add_sub_cancel_left]

/-- `Fintype` instance on `AdmissibleListShifts L` for every list `L : List ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable instance instFintypeAdmissibleListShifts :
    ∀ L : List ℕ, Fintype (AdmissibleListShifts L)
  | [] =>
    Fintype.ofEquiv (Fin 0 → ℤ)
      { toFun := fun s ↦
          ⟨s, isAdmissibleListShift_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun _ h ↦ by simp at h⟩⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  | [a] => Fintype.ofEquiv Unit (admissibleListShiftsSingletonEquiv a).symm
  | a :: b :: t =>
    let _ := instFintypeAdmissibleListShifts (b :: t)
    Fintype.ofEquiv _ (admissibleListShiftsConsEquiv a b t).symm

/-- For every nonempty list $L = [L_1, \dots, L_r]$ of positive row lengths, the number of
admissible normalized row-shift configurations equals $\prod_{i=1}^{r-1} (L_i + L_{i+1} - 1)$
(`listShiftProd L`). -/
theorem card_admissibleListShifts :
    ∀ {L : List ℕ}, L ≠ [] → (∀ x ∈ L, 1 ≤ x) →
      Fintype.card (AdmissibleListShifts L) = listShiftProd L
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, _ => by
    rw [Fintype.card_congr (admissibleListShiftsSingletonEquiv a), Fintype.card_unit,
      listShiftProd_singleton]
  | a :: b :: t, _, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have hbt : ∀ x ∈ b :: t, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    rw [Fintype.card_congr (admissibleListShiftsConsEquiv a b t), Fintype.card_prod,
      Fintype.card_coe, card_twoRowShifts ha hb, card_admissibleListShifts (by simp) hbt,
      listShiftProd_cons_cons]

/-- Admissible normalized row-shift vectors for an ordered composition `c : Composition N`. -/
@[nolint defsWithUnderscore]
abbrev AdmissibleRowShifts {N : ℕ} (c : Composition N) : Type :=
  AdmissibleListShifts c.blocks

/-- For $N \ge 1$ and `c : Composition N`, the number of admissible normalized row-shift
configurations equals `compShiftProd c`. -/
theorem card_admissibleRowShifts {N : ℕ} (hN : 1 ≤ N) (c : Composition N) :
    Fintype.card (AdmissibleRowShifts c) = compShiftProd c := by
  have hne : c.blocks ≠ [] := fun h ↦ by
    have h0 : N = 0 := (Composition.blocks_eq_nil c).mp h; omega
  rw [compShiftProd_def]
  exact card_admissibleListShifts hne fun x hx ↦ c.one_le_blocks hx

end AdmissibleShifts

/-! ### Geometric Row-Stacking Bijection (`RowConvexPolyomino N ≃ Σ c, AdmissibleRowShifts c`) -/

section StackingBijection

/-- Stack the horizontal rows of `c : Composition N` at vertical coordinates $y = 0, \dots,
\ell(c) - 1$ with horizontal starting columns $s : \mathrm{Fin}\,c.\mathrm{length} \to
\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
def stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin c.length)).biUnion fun i ↦
    horizRow (s i) (c.blocksFun i) (i.1 : ℤ)

lemma stackRows_def {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) :
    stackRows c s =
      (Finset.univ : Finset (Fin c.length)).biUnion fun i ↦
        horizRow (s i) (c.blocksFun i) (i.1 : ℤ) := by rfl

@[simp, grind =] lemma mem_stackRows {N : ℕ} {c : Composition N} {s : Fin c.length → ℤ}
    {u : ℤ × ℤ} :
    u ∈ stackRows c s ↔
      ∃ i : Fin c.length, u.2 = (i.1 : ℤ) ∧ s i ≤ u.1 ∧ u.1 < s i + (c.blocksFun i : ℤ) := by
  simp only [stackRows_def, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_horizRow]

lemma rowFst_stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) (i : Fin c.length) :
    rowFst (stackRows c s) (i.1 : ℤ) = Finset.Ico (s i) (s i + (c.blocksFun i : ℤ)) := by
  ext x
  simp only [mem_rowFst, mem_stackRows, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hji : j = i := Fin.ext (Int.ofNat.inj hj.symm)
    subst hji; exact ⟨h1, h2⟩
  · exact fun ⟨h1, h2⟩ ↦ ⟨i, rfl, h1, h2⟩

lemma card_stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) :
    (stackRows c s).card = N := by
  rw [stackRows_def, Finset.card_biUnion]
  · simp_rw [card_horizRow]; exact c.sum_blocksFun
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun u hui huj ↦ hij ?_
    rw [mem_horizRow] at hui huj
    exact Fin.ext (Int.ofNat.inj (hui.1.symm.trans huj.1))

lemma isRowConvex_stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) :
    IsRowConvex (stackRows c s) := by
  rw [isRowConvex_iff]
  intro x₁ x₂ x y h₁ h₂ hx₁ hx₂
  rw [mem_stackRows] at h₁ h₂ ⊢
  obtain ⟨i, rfl, h1lo, _⟩ := h₁
  obtain ⟨j, hj, _, h2hi⟩ := h₂
  have hji : j = i := Fin.ext (Int.ofNat.inj hj.symm)
  cases hji
  exact ⟨i, rfl, by omega, by omega⟩

lemma isNormalized_stackRows {N : ℕ} (hN : 1 ≤ N) (c : Composition N) (s : AdmissibleRowShifts c) :
    IsNormalized (stackRows c s.1) := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  let i₀ : Fin c.length := ⟨0, hlen⟩
  have hs0 : s.1 i₀ = 0 := (isAdmissibleListShift_iff.mp s.2).1 i₀ rfl
  have hb0 : 1 ≤ c.blocksFun i₀ := c.one_le_blocksFun i₀
  rw [isNormalized_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stackRows]
    exact ⟨i₀, rfl, by simp [hs0], by dsimp; rw [hs0]; omega⟩
  · intro u hu
    obtain ⟨i, hy, _⟩ := mem_stackRows.mp hu
    omega
  · intro x hx
    obtain ⟨i, hi, hlo, _⟩ := mem_stackRows.mp hx
    have hii₀ : i = i₀ := Fin.ext (by dsimp [i₀]; dsimp at hi; omega)
    subst hii₀
    rwa [hs0] at hlo

lemma isPolyomino_stackRows {N : ℕ} (hN : 1 ≤ N) (c : Composition N) (s : AdmissibleRowShifts c) :
    IsPolyomino (stackRows c s.1) := by
  have hlen : 0 < c.length := c.length_pos_iff.mpr hN
  let i₀ : Fin c.length := ⟨0, hlen⟩
  have hb0 : 1 ≤ c.blocksFun i₀ := c.one_le_blocksFun i₀
  refine isPolyomino_of_row_stack (isRowConvex_stackRows c s.1) (ymin := 0)
    (ymax := (c.length : ℤ) - 1) ?_ ⟨s.1 i₀, ?_⟩ ?_
  · intro u hu
    obtain ⟨i, hy, _⟩ := mem_stackRows.mp hu
    exact ⟨by omega, by have := i.2; omega⟩
  · rw [mem_stackRows]
    exact ⟨i₀, rfl, le_rfl, by dsimp; omega⟩
  · intro y hy
    obtain ⟨hy0, hymax⟩ := Finset.mem_Ico.mp hy
    let k := y.toNat
    have hk_eq : (k : ℤ) = y := Int.toNat_of_nonneg hy0
    have hk1 : k + 1 < c.length := by omega
    have hshift := (isAdmissibleListShift_iff.mp s.2).2 k hk1
    rw [mem_twoRowShifts] at hshift
    have hblo : 1 ≤ c.blocksFun ⟨k, Nat.lt_of_succ_lt hk1⟩ :=
      c.one_le_blocksFun ⟨k, Nat.lt_of_succ_lt hk1⟩
    have hbhi : 1 ≤ c.blocksFun ⟨k + 1, hk1⟩ := c.one_le_blocksFun ⟨k + 1, hk1⟩
    have hg_lo : c.blocksFun ⟨k, Nat.lt_of_succ_lt hk1⟩ =
        c.blocks[k]'(Nat.lt_of_succ_lt hk1) := rfl
    have hg_hi : c.blocksFun ⟨k + 1, hk1⟩ = c.blocks[k + 1]'hk1 := rfl
    refine ⟨max (s.1 ⟨k, Nat.lt_of_succ_lt hk1⟩) (s.1 ⟨k + 1, hk1⟩), ?_, ?_⟩
    · rw [mem_stackRows]
      exact ⟨⟨k, Nat.lt_of_succ_lt hk1⟩, hk_eq.symm, le_max_left _ _,
        by dsimp; rw [hg_lo]; omega⟩
    · rw [mem_stackRows]
      exact ⟨⟨k + 1, hk1⟩, by dsimp; omega, le_max_right _ _,
        by dsimp; rw [hg_hi]; omega⟩

private lemma min_projY_eq_zero_of_isNormalized {P : Finset (ℤ × ℤ)} (hnorm : IsNormalized P) :
    (projY P).min' (hnorm.nonempty.image Prod.snd) = 0 := by
  apply le_antisymm
  · exact Finset.min'_le _ 0 (Finset.mem_image_of_mem Prod.snd hnorm.zero_mem)
  · obtain ⟨x, hx⟩ := mem_projY.mp (Finset.min'_mem (projY P) (hnorm.nonempty.image Prod.snd))
    exact hnorm.snd_nonneg hx

/-- Number of occupied horizontal rows of $P$: $(\pi_Y(P)).\mathrm{card}$. -/
@[nolint defsWithUnderscore]
def polyominoHeight (P : Finset (ℤ × ℤ)) : ℕ := (projY P).card

lemma polyominoHeight_def (P : Finset (ℤ × ℤ)) : polyominoHeight P = (projY P).card := by rfl

private lemma projY_eq_Ico_polyominoHeight {P : Finset (ℤ × ℤ)} (hpoly : IsPolyomino P)
    (hnorm : IsNormalized P) :
    projY P = Finset.Ico 0 (polyominoHeight P : ℤ) := by
  have hIcc := projY_eq_Icc hpoly
  rw [min_projY_eq_zero_of_isNormalized hnorm] at hIcc
  set M := (projY P).max' (hpoly.nonempty.image Prod.snd)
  have hM0 : 0 ≤ M := Finset.le_max' _ 0 (Finset.mem_image_of_mem Prod.snd hnorm.zero_mem)
  have hcard : (projY P).card = (M + 1).toNat := by
    have hc := (congrArg Finset.card hIcc).trans (Int.card_Icc 0 M)
    omega
  rw [polyominoHeight_def, hcard, hIcc]
  ext y; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Ordered composition of $N$ induced by the bottom-to-top horizontal row cardinalities of a
normalized row-convex polyomino `P : RowConvexPolyomino N`. -/
@[nolint defsWithUnderscore]
def polyominoComposition {N : ℕ} (P : RowConvexPolyomino N) : Composition N where
  blocks := List.ofFn fun i : Fin (polyominoHeight P.1) ↦ (rowFst P.1 (i.1 : ℤ)).card
  blocks_pos {b} hb := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    have hiY : (i.1 : ℤ) ∈ projY P.1 := by
      rw [projY_eq_Ico_polyominoHeight P.2.1.isPolyomino P.2.2.2]
      exact Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast i.2⟩
    exact Finset.card_pos.mpr (rowFst_nonempty_iff.mpr hiY)
  blocks_sum := by
    rw [List.sum_ofFn]
    simp_rw [card_rowFst]
    have hpart : P.1 = (projY P.1).biUnion fun y ↦ P.1.filter (·.2 = y) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hu ↦ ⟨u.2, Finset.mem_image_of_mem Prod.snd hu, hu, rfl⟩,
        fun ⟨_, _, hu, _⟩ ↦ hu⟩
    have hdisj : ((projY P.1 : Set ℤ)).PairwiseDisjoint fun y ↦ P.1.filter (·.2 = y) := by
      intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    have hcard := P.2.2.1
    rw [hpart, Finset.card_biUnion hdisj,
      projY_eq_Ico_polyominoHeight P.2.1.isPolyomino P.2.2.2] at hcard
    refine Eq.trans ?_ hcard
    exact Finset.sum_bij (fun (i : Fin (polyominoHeight P.1)) _ ↦ (i.1 : ℤ))
      (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
      (fun y hy ↦ ⟨⟨y.toNat, by obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hy; omega⟩,
        Finset.mem_univ _, Int.toNat_of_nonneg (Finset.mem_Ico.mp hy).1⟩)
      (fun _ _ ↦ rfl)

@[simp, grind =] lemma polyominoComposition_length {N : ℕ} (P : RowConvexPolyomino N) :
    (polyominoComposition P).length = polyominoHeight P.1 := by
  simp [polyominoComposition, Composition.length]

@[simp, grind =] lemma polyominoComposition_blocksFun {N : ℕ} (P : RowConvexPolyomino N)
    (i : Fin (polyominoComposition P).length) :
    (polyominoComposition P).blocksFun i = (rowFst P.1 (i.1 : ℤ)).card := by
  rw [Composition.blocksFun, List.get_eq_getElem]
  simp [polyominoComposition]

private lemma rowFst_nonempty_of_lt {N : ℕ} (P : RowConvexPolyomino N)
    {k : ℕ} (hk : k < (polyominoComposition P).length) :
    (rowFst P.1 (k : ℤ)).Nonempty := by
  rw [polyominoComposition_length] at hk
  rw [rowFst_nonempty_iff, projY_eq_Ico_polyominoHeight P.2.1.isPolyomino P.2.2.2]
  exact Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast hk⟩

/-- Left-endpoint horizontal shift vector of the rows of `P : RowConvexPolyomino N`. -/
@[nolint defsWithUnderscore]
def polyominoOffsets {N : ℕ} (P : RowConvexPolyomino N) :
    AdmissibleRowShifts (polyominoComposition P) :=
  ⟨fun i ↦ (rowFst P.1 (i.1 : ℤ)).min' (rowFst_nonempty_of_lt P i.2),
   isAdmissibleListShift_iff.mpr ⟨fun i hi ↦ by
      have hne := rowFst_nonempty_of_lt P i.2
      have hi_z : (i.1 : ℤ) = 0 := by exact_mod_cast hi
      apply le_antisymm
      · exact Finset.min'_le _ 0 (mem_rowFst.mpr (hi_z.symm ▸ P.2.2.2.zero_mem))
      · set xmin := (rowFst P.1 (i.1 : ℤ)).min' hne
        have hm : (xmin, (i.1 : ℤ)) ∈ P.1 := mem_rowFst.mp (Finset.min'_mem _ hne)
        rw [hi_z] at hm
        exact P.2.2.2.fst_nonneg_of_snd_zero hm,
     fun k hk ↦ by
      have hk0 : k < (polyominoComposition P).length := Nat.lt_of_succ_lt hk
      have hne0 := rowFst_nonempty_of_lt P hk0
      have hne1 := rowFst_nonempty_of_lt P hk
      have hIcc0 := P.2.1.isRowConvex.rowFst_eq_Icc hne0
      have hIcc1 := P.2.1.isRowConvex.rowFst_eq_Icc hne1
      have hc0 : (rowFst P.1 (k : ℤ)).card =
          ((rowFst P.1 (k : ℤ)).max' hne0 + 1 - (rowFst P.1 (k : ℤ)).min' hne0).toNat :=
        (congrArg Finset.card hIcc0).trans (Int.card_Icc _ _)
      have hc1 : (rowFst P.1 ((k + 1 : ℕ) : ℤ)).card =
          ((rowFst P.1 ((k + 1 : ℕ) : ℤ)).max' hne1 + 1 -
            (rowFst P.1 ((k + 1 : ℕ) : ℤ)).min' hne1).toNat :=
        (congrArg Finset.card hIcc1).trans (Int.card_Icc _ _)
      have hle0 := Finset.min'_le _ _ (Finset.max'_mem _ hne0)
      have hle1 := Finset.min'_le _ _ (Finset.max'_mem _ hne1)
      obtain ⟨x, hx0, hx1⟩ := exists_shared_col_succ P.2.1.isPolyomino
        (rowFst_nonempty_iff.mp hne0) (rowFst_nonempty_iff.mp hne1) (le_refl (k : ℤ))
        (by push_cast; omega)
      have hx0' : x ∈ Finset.Icc ((rowFst P.1 (k : ℤ)).min' hne0)
          ((rowFst P.1 (k : ℤ)).max' hne0) := by rw [← hIcc0, mem_rowFst]; exact hx0
      have hx1' : x ∈ Finset.Icc ((rowFst P.1 ((k + 1 : ℕ) : ℤ)).min' hne1)
          ((rowFst P.1 ((k + 1 : ℕ) : ℤ)).max' hne1) := by
        rw [← hIcc1, mem_rowFst]; push_cast; exact hx1
      rw [Finset.mem_Icc] at hx0' hx1'
      have hget0 : (polyominoComposition P).blocks[k]'hk0 = (rowFst P.1 (k : ℤ)).card := by
        simp [polyominoComposition]
      have hget1 : (polyominoComposition P).blocks[k + 1]'hk =
          (rowFst P.1 ((k + 1 : ℕ) : ℤ)).card := by simp [polyominoComposition]
      rw [hget0, hget1, mem_twoRowShifts]; dsimp only; omega⟩⟩

private lemma stackRows_polyominoComposition {N : ℕ} (P : RowConvexPolyomino N) :
    stackRows (polyominoComposition P) (polyominoOffsets P).1 = P.1 := by
  ext ⟨x, y⟩; rw [mem_stackRows]
  constructor
  · rintro ⟨i, rfl, hlo, hhi⟩
    have hne := rowFst_nonempty_of_lt P i.2
    have hIcc := P.2.1.isRowConvex.rowFst_eq_Icc hne
    have hc : (rowFst P.1 (i.1 : ℤ)).card =
        ((rowFst P.1 (i.1 : ℤ)).max' hne + 1 - (rowFst P.1 (i.1 : ℤ)).min' hne).toNat :=
      (congrArg Finset.card hIcc).trans (Int.card_Icc _ _)
    have hle := Finset.min'_le _ _ (Finset.max'_mem _ hne)
    rw [polyominoComposition_blocksFun] at hhi
    change (rowFst P.1 (i.1 : ℤ)).min' hne ≤ x at hlo
    change x < (rowFst P.1 (i.1 : ℤ)).min' hne + ((rowFst P.1 (i.1 : ℤ)).card : ℤ) at hhi
    rw [← mem_rowFst, hIcc, Finset.mem_Icc]; omega
  · intro hmem
    have hyY : y ∈ projY P.1 := Finset.mem_image_of_mem Prod.snd hmem
    rw [projY_eq_Ico_polyominoHeight P.2.1.isPolyomino P.2.2.2, Finset.mem_Ico] at hyY
    let i : Fin (polyominoComposition P).length :=
      ⟨y.toNat, by rw [polyominoComposition_length]; omega⟩
    have hi_eq : (i.1 : ℤ) = y := Int.toNat_of_nonneg hyY.1
    have hne := rowFst_nonempty_of_lt P i.2
    have hIcc := P.2.1.isRowConvex.rowFst_eq_Icc hne
    have hx_mem : x ∈ Finset.Icc ((rowFst P.1 (i.1 : ℤ)).min' hne)
        ((rowFst P.1 (i.1 : ℤ)).max' hne) := by rw [← hIcc, mem_rowFst, hi_eq]; exact hmem
    rw [Finset.mem_Icc] at hx_mem
    have hc : (rowFst P.1 (i.1 : ℤ)).card =
        ((rowFst P.1 (i.1 : ℤ)).max' hne + 1 - (rowFst P.1 (i.1 : ℤ)).min' hne).toNat :=
      (congrArg Finset.card hIcc).trans (Int.card_Icc _ _)
    refine ⟨i, hi_eq.symm, hx_mem.1, ?_⟩
    rw [polyominoComposition_blocksFun]
    change x < (rowFst P.1 (i.1 : ℤ)).min' hne + ((rowFst P.1 (i.1 : ℤ)).card : ℤ); omega

private lemma projY_stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) :
    projY (stackRows c s) = Finset.Ico 0 (c.length : ℤ) := by
  ext y; simp only [mem_projY, mem_stackRows, Finset.mem_Ico]
  refine ⟨fun ⟨_, i, hy, _⟩ ↦ ⟨by omega, by have := i.2; omega⟩, fun ⟨hy0, hylen⟩ ↦ ?_⟩
  let i : Fin c.length := ⟨y.toNat, by omega⟩
  have hb : 1 ≤ c.blocksFun i := c.one_le_blocksFun i
  exact ⟨s i, i, (Int.toNat_of_nonneg hy0).symm, le_rfl, by omega⟩

private lemma polyominoHeight_stackRows {N : ℕ} (c : Composition N) (s : Fin c.length → ℤ) :
    polyominoHeight (stackRows c s) = c.length := by
  rw [polyominoHeight_def, projY_stackRows, Int.card_Ico]; omega

private lemma sigma_admissibleRowShifts_ext {N : ℕ} {c₁ c₂ : Composition N}
    {s₁ : AdmissibleRowShifts c₁} {s₂ : AdmissibleRowShifts c₂} (hc : c₁ = c₂)
    (hs : ∀ (k : ℕ) (h₁ : k < c₁.length) (h₂ : k < c₂.length), s₁.1 ⟨k, h₁⟩ = s₂.1 ⟨k, h₂⟩) :
    (⟨c₁, s₁⟩ : Σ c : Composition N, AdmissibleRowShifts c) = ⟨c₂, s₂⟩ := by
  subst hc; congr 1; apply Subtype.ext; ext ⟨k, hk⟩; exact hs k hk hk

/-- For $N \ge 1$, normalized row-convex polyominoes of area $N$ are in canonical bijection with
pairs `(c : Composition N, s : AdmissibleRowShifts c)`. -/
@[nolint defsWithUnderscore]
def rowConvexEquivSigmaShifts {N : ℕ} (hN : 1 ≤ N) :
    RowConvexPolyomino N ≃ Σ c : Composition N, AdmissibleRowShifts c where
  toFun P := ⟨polyominoComposition P, polyominoOffsets P⟩
  invFun p :=
    ⟨stackRows p.1 p.2.1,
     isRowConvexPolyomino_iff.mpr
       ⟨isPolyomino_stackRows hN p.1 p.2, isRowConvex_stackRows p.1 p.2.1⟩,
     card_stackRows p.1 p.2.1,
     isNormalized_stackRows hN p.1 p.2⟩
  left_inv P := Subtype.ext (stackRows_polyominoComposition P)
  right_inv p := by
    rcases p with ⟨c, s⟩
    let P : RowConvexPolyomino N :=
      ⟨stackRows c s.1,
       isRowConvexPolyomino_iff.mpr ⟨isPolyomino_stackRows hN c s, isRowConvex_stackRows c s.1⟩,
       card_stackRows c s.1,
       isNormalized_stackRows hN c s⟩
    have hc : polyominoComposition P = c := by
      ext1; apply List.ext_getElem
      · simp [polyominoComposition, P, polyominoHeight_stackRows]
      · intro k hk1 hk2
        simp only [polyominoComposition, List.getElem_ofFn, P]
        rw [rowFst_stackRows c s.1 ⟨k, hk2⟩, Int.card_Ico]
        have hg : c.blocksFun ⟨k, hk2⟩ = c.blocks[k]'hk2 := rfl
        rw [hg]; omega
    refine sigma_admissibleRowShifts_ext hc fun k h₁ h₂ ↦ ?_
    dsimp only [polyominoOffsets, P]
    have hne := rowFst_nonempty_of_lt P h₁
    have hrow := rowFst_stackRows c s.1 ⟨k, h₂⟩
    have hb : 1 ≤ c.blocksFun ⟨k, h₂⟩ := c.one_le_blocksFun ⟨k, h₂⟩
    apply le_antisymm
    · refine Finset.min'_le _ (s.1 ⟨k, h₂⟩) ?_
      rw [hrow, Finset.mem_Ico]; exact ⟨le_rfl, by omega⟩
    · set xmin := (rowFst (stackRows c s.1) (k : ℤ)).min' hne
      have hm : xmin ∈ rowFst (stackRows c s.1) (k : ℤ) := Finset.min'_mem _ hne
      rw [hrow, Finset.mem_Ico] at hm; exact hm.1

@[simp, grind =] lemma rowConvexEquivSigmaShifts_apply_fst {N : ℕ} (hN : 1 ≤ N)
    (P : RowConvexPolyomino N) :
    (rowConvexEquivSigmaShifts hN P).1 = polyominoComposition P := by rfl

@[simp, grind =] lemma rowConvexEquivSigmaShifts_symm_apply {N : ℕ} (hN : 1 ≤ N)
    (c : Composition N) (s : AdmissibleRowShifts c) :
    ((rowConvexEquivSigmaShifts hN).symm ⟨c, s⟩).1 = stackRows c s.1 := by rfl

/-- For every $N \ge 1$, the number of row-convex polyominoes of area $N$ up to lattice translation
equals $\sum_{c \in \mathrm{Composition}(N)} \prod_{i=1}^{\ell(c)-1} (c_i + c_{i+1} - 1)$. -/
theorem rowConvexCount_eq_compWeightSum {N : ℕ} (hN : 1 ≤ N) :
    rowConvexCount N = compWeightSum N := by
  rw [rowConvexCount_def, Fintype.card_congr (rowConvexEquivSigmaShifts hN),
    Fintype.card_sigma, compWeightSum_def]
  exact Finset.sum_congr rfl fun c _ ↦ card_admissibleRowShifts hN c

end StackingBijection

/-! ### Permutation of Polyomino Rows -/

section RowPermutations

/-- Reorder the horizontal row lengths of `c : Composition N` according to a permutation
`σ : Equiv.Perm (Fin c.length)`. -/
@[nolint defsWithUnderscore]
def permuteComposition {N : ℕ} (c : Composition N) (σ : Equiv.Perm (Fin c.length)) :
    Composition N where
  blocks := List.ofFn fun i : Fin c.length ↦ c.blocksFun (σ i)
  blocks_pos {b} hb := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact c.blocks_pos (c.blocksFun_mem_blocks (σ i))
  blocks_sum := by rw [List.sum_ofFn, Equiv.sum_comp σ]; exact c.sum_blocksFun

lemma permuteComposition_def {N : ℕ} (c : Composition N) (σ : Equiv.Perm (Fin c.length)) :
    (permuteComposition c σ).blocks = List.ofFn fun i : Fin c.length ↦ c.blocksFun (σ i) := by rfl

@[simp, grind =] lemma length_permuteComposition {N : ℕ} (c : Composition N)
    (σ : Equiv.Perm (Fin c.length)) :
    (permuteComposition c σ).length = c.length := by
  simp [permuteComposition, Composition.length]

/-- Permuting the rows of `c : Composition N` preserves its underlying integer partition
`Nat.Partition.ofComposition N`. -/
theorem ofComposition_permuteComposition {N : ℕ} (c : Composition N)
    (σ : Equiv.Perm (Fin c.length)) :
    Nat.Partition.ofComposition N (permuteComposition c σ) = Nat.Partition.ofComposition N c := by
  ext1
  simp only [Nat.Partition.ofComposition_parts, permuteComposition_def]
  have hperm : (List.ofFn fun i : Fin c.length ↦ c.blocksFun (σ i)).Perm c.blocks := by
    rw [← c.ofFn_blocksFun]
    have hbij : List.Perm (List.finRange c.length |>.map σ) (List.finRange c.length) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
        (List.nodup_finRange _)]
      intro j
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    simpa [List.ofFn_eq_map, Function.comp_def] using hbij.map c.blocksFun
  exact Multiset.coe_eq_coe.mpr hperm

/-- Permuting row lengths $[4, 3, 2]$ to $[3, 4, 2]$ preserves the partition $\{4, 3, 2\}$ of $9$
while changing the number of admissible horizontal alignments from $24$ to $30$. -/
theorem fig8_row_permutation_shift_counts :
    listShiftProd [4, 3, 2] = 24 ∧ listShiftProd [3, 4, 2] = 30 := by
  simp [listShiftProd_cons_cons, listShiftProd_singleton]

end RowPermutations

/-! ### Generating Function, Recurrence, and Small-Area Counts on `rowConvexCount` -/

section PolyominoGenFun

/-- Ordinary generating function $G(X) = \sum_{N \ge 1} S_{\mathrm{row}}(N)\, X^N$ of the geometric
row-convex polyomino counts `rowConvexCount N` in `PowerSeries ℚ`. -/
@[nolint defsWithUnderscore]
noncomputable def rowConvexGenFun : PowerSeries ℚ :=
  PowerSeries.mk fun N ↦ (rowConvexCount N : ℚ)

lemma rowConvexGenFun_def :
    rowConvexGenFun = PowerSeries.mk fun N ↦ (rowConvexCount N : ℚ) := by rfl

@[simp, grind =] lemma coeff_rowConvexGenFun (N : ℕ) :
    PowerSeries.coeff N rowConvexGenFun = (rowConvexCount N : ℚ) := by
  rw [rowConvexGenFun_def, PowerSeries.coeff_mk]

/-- `rowConvexGenFun` coincides with the composition-weight generating function `compGenFun`. -/
theorem rowConvexGenFun_eq_compGenFun : rowConvexGenFun = compGenFun := by
  ext N; rcases N with _ | k
  · simp
  · rw [coeff_rowConvexGenFun, coeff_compGenFun (k + 1) (by omega),
      rowConvexCount_eq_compWeightSum (by omega)]

/-- Rational generating function of row-convex polyominoes:
$G(X) = \sum_{N \ge 1} S_{\mathrm{row}}(N)\, X^N = X(1 - X)^3 (1 - 5X + 7X^2 - 4X^3)^{-1}$ in
`PowerSeries ℚ`. -/
theorem rowConvexGenFun_eq_mul_inv :
    rowConvexGenFun =
      PowerSeries.X * (1 - PowerSeries.X) ^ 3 *
        (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3)⁻¹ := by
  rw [rowConvexGenFun_eq_compGenFun]; exact compGenFun_eq_mul_inv

/-- Closed polynomial identity $(1 - 5X + 7X^2 - 4X^3)\, G(X) = X (1 - X)^3$. -/
theorem poly_mul_rowConvexGenFun :
    (1 - 5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3) * rowConvexGenFun =
      PowerSeries.X * (1 - PowerSeries.X) ^ 3 := by
  rw [rowConvexGenFun_eq_compGenFun]; exact poly_mul_compGenFun

/-- Third-order homogeneous linear recurrence for `rowConvexCount`: for all $N \ge 1$,
$S_{\mathrm{row}}(N + 4) + 7 S_{\mathrm{row}}(N + 2) = 5 S_{\mathrm{row}}(N + 3) +
4 S_{\mathrm{row}}(N + 1)$. -/
theorem rowConvexCount_recurrence (N : ℕ) (hN : 1 ≤ N) :
    rowConvexCount (N + 4) + 7 * rowConvexCount (N + 2) =
      5 * rowConvexCount (N + 3) + 4 * rowConvexCount (N + 1) := by
  rw [rowConvexCount_eq_compWeightSum (by omega), rowConvexCount_eq_compWeightSum (by omega),
    rowConvexCount_eq_compWeightSum (by omega), rowConvexCount_eq_compWeightSum (by omega)]
  exact compWeightSum_recurrence N hN

/-- Exponential lower bound on `rowConvexCount`: for all $N \ge 2$,
$2 \cdot 3^{N - 2} \le S_{\mathrm{row}}(N)$. -/
theorem two_mul_three_pow_le_rowConvexCount {N : ℕ} (hN : 2 ≤ N) :
    2 * 3 ^ (N - 2) ≤ rowConvexCount N := by
  rw [rowConvexCount_eq_compWeightSum (by omega)]; exact two_mul_three_pow_le_compWeightSum hN

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(1) = 1$. -/
theorem rowConvexCount_one : rowConvexCount 1 = 1 :=
  (rowConvexCount_eq_compWeightSum le_rfl).trans compWeightSum_one

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(2) = 2$. -/
theorem rowConvexCount_two : rowConvexCount 2 = 2 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_two

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(3) = 6$. -/
theorem rowConvexCount_three : rowConvexCount 3 = 6 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_three

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(4) = 19$. -/
theorem rowConvexCount_four : rowConvexCount 4 = 19 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_four

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(5) = 61$. -/
theorem rowConvexCount_five : rowConvexCount 5 = 61 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_five

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(6) = 196$. -/
theorem rowConvexCount_six : rowConvexCount 6 = 196 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_six

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(7) = 629$. -/
theorem rowConvexCount_seven : rowConvexCount 7 = 629 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_seven

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(8) = 2017$. -/
theorem rowConvexCount_eight : rowConvexCount 8 = 2017 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_eight

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(9) = 6466$. -/
theorem rowConvexCount_nine : rowConvexCount 9 = 6466 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_nine

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(10) = 20727$. -/
theorem rowConvexCount_ten : rowConvexCount 10 = 20727 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_ten

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(11) = 66441$. -/
theorem rowConvexCount_eleven : rowConvexCount 11 = 66441 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_eleven

/-- Exact row-convex polyomino count $S_{\mathrm{row}}(12) = 212980$. -/
theorem rowConvexCount_twelve : rowConvexCount 12 = 212980 :=
  (rowConvexCount_eq_compWeightSum (by omega)).trans compWeightSum_twelve

end PolyominoGenFun

end Papers.arxiv_2605_03203
