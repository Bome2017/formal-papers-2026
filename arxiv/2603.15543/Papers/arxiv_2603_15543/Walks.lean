module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15543.WalkDecomposition

/-!
# Oriented Dutch Windmill Digraphs: Multi-Cycle and Exact-Length Walks

This module establishes the structural classification and exact enumeration of directed walks of
lengths `2n - 1`, `pn - 1` (`p ≥ 2`), `n`, `n - 2`, and `2n - 2` in
`Papers.arxiv_2603_15543.orientedDutchWindmill m n`, formalizing Section 2 (`lines 453--554`) of
C. Mendes Araújo, Faustino Maciala, and Pedro Patrício, *Drazin inverses and walk structure of
oriented Dutch windmill graphs*, `arXiv:2603.15543v1`
(`Oriented_Duch_Windmill.tex`).

Building on the center-split normal form `Papers.arxiv_2603_15543.centerSplitWalk` and the
center-bridging characterizations from `Papers.arxiv_2603_15543.WalkDecomposition`, we classify
all walks of lengths `2n - 1` and `pn - 1` into three mutually exclusive endpoint configurations,
prove that their counts scale by `m` and `m ^ (p - 1)` relative to length `n - 1` walks, count
closed walks of length `n` at both non-center vertices (`1`) and
`Papers.arxiv_2603_15543.windmillCenter m n` (`m`), and establish existence, uniqueness, and
cardinality `1` (together with 1-based coordinate wrappers) for walks of lengths `n - 2` and
`2n - 2` between `Papers.arxiv_2603_15543.petalStart m n _ k` and
`Papers.arxiv_2603_15543.petalEnd m n _ k`.

## Main declarations

- **Walks of lengths `2n - 1` and `pn - 1`**:
  `Papers.arxiv_2603_15543.length_sub_one_cases_disjoint`,
  `Papers.arxiv_2603_15543.arrowWalk_mul_sub_one_classification`,
  `Papers.arxiv_2603_15543.arrowWalk_two_mul_sub_one_classification`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_mul_sub_one_iff`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_two_mul_sub_one_iff`,
  `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_eq`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_mul_sub_one_eq`,
  `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_one_eq`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_one_eq`,
  `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_eq_pow_mul`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_mul_sub_one`,
  `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_one_eq_mul`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_one`.
- **Closed walks of length `n` and petal endpoint walks of lengths `n - 2` and `2n - 2`**:
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_self_of_ne_center`,
  `Papers.arxiv_2603_15543.card_arrowWalk_length_self_of_ne_center`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_self_of_ne_center`,
  `Papers.arxiv_2603_15543.card_arrowWalk_length_center_self`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_center_self`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.card_arrowWalk_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_sub_two_oneBased`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_two_mul_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_two_petalStart_petalEnd`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_two_mul_sub_two_oneBased`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2 (`lines 453--465`, `(2n - 1)` lemma):
    `Papers.arxiv_2603_15543.length_sub_one_cases_disjoint`,
    `Papers.arxiv_2603_15543.arrowWalk_two_mul_sub_one_classification`.
  - Section 2 (`lines 475--478`):
    `Papers.arxiv_2603_15543.exists_arrowWalk_two_mul_sub_one_iff`,
    `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_one_eq`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_one_eq`.
  - Section 2 (`lines 482--494`, `(pn - 1)` lemma):
    `Papers.arxiv_2603_15543.arrowWalk_mul_sub_one_classification`.
  - Section 2 (`lines 498--501`):
    `Papers.arxiv_2603_15543.exists_arrowWalk_mul_sub_one_iff`,
    `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_eq`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_mul_sub_one_eq`.
  - Section 2 (`lines 509--510`):
    `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_one_eq_mul`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_one`.
  - Section 2 (`lines 516--517`):
    `Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_eq_pow_mul`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_mul_sub_one`.
  - Section 2 (`lines 520--521`, and `lines 384--387`, `402` at center):
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_self_of_ne_center`,
    `Papers.arxiv_2603_15543.card_arrowWalk_length_self_of_ne_center`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_self_of_ne_center`,
    `Papers.arxiv_2603_15543.card_arrowWalk_length_center_self`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_center_self`.
  - Section 2 (`lines 533--534`):
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.card_arrowWalk_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_sub_two_oneBased`.
  - Section 2 (`lines 544--545`):
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_two_mul_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.card_arrowWalk_two_mul_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.card_finsetWalkLength_two_mul_sub_two_petalStart_petalEnd`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_two_mul_sub_two_oneBased`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Walks of Lengths `2n - 1` and `pn - 1` -/

section WalksMulSubOne

/-- Mutual exclusion of the three vertex-pair cases `(a)`, `(b)`, `(c)` governing walks of length
`n - 1` (and `pn - 1`) in `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem length_sub_one_cases_disjoint {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    ¬ ((i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k) ∧
        (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k)) ∧
    ¬ ((i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k) ∧
        (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
            j₁.1 = j₂.1 + 1)) ∧
    ¬ ((j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k) ∧
        (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
            j₁.1 = j₂.1 + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨rfl, _⟩, ⟨_, k, hk⟩⟩; exact center_ne_petalStart m n (by omega) k hk
  · rintro ⟨⟨rfl, _⟩, ⟨k, _, j₁, _, hi, _⟩⟩; exact center_ne_windmillPetalVertex m n k j₁ hi
  · rintro ⟨⟨rfl, _⟩, ⟨_, r, _, j₂, _, hj, _⟩⟩; exact center_ne_windmillPetalVertex m n r j₂ hj

/-- Structural classification of walks of length `pn - 1` (`p ≥ 2`) from `i` to `j`: each walk
falls into one of the three mutually exclusive cases `(a)`, `(b)`, `(c)` with a unique cycle
sequence `r_seq : Fin (p - 1) → Fin m`. -/
theorem arrowWalk_mul_sub_one_classification {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (P : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j)
    (hP : P.length = p * n - 1) :
    (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k ∧
      ∃! r_seq : Fin (p - 1) → Fin m,
        P = centerSplitWalk m n (by omega) i j r_seq ∧
          P.vertices = ((windmillCycleChain m n (by omega) r_seq).comp
            (windmillCyclePrefix m n (by omega) k (n - 2) (by omega))).vertices) ∨
    (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k ∧
      ∃! r_seq : Fin (p - 1) → Fin m,
        P = centerSplitWalk m n (by omega) i j r_seq ∧
          P.vertices = ((petalToCenter m n (by omega) k ⟨0, by omega⟩).comp
            (windmillCycleChain m n (by omega) r_seq)).vertices) ∨
    (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
      i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
        j₁.1 = j₂.1 + 1 ∧
      ∃! r_seq : Fin (p - 1) → Fin m,
        P = centerSplitWalk m n (by omega) i j r_seq ∧
          P.vertices = (((petalToCenter m n (by omega) k j₁).comp
            (windmillCycleChain m n (by omega) r_seq)).comp
            (windmillCyclePrefix m n (by omega) r j₂.1 j₂.isLt)).vertices) := by
  have hmem : windmillCenter m n ∈ P.vertices := by
    by_contra hnot
    have hle := length_le_sub_two_of_center_notMem P hnot
    have hn_le : n ≤ p * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  obtain ⟨s, r_seq, hP_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) P hmem
  rw [hP_eq, length_centerSplitWalk,
    centerSplitWalk_length_eq_mul_sub_one_iff (by omega) (by omega) i j] at hP
  obtain ⟨rfl, hcond⟩ := hP
  have huniq : ∀ r_seq' : Fin (p - 1) → Fin m,
      centerSplitWalk m n (by omega) i j r_seq =
        centerSplitWalk m n (by omega) i j r_seq' → r_seq' = r_seq := fun r' hr' ↦ by
    have hs := centerSplitWalk_injective m n (by omega) i j
      (a₁ := ⟨p - 1, r_seq⟩) (a₂ := ⟨p - 1, r'⟩) hr'
    exact (eq_of_heq (Sigma.mk.inj_iff.mp hs).2).symm
  rw [length_toCenter_add_fromCenter_eq_sub_one_iff (by omega) i j] at hcond
  rcases hcond with ⟨rfl, k, hj⟩ | ⟨rfl, k, hi⟩ | ⟨k, r, j₁, j₂, rfl, rfl, hstep⟩
  · refine Or.inl ⟨rfl, k, hj, r_seq, ⟨hP_eq, ?_⟩, fun r' hr' ↦ huniq r' (hP_eq.symm.trans hr'.1)⟩
    rw [hP_eq]
    exact (congrArg (fun j' ↦ (centerSplitWalk m n (by omega)
      (windmillCenter m n) j' r_seq).vertices) hj).trans
      (vertices_centerSplitWalk_center_petalEnd m n (by omega) k r_seq)
  · refine Or.inr (Or.inl ⟨rfl, k, hi, r_seq, ⟨hP_eq, ?_⟩,
      fun r' hr' ↦ huniq r' (hP_eq.symm.trans hr'.1)⟩)
    rw [hP_eq]
    exact (congrArg (fun i' ↦ (centerSplitWalk m n (by omega)
      i' (windmillCenter m n) r_seq).vertices) hi).trans
      (vertices_centerSplitWalk_petalStart_center m n (by omega) k r_seq)
  · refine Or.inr (Or.inr ⟨k, r, j₁, j₂, rfl, rfl, hstep, r_seq, ⟨hP_eq, ?_⟩,
      fun r' hr' ↦ huniq r' (hP_eq.symm.trans hr'.1)⟩)
    rw [hP_eq]
    exact vertices_centerSplitWalk_petalVertex_petalVertex m n (by omega) k r j₁ j₂ r_seq

/-- Structural classification of walks of length `2n - 1` from `i` to `j` into the three
mutually exclusive cases `(a)`, `(b)`, `(c)` with a unique cycle index `s : Fin m`. -/
theorem arrowWalk_two_mul_sub_one_classification {m n : ℕ} (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (P : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j)
    (hP : P.length = 2 * n - 1) :
    (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k ∧
      ∃! s : Fin m, P = centerSplitWalk m n (by omega) i j (fun _ : Fin 1 ↦ s) ∧
        P.vertices = ((windmillCycle m n (by omega) s).comp
          (windmillCyclePrefix m n (by omega) k (n - 2) (by omega))).vertices) ∨
    (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k ∧
      ∃! s : Fin m, P = centerSplitWalk m n (by omega) i j (fun _ : Fin 1 ↦ s) ∧
        P.vertices = ((petalToCenter m n (by omega) k ⟨0, by omega⟩).comp
          (windmillCycle m n (by omega) s)).vertices) ∨
    (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
      i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
        j₁.1 = j₂.1 + 1 ∧
      ∃! s : Fin m, P = centerSplitWalk m n (by omega) i j (fun _ : Fin 1 ↦ s) ∧
        P.vertices = (((petalToCenter m n (by omega) k j₁).comp
          (windmillCycle m n (by omega) s)).comp
          (windmillCyclePrefix m n (by omega) r j₂.1 j₂.isLt)).vertices) := by
  have h1 : ∀ r_seq : Fin (2 - 1) → Fin m, r_seq = (fun _ : Fin 1 ↦ r_seq 0) := fun r_seq ↦
    funext fun a ↦ by have ha : a = 0 := Fin.ext (by omega); rw [ha]
  rcases arrowWalk_mul_sub_one_classification hn (p := 2) le_rfl P hP with
    ⟨hi, k, hj, r_seq, ⟨hPeq, hPv⟩, hru⟩ |
    ⟨hj, k, hi, r_seq, ⟨hPeq, hPv⟩, hru⟩ |
    ⟨k, r, j₁, j₂, hi, hj, hstep, r_seq, ⟨hPeq, hPv⟩, hru⟩
  · exact Or.inl ⟨hi, k, hj, r_seq 0,
      ⟨by simpa only [← h1 r_seq] using hPeq,
       by simpa only [← h1 r_seq, windmillCycleChain_one] using hPv⟩,
      fun s' hs' ↦ congrFun (hru _ ⟨hs'.1, by simpa only [windmillCycleChain_one] using hs'.2⟩) 0⟩
  · exact Or.inr (Or.inl ⟨hj, k, hi, r_seq 0,
      ⟨by simpa only [← h1 r_seq] using hPeq,
       by simpa only [← h1 r_seq, windmillCycleChain_one] using hPv⟩,
      fun s' hs' ↦ congrFun (hru _ ⟨hs'.1, by simpa only [windmillCycleChain_one] using hs'.2⟩) 0⟩)
  · exact Or.inr (Or.inr ⟨k, r, j₁, j₂, hi, hj, hstep, r_seq 0,
      ⟨by simpa only [← h1 r_seq] using hPeq,
       by simpa only [← h1 r_seq, windmillCycleChain_one] using hPv⟩,
      fun s' hs' ↦ congrFun (hru _ ⟨hs'.1, by simpa only [windmillCycleChain_one] using hs'.2⟩) 0⟩)

/-- Existence of a walk of length `pn - 1` (`p ≥ 2`) is equivalent to length `n - 1`. -/
theorem exists_arrowWalk_mul_sub_one_iff {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (i j : Fin (m * (n - 1) + 1)) :
    (∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = p * n - 1) ↔
      (∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) := by
  have h1 := exists_arrowWalk_mul_sub_one_iff_center_cond (p := 1) (by omega) le_rfl i j
  simp only [Nat.one_mul] at h1
  rw [exists_arrowWalk_mul_sub_one_iff_center_cond (by omega) (by omega) i j, h1]

/-- Existence of a walk of length `2n - 1` is equivalent to length `n - 1`. -/
theorem exists_arrowWalk_two_mul_sub_one_iff {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    (∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = 2 * n - 1) ↔
      (∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) :=
  exists_arrowWalk_mul_sub_one_iff hn (p := 2) le_rfl i j

/-- When a length `n - 1` walk exists, there are `m ^ (p - 1)` walks of length `pn - 1`. -/
theorem card_arrowWalk_mul_sub_one_eq {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = p * n - 1} =
      m ^ (p - 1) := by
  have h1 := exists_arrowWalk_mul_sub_one_iff_center_cond (p := 1) (by omega) le_rfl i j
  simp only [Nat.one_mul] at h1
  exact card_arrowWalk_mul_sub_one_of_exists (by omega) (by omega) (h1.mp h)

/-- Finset-level count of walks of length `pn - 1` (`p ≥ 2`) when a walk of length `n - 1`
exists. -/
theorem card_finsetWalkLength_mul_sub_one_eq {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) :
    #((orientedDutchWindmill m n).finsetWalkLength (p * n - 1) i j) = m ^ (p - 1) := by
  rw [← card_subtype_arrowWalk_length_eq]; exact card_arrowWalk_mul_sub_one_eq hn hp h

/-- When a length `n - 1` walk exists, there are `m` walks of length `2n - 1`. -/
theorem card_arrowWalk_two_mul_sub_one_eq {m n : ℕ} (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = 2 * n - 1} =
      m := by
  simpa using card_arrowWalk_mul_sub_one_eq hn (p := 2) le_rfl h

/-- Finset-level count of walks of length `2n - 1` when a walk of length `n - 1` exists. -/
theorem card_finsetWalkLength_two_mul_sub_one_eq {m n : ℕ} (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, q.length = n - 1) :
    #((orientedDutchWindmill m n).finsetWalkLength (2 * n - 1) i j) = m := by
  rw [← card_subtype_arrowWalk_length_eq]; exact card_arrowWalk_two_mul_sub_one_eq hn h

/-- For all `i, j` and `p ≥ 2`, the number of `(pn - 1)`-walks equals `m ^ (p - 1)` times the
number of `(n - 1)`-walks. -/
theorem card_arrowWalk_mul_sub_one_eq_pow_mul {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (i j : Fin (m * (n - 1) + 1)) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = p * n - 1} =
      m ^ (p - 1) * Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = n - 1} := by
  by_cases h : (toCenterWalk m n (by omega) i).length +
      (fromCenterWalk m n (by omega) j).length = n - 1
  · have h1 : Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = n - 1} = 1 := by
      simpa using card_arrowWalk_mul_sub_one_of_exists (p := 1) (by omega) le_rfl h
    rw [card_arrowWalk_mul_sub_one_of_exists (by omega) (by omega) h, h1, mul_one]
  · have h0 : Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = n - 1} = 0 := by
      simpa using card_arrowWalk_mul_sub_one_of_not_exists (p := 1) (by omega) le_rfl h
    rw [card_arrowWalk_mul_sub_one_of_not_exists (by omega) (by omega) h, h0, mul_zero]

/-- Finset-level count relation between `(pn - 1)`-walks and `(n - 1)`-walks (`p ≥ 2`). -/
theorem card_finsetWalkLength_mul_sub_one {m n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (i j : Fin (m * (n - 1) + 1)) :
    #((orientedDutchWindmill m n).finsetWalkLength (p * n - 1) i j) =
      m ^ (p - 1) * #((orientedDutchWindmill m n).finsetWalkLength (n - 1) i j) := by
  rw [← card_subtype_arrowWalk_length_eq, ← card_subtype_arrowWalk_length_eq]
  exact card_arrowWalk_mul_sub_one_eq_pow_mul hn hp i j

/-- For all `i, j`, the number of `(2n - 1)`-walks equals `m` times the number of
`(n - 1)`-walks. -/
theorem card_arrowWalk_two_mul_sub_one_eq_mul {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = 2 * n - 1} =
      m * Fintype.card
        {q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // q.length = n - 1} := by
  simpa using card_arrowWalk_mul_sub_one_eq_pow_mul hn (p := 2) le_rfl i j

/-- Finset-level count relation between `(2n - 1)`-walks and `(n - 1)`-walks. -/
theorem card_finsetWalkLength_two_mul_sub_one {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    #((orientedDutchWindmill m n).finsetWalkLength (2 * n - 1) i j) =
      m * #((orientedDutchWindmill m n).finsetWalkLength (n - 1) i j) := by
  rw [← card_subtype_arrowWalk_length_eq, ← card_subtype_arrowWalk_length_eq]
  exact card_arrowWalk_two_mul_sub_one_eq_mul hn i j

end WalksMulSubOne

/-! ### Closed Walks of Length `n` and Petal Endpoint Walks of Lengths `n - 2` and `2n - 2` -/

section WalksExactLengths

private lemma existsUnique_of_unit_equiv {α : Type*} (e : Unit ≃ α) : ∃! _ : α, True :=
  ⟨e (), trivial, fun y _ ↦ (e.apply_symm_apply y).symm ▸ congrArg e (Subsingleton.elim _ _)⟩

private lemma card_eq_one_of_unit_equiv {α : Type*} [Fintype α] (e : Unit ≃ α) :
    Fintype.card α = 1 := by
  rw [← Fintype.card_congr e, Fintype.card_unit]

private lemma length_to_add_from_eq_self {m n : ℕ} (hn : 3 ≤ n)
    {i : Fin (m * (n - 1) + 1)} (hi : i ≠ windmillCenter m n) :
    (toCenterWalk m n (by omega) i).length + (fromCenterWalk m n (by omega) i).length = n := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n i with rfl | ⟨k, j, rfl⟩
  · exact absurd rfl hi
  · rw [length_toCenterWalk_petalVertex, length_fromCenterWalk_petalVertex]
    have hj := j.isLt; omega

private noncomputable def closedWalkSelfNeCenterEquiv {m n : ℕ} (hn : 3 ≤ n)
    {i : Fin (m * (n - 1) + 1)} (hi : i ≠ windmillCenter m n) :
    Unit ≃ {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i i // p.length = n} :=
  Equiv.ofBijective
    (fun _ ↦ ⟨centerSplitWalk m n (by omega) i i Fin.elim0, by
      rw [length_centerSplitWalk, zero_mul, add_zero]
      exact length_to_add_from_eq_self hn hi⟩)
    ⟨fun _ _ _ ↦ rfl, fun ⟨p, hp⟩ ↦ by
      have hmem : windmillCenter m n ∈ p.vertices := by
        by_contra hnot; have hle := length_le_sub_two_of_center_notMem p hnot; omega
      obtain ⟨s, r, hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
      rw [hp_eq, length_centerSplitWalk] at hp
      have hsn : s * n = 0 := by have := length_to_add_from_eq_self hn hi; omega
      rcases Nat.mul_eq_zero.mp hsn with rfl | hn0
      · exact ⟨(), Subtype.ext (Eq.trans (congrArg (centerSplitWalk m n (by omega) i i)
          (funext (fun x ↦ Fin.elim0 x))) hp_eq.symm)⟩
      · omega⟩

/-- For every `i ≠ windmillCenter m n`, there exists a unique closed walk of length `n`. -/
theorem existsUnique_arrowWalk_length_self_of_ne_center {m n : ℕ} (hn : 3 ≤ n)
    {i : Fin (m * (n - 1) + 1)} (hi : i ≠ windmillCenter m n) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i i, p.length = n := by
  obtain ⟨⟨p, hp⟩, _, huniq⟩ := existsUnique_of_unit_equiv (closedWalkSelfNeCenterEquiv hn hi)
  exact ⟨p, hp, fun q hq ↦ congrArg Subtype.val (huniq ⟨q, hq⟩ trivial)⟩

/-- Cardinality of closed walks of length `n` at any `i ≠ windmillCenter m n` is `1`. -/
theorem card_arrowWalk_length_self_of_ne_center {m n : ℕ} (hn : 3 ≤ n)
    {i : Fin (m * (n - 1) + 1)} (hi : i ≠ windmillCenter m n) :
    Fintype.card
        {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i i // p.length = n} = 1 :=
  card_eq_one_of_unit_equiv (closedWalkSelfNeCenterEquiv hn hi)

/-- Finset-level count of closed walks of length `n` at any non-center vertex is `1`. -/
theorem card_finsetWalkLength_self_of_ne_center {m n : ℕ} (hn : 3 ≤ n)
    {i : Fin (m * (n - 1) + 1)} (hi : i ≠ windmillCenter m n) :
    #((orientedDutchWindmill m n).finsetWalkLength n i i) = 1 := by
  rw [← card_subtype_arrowWalk_length_eq]; exact card_arrowWalk_length_self_of_ne_center hn hi

private noncomputable def closedWalkCenterEquiv (m n : ℕ) (hn : 3 ≤ n) :
    Fin m ≃
      {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillCenter m n) (windmillCenter m n) // p.length = n} :=
  Equiv.ofBijective
    (fun k ↦ ⟨windmillCycle m n (by omega) k, length_windmillCycle m n (by omega) k⟩)
    ⟨fun k₁ k₂ h ↦ windmillCycle_injective m n (by omega) (congrArg Subtype.val h),
     fun ⟨p, hp⟩ ↦ by
      have hmem : windmillCenter m n ∈ p.vertices :=
        @Quiver.Path.start_mem_vertices _ ⟨(orientedDutchWindmill m n).AdjHom⟩ _ _ p
      obtain ⟨s, r, hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
      rw [hp_eq, length_centerSplitWalk, length_toCenterWalk_center,
        length_fromCenterWalk_center, zero_add, add_zero] at hp
      have hs : s = 1 := by nlinarith
      subst hs
      refine ⟨r 0, Subtype.ext (Eq.trans ?_ hp_eq.symm)⟩
      rw [centerSplitWalk_def, toCenterWalk_center, fromCenterWalk_center]
      simp only [Quiver.Path.nil_comp, Quiver.Path.comp_nil]
      exact (windmillCycleChain_one m n (by omega) r).symm⟩

/-- The number of closed walks of length `n` at `Papers.arxiv_2603_15543.windmillCenter m n` is
`m`. -/
theorem card_arrowWalk_length_center_self (m n : ℕ) (hn : 3 ≤ n) :
    Fintype.card
        {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
          (windmillCenter m n) (windmillCenter m n) // p.length = n} = m := by
  rw [← Fintype.card_congr (closedWalkCenterEquiv m n hn), Fintype.card_fin]

/-- Finset-level count of closed walks of length `n` at
`Papers.arxiv_2603_15543.windmillCenter m n` is `m`. -/
theorem card_finsetWalkLength_center_self (m n : ℕ) (hn : 3 ≤ n) :
    #((orientedDutchWindmill m n).finsetWalkLength n (windmillCenter m n) (windmillCenter m n)) =
      m := by
  rw [← card_subtype_arrowWalk_length_eq]; exact card_arrowWalk_length_center_self m n hn

private lemma exists_petalStartToEndWalk {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    ∃ w : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (petalStart m n (by omega) k) (petalEnd m n (by omega) k),
      w.length = n - 2 ∧
        w.vertices = (petalSegmentWalk m n k ⟨0, by omega⟩ ⟨n - 2, by omega⟩
          (by dsimp only; omega)).vertices := by
  have hgen : ∀ {u v} (hu : u = petalStart m n (by omega) k)
      (hv : v = petalEnd m n (by omega) k)
      (q : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom u v),
      ∃ w : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
          (petalStart m n (by omega) k) (petalEnd m n (by omega) k),
        w.length = q.length ∧ w.vertices = q.vertices := by
    rintro _ _ rfl rfl q; exact ⟨q, rfl, rfl⟩
  obtain ⟨w, hlen, hverts⟩ := hgen (petalStart_def m n (by omega) k).symm
    (petalEnd_def m n (by omega) k).symm
    (petalSegmentWalk m n k ⟨0, by omega⟩ ⟨n - 2, by omega⟩ (by dsimp only; omega))
  exact ⟨w, by rw [hlen, length_petalSegmentWalk]; dsimp only; omega, hverts⟩

private noncomputable def walkSubTwoPetalEquiv {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    Unit ≃
      {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (petalStart m n (by omega) k) (petalEnd m n (by omega) k) // p.length = n - 2} :=
  Equiv.ofBijective
    (fun _ ↦ ⟨(exists_petalStartToEndWalk hn k).choose,
      (exists_petalStartToEndWalk hn k).choose_spec.1⟩)
    ⟨fun _ _ _ ↦ rfl, fun ⟨p, hp⟩ ↦ by
      have hnot : windmillCenter m n ∉ p.vertices := by
        intro hmem
        obtain ⟨s, r, hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
        rw [hp_eq, length_centerSplitWalk, petalStart_def, petalEnd_def,
          length_toCenterWalk_petalVertex, length_fromCenterWalk_petalVertex] at hp
        dsimp only at hp; omega
      obtain ⟨k', j₁, j₂, h12, hst, hen, hverts⟩ :=
        exists_petalSegmentWalk_of_center_notMem p hnot
      rw [petalStart_def] at hst; rw [petalEnd_def] at hen
      obtain ⟨rfl, hj1⟩ := windmillPetalVertex_inj.mp hst
      obtain ⟨_, hj2⟩ := windmillPetalVertex_inj.mp hen
      subst hj1 hj2
      exact ⟨(), Subtype.ext (TauCeti.ArrowWalk.vertices_injective
        ((exists_petalStartToEndWalk hn k).choose_spec.2.trans hverts.symm))⟩⟩

/-- For every `k : Fin m`, there exists a unique walk of length `n - 2` from
`Papers.arxiv_2603_15543.petalStart m n _ k` to
`Papers.arxiv_2603_15543.petalEnd m n _ k`. -/
theorem existsUnique_arrowWalk_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (petalStart m n (by omega) k) (petalEnd m n (by omega) k), p.length = n - 2 := by
  obtain ⟨⟨p, hp⟩, _, huniq⟩ := existsUnique_of_unit_equiv (walkSubTwoPetalEquiv hn k)
  exact ⟨p, hp, fun q hq ↦ congrArg Subtype.val (huniq ⟨q, hq⟩ trivial)⟩

/-- Cardinality of walks of length `n - 2` from `petalStart k` to `petalEnd k` is `1`. -/
theorem card_arrowWalk_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    Fintype.card
        {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
          (petalStart m n (by omega) k) (petalEnd m n (by omega) k) // p.length = n - 2} = 1 :=
  card_eq_one_of_unit_equiv (walkSubTwoPetalEquiv hn k)

/-- Finset-level count of walks of length `n - 2` from `petalStart k` to `petalEnd k` is `1`. -/
theorem card_finsetWalkLength_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    #((orientedDutchWindmill m n).finsetWalkLength (n - 2)
      (petalStart m n (by omega) k) (petalEnd m n (by omega) k)) = 1 := by
  rw [← card_subtype_arrowWalk_length_eq]; exact card_arrowWalk_sub_two_petalStart_petalEnd hn k

/-- 1-based coordinate wrapper for unique walks of length `n - 2` from `(k - 1)(n - 1) + 2` to
`(k - 1)(n - 1) + n` on petal `k` of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem existsUnique_arrowWalk_sub_two_oneBased {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    {i j : Fin (m * (n - 1) + 1)}
    (hi : i.1 + 1 = k.1 * (n - 1) + 2) (hj : j.1 + 1 = k.1 * (n - 1) + n) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 2 := by
  have hi' : i = petalStart m n (Nat.le_of_succ_le hn) k :=
    Fin.ext (by rw [petalStart_val]; omega)
  have hj' : j = petalEnd m n (Nat.le_of_succ_le hn) k :=
    Fin.ext (by rw [petalEnd_val]; omega)
  rw [hi', hj']
  exact existsUnique_arrowWalk_sub_two_petalStart_petalEnd hn k

private noncomputable def walkTwoMulSubTwoPetalEquiv {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    Unit ≃
      {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (petalStart m n (by omega) k) (petalEnd m n (by omega) k) //
          p.length = 2 * n - 2} :=
  Equiv.ofBijective
    (fun _ ↦ ⟨centerSplitWalk m n (by omega)
        (petalStart m n (by omega) k) (petalEnd m n (by omega) k) Fin.elim0, by
      rw [length_centerSplitWalk, petalStart_def, petalEnd_def,
        length_toCenterWalk_petalVertex, length_fromCenterWalk_petalVertex]
      dsimp only; omega⟩)
    ⟨fun _ _ _ ↦ rfl, fun ⟨p, hp⟩ ↦ by
      have hmem : windmillCenter m n ∈ p.vertices := by
        by_contra hnot; have hle := length_le_sub_two_of_center_notMem p hnot; omega
      obtain ⟨s, r, hp_eq⟩ := exists_centerSplitWalk_of_center_mem (by omega) p hmem
      rw [hp_eq, length_centerSplitWalk, petalStart_def, petalEnd_def,
        length_toCenterWalk_petalVertex, length_fromCenterWalk_petalVertex] at hp
      dsimp only at hp
      have hsn : s * n = 0 := by omega
      rcases Nat.mul_eq_zero.mp hsn with rfl | hn0
      · exact ⟨(), Subtype.ext (Eq.trans (congrArg (centerSplitWalk m n (by omega)
          (petalStart m n (by omega) k) (petalEnd m n (by omega) k))
          (funext (fun x ↦ Fin.elim0 x))) hp_eq.symm)⟩
      · omega⟩

/-- For every `k : Fin m`, there exists a unique walk of length `2n - 2` from
`Papers.arxiv_2603_15543.petalStart m n _ k` to
`Papers.arxiv_2603_15543.petalEnd m n _ k`. -/
theorem existsUnique_arrowWalk_two_mul_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n)
    (k : Fin m) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (petalStart m n (by omega) k) (petalEnd m n (by omega) k), p.length = 2 * n - 2 := by
  obtain ⟨⟨p, hp⟩, _, huniq⟩ := existsUnique_of_unit_equiv (walkTwoMulSubTwoPetalEquiv hn k)
  exact ⟨p, hp, fun q hq ↦ congrArg Subtype.val (huniq ⟨q, hq⟩ trivial)⟩

/-- Cardinality of walks of length `2n - 2` from `petalStart k` to `petalEnd k` is `1`. -/
theorem card_arrowWalk_two_mul_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n) (k : Fin m) :
    Fintype.card
        {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
          (petalStart m n (by omega) k) (petalEnd m n (by omega) k) //
            p.length = 2 * n - 2} = 1 :=
  card_eq_one_of_unit_equiv (walkTwoMulSubTwoPetalEquiv hn k)

/-- Finset-level count of walks of length `2n - 2` from `petalStart k` to `petalEnd k` is `1`. -/
theorem card_finsetWalkLength_two_mul_sub_two_petalStart_petalEnd {m n : ℕ} (hn : 3 ≤ n)
    (k : Fin m) :
    #((orientedDutchWindmill m n).finsetWalkLength (2 * n - 2)
      (petalStart m n (by omega) k) (petalEnd m n (by omega) k)) = 1 := by
  rw [← card_subtype_arrowWalk_length_eq]
  exact card_arrowWalk_two_mul_sub_two_petalStart_petalEnd hn k

/-- 1-based coordinate wrapper for unique walks of length `2n - 2` from `(k - 1)(n - 1) + 2` to
`(k - 1)(n - 1) + n` on petal `k` of `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
theorem existsUnique_arrowWalk_two_mul_sub_two_oneBased {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    {i j : Fin (m * (n - 1) + 1)}
    (hi : i.1 + 1 = k.1 * (n - 1) + 2) (hj : j.1 + 1 = k.1 * (n - 1) + n) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = 2 * n - 2 := by
  have hi' : i = petalStart m n (Nat.le_of_succ_le hn) k :=
    Fin.ext (by rw [petalStart_val]; omega)
  have hj' : j = petalEnd m n (Nat.le_of_succ_le hn) k :=
    Fin.ext (by rw [petalEnd_val]; omega)
  rw [hi', hj']
  exact existsUnique_arrowWalk_two_mul_sub_two_petalStart_petalEnd hn k

end WalksExactLengths

end Papers.arxiv_2603_15543
