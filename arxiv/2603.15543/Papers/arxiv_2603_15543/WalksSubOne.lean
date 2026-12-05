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
# Oriented Dutch Windmill Digraphs: Walks of Length `n - 1`

This module characterizes and establishes uniqueness for directed walks of length `n - 1` in
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`3 ≤ n`), formalizing Lemmas 2.1 and 2.2
(`\label{walksn-1}` and `\label{walksn-1a}`, `lines 389--441`) of C. Mendes Araújo, Faustino
Maciala, and Pedro Patrício, *Drazin inverses and walk structure of oriented Dutch windmill
graphs*, `arXiv:2603.15543v1` (`Oriented_Duch_Windmill.tex`).

Starting from the center-bridging characterization
`Papers.arxiv_2603_15543.exists_arrowWalk_mul_sub_one_iff_center_cond` and
`Papers.arxiv_2603_15543.length_toCenter_add_fromCenter_eq_sub_one_iff` in
`Papers.arxiv_2603_15543.WalkDecomposition` (`p = 1`), we establish global 0-based and
four-case 1-based existence criteria, general uniqueness via
`Papers.arxiv_2603_15543.card_arrowWalk_mul_sub_one_of_exists`, and the intra-petal (`k = r`)
and inter-petal (`k ≠ r`) existence and uniqueness theorems.

## Main declarations

- **Global characterizations & uniqueness**:
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_iff`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_four_cases_iff`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_of_exists`.
- **Intra-petal walks of length `n - 1`**:
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_within_iff`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_within`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_within_oneBased_iff`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_within_oneBased`.
- **Inter-petal walks of length `n - 1`**:
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_between_iff`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_between`,
  `Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_between_oneBased_iff`,
  `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_between_oneBased`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2, Lemma 2.1 (`\label{walksn-1}`, `lines 389--397`): existence and uniqueness of
    length `n - 1` walks within petal `k` (`i, j ∈ V^k`), formalized in both 0-based coordinates
    (`Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_within_iff`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_within`) and 1-based vertex
    coordinates (`Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_within_oneBased_iff`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_within_oneBased`).
  - Section 2, Lemma 2.2 (`\label{walksn-1a}`, `lines 438--441`): existence and uniqueness of
    length `n - 1` walks between non-center vertices of distinct petals `k ≠ r`
    (`i ∈ V^k \ {1}`, `j ∈ V^r \ {1}`), formalized in both 0-based coordinates
    (`Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_between_iff`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_between`) and 1-based vertex
    coordinates (`Papers.arxiv_2603_15543.exists_arrowWalk_length_sub_one_between_oneBased_iff`,
    `Papers.arxiv_2603_15543.existsUnique_arrowWalk_length_sub_one_between_oneBased`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Walks of Length `n - 1` -/

section WalksSubOne

private lemma oneBased_center_iff {m n : ℕ} (u : Fin (m * (n - 1) + 1)) :
    u = windmillCenter m n ↔ u.1 + 1 = 1 := by
  rw [Fin.ext_iff, windmillCenter_val]; omega

private lemma oneBased_petalEndpoint_iff {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    (i j : Fin (m * (n - 1) + 1)) :
    (j = petalEnd m n (by omega) k ↔ j.1 + 1 = k.1 * (n - 1) + n) ∧
      (i = petalStart m n (by omega) k ↔ i.1 + 1 = k.1 * (n - 1) + 2) := by
  refine ⟨?_, ?_⟩ <;> rw [Fin.ext_iff]
  · rw [petalEnd_val]; omega
  · rw [petalStart_val]; omega

private lemma oneBased_step_iff {m n : ℕ} (hn : 2 ≤ n) (k r : Fin m)
    {i j : Fin (m * (n - 1) + 1)} :
    (∃ j₁ j₂ : Fin (n - 1),
      i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
        j₁.1 = j₂.1 + 1) ↔
      ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
        i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1) := by
  constructor
  · rintro ⟨j₁, j₂, rfl, rfl, hj⟩
    refine ⟨j₁.1 + 2, by omega, by have := j₁.isLt; omega, ?_, ?_⟩
    · rw [windmillPetalVertex_val_add_one]
    · rw [windmillPetalVertex_val_add_one]; omega
  · rintro ⟨ℓ, h3, hnℓ, hi, hj⟩
    refine ⟨⟨ℓ - 2, by omega⟩, ⟨ℓ - 3, by omega⟩, Fin.ext ?_, Fin.ext ?_, by dsimp only; omega⟩
    · rw [windmillPetalVertex_val]; dsimp only; omega
    · rw [windmillPetalVertex_val]; dsimp only; omega

/-- Global characterization of vertex pairs `(i, j)` connected by a walk of length `n - 1`
in `Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`3 ≤ n`). -/
theorem exists_arrowWalk_length_sub_one_iff {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      (i = windmillCenter m n ∧ ∃ k : Fin m, j = petalEnd m n (by omega) k) ∨
        (j = windmillCenter m n ∧ ∃ k : Fin m, i = petalStart m n (by omega) k) ∨
        (∃ (k r : Fin m) (j₁ j₂ : Fin (n - 1)),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
            j₁.1 = j₂.1 + 1) := by
  have h1 := exists_arrowWalk_mul_sub_one_iff_center_cond (p := 1) (by omega) le_rfl i j
  simp only [Nat.one_mul] at h1
  rw [h1, length_toCenter_add_fromCenter_eq_sub_one_iff (by omega) i j]

/-- Four-case 1-based characterization of vertex pairs `(i, j)` connected by a walk of length
`n - 1`, separating intra-petal (`k = r`) and inter-petal (`k ≠ r`) transitions. -/
theorem exists_arrowWalk_length_sub_one_four_cases_iff {m n : ℕ} (hn : 3 ≤ n)
    (i j : Fin (m * (n - 1) + 1)) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      (i.1 + 1 = 1 ∧ ∃ k : Fin m, j.1 + 1 = k.1 * (n - 1) + n) ∨
        (j.1 + 1 = 1 ∧ ∃ k : Fin m, i.1 + 1 = k.1 * (n - 1) + 2) ∨
        (∃ k : Fin m, ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
          i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = i.1) ∨
        (∃ k r : Fin m, k ≠ r ∧ ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
          i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1)) := by
  rw [exists_arrowWalk_length_sub_one_iff hn i j, oneBased_center_iff i, oneBased_center_iff j]
  simp only [fun k ↦ (oneBased_petalEndpoint_iff hn k i j).1,
    fun k ↦ (oneBased_petalEndpoint_iff hn k i j).2]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨k, r, j₁, j₂, hi, hj, hstep⟩
    obtain ⟨ℓ, h3, hnℓ, hi1, hj1⟩ :=
      (oneBased_step_iff (by omega) k r).mp ⟨j₁, j₂, hi, hj, hstep⟩
    rcases eq_or_ne k r with rfl | hkr
    · exact Or.inl ⟨k, ℓ, h3, hnℓ, hi1, by omega⟩
    · exact Or.inr ⟨k, r, hkr, ℓ, h3, hnℓ, hi1, hj1⟩
  · rintro (⟨k, ℓ, h3, hnℓ, hi1, hj1⟩ | ⟨k, r, _, ℓ, h3, hnℓ, hi1, hj1⟩)
    · obtain ⟨j₁, j₂, hi, hj, hstep⟩ :=
        (oneBased_step_iff (by omega) k k (i := i) (j := j)).mpr ⟨ℓ, h3, hnℓ, hi1, by omega⟩
      exact ⟨k, k, j₁, j₂, hi, hj, hstep⟩
    · obtain ⟨j₁, j₂, hi, hj, hstep⟩ :=
        (oneBased_step_iff (by omega) k r (i := i) (j := j)).mpr ⟨ℓ, h3, hnℓ, hi1, hj1⟩
      exact ⟨k, r, j₁, j₂, hi, hj, hstep⟩

/-- Whenever a walk of length `n - 1` exists from `i` to `j` in
`Papers.arxiv_2603_15543.orientedDutchWindmill m n` (`3 ≤ n`), it is unique. -/
theorem existsUnique_arrowWalk_length_sub_one_of_exists {m n : ℕ} (hn : 3 ≤ n)
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  have hc : (toCenterWalk m n (by omega) i).length +
      (fromCenterWalk m n (by omega) j).length = n - 1 := by
    have h1 := exists_arrowWalk_mul_sub_one_iff_center_cond (m := m) (n := n) (p := 1)
      (by omega) le_rfl i j
    simp only [Nat.one_mul] at h1; exact h1.mp h
  have hcard : Fintype.card
      {p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j // p.length = n - 1} = 1 := by
    simpa using card_arrowWalk_mul_sub_one_of_exists (p := 1) (by omega) le_rfl hc
  obtain ⟨⟨p, hp⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  exact ⟨p, hp, fun q hq ↦ congrArg Subtype.val (huniq ⟨q, hq⟩)⟩

/-- Within petal `k`, a walk of length `n - 1` from `i` to `j` exists iff `(i, j)` is
`(center, petalEnd k)`, `(petalStart k, center)`, or a backward step `j₁.1 = j₂.1 + 1`. -/
theorem exists_arrowWalk_length_sub_one_within_iff {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    {i j : Fin (m * (n - 1) + 1)}
    (hi : i ∈ windmillCycleVertices m n k) (hj : j ∈ windmillCycleVertices m n k) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      (i = windmillCenter m n ∧ j = petalEnd m n (by omega) k) ∨
        (i = petalStart m n (by omega) k ∧ j = windmillCenter m n) ∨
        (∃ j₁ j₂ : Fin (n - 1),
          i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n k j₂ ∧
            j₁.1 = j₂.1 + 1) := by
  rw [exists_arrowWalk_length_sub_one_iff hn i j]
  rw [mem_windmillCycleVertices_iff] at hi hj
  constructor
  · rintro (⟨rfl, k', hj'⟩ | ⟨rfl, k', hi'⟩ | ⟨k', r', j₁, j₂, hi', hj', hstep⟩)
    · rcases hj with rfl | ⟨j₂, hj₂⟩
      · exact absurd hj' (center_ne_petalEnd m n (by omega) k')
      · rw [hj', petalEnd_def] at hj₂
        obtain ⟨hk', _⟩ := windmillPetalVertex_inj.mp hj₂
        exact Or.inl ⟨rfl, hj'.trans (congrArg (petalEnd m n (by omega)) hk')⟩
    · rcases hi with rfl | ⟨j₁, hi1⟩
      · exact absurd hi' (center_ne_petalStart m n (by omega) k')
      · rw [hi', petalStart_def] at hi1
        obtain ⟨hk', _⟩ := windmillPetalVertex_inj.mp hi1
        exact Or.inr (Or.inl ⟨hi'.trans (congrArg (petalStart m n (by omega)) hk'), rfl⟩)
    · rcases hi with rfl | ⟨j₁', hi1⟩
      · exact absurd hi' (center_ne_windmillPetalVertex m n k' j₁)
      · rcases hj with rfl | ⟨j₂', hj2⟩
        · exact absurd hj' (center_ne_windmillPetalVertex m n r' j₂)
        · obtain ⟨hk', _⟩ := windmillPetalVertex_inj.mp (hi1.symm.trans hi')
          obtain ⟨hr', _⟩ := windmillPetalVertex_inj.mp (hj2.symm.trans hj')
          subst hk' hr'; exact Or.inr (Or.inr ⟨j₁, j₂, hi', hj', hstep⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, hi', hj', hstep⟩)
    · exact Or.inl ⟨rfl, k, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, k, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, k, j₁, j₂, hi', hj', hstep⟩)

/-- Unique walk of length `n - 1` within petal `k` whenever the intra-petal condition holds. -/
theorem existsUnique_arrowWalk_length_sub_one_within {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    {i j : Fin (m * (n - 1) + 1)}
    (h : (i = windmillCenter m n ∧ j = petalEnd m n (by omega) k) ∨
      (i = petalStart m n (by omega) k ∧ j = windmillCenter m n) ∨
      (∃ j₁ j₂ : Fin (n - 1),
        i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n k j₂ ∧
          j₁.1 = j₂.1 + 1)) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  apply existsUnique_arrowWalk_length_sub_one_of_exists hn
  rw [exists_arrowWalk_length_sub_one_iff hn i j]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, hi, hj, hstep⟩
  · exact Or.inl ⟨rfl, k, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, k, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, k, j₁, j₂, hi, hj, hstep⟩)

/-- 1-based arithmetic bridge for intra-petal walks of length `n - 1`. -/
theorem exists_arrowWalk_length_sub_one_within_oneBased_iff {m n : ℕ} (hn : 3 ≤ n) (k : Fin m)
    {i j : Fin (m * (n - 1) + 1)}
    (hi : i ∈ windmillCycleVertices m n k) (hj : j ∈ windmillCycleVertices m n k) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      (i.1 + 1 = 1 ∧ j.1 + 1 = k.1 * (n - 1) + n) ∨
        (i.1 + 1 = k.1 * (n - 1) + 2 ∧ j.1 + 1 = 1) ∨
        (∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧ i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = i.1) := by
  obtain ⟨hpe, hps⟩ := oneBased_petalEndpoint_iff hn k i j
  rw [exists_arrowWalk_length_sub_one_within_iff hn k hi hj,
    oneBased_center_iff i, oneBased_center_iff j, hpe, hps]
  refine or_congr_right (or_congr_right ?_)
  rw [oneBased_step_iff (by omega) k k]
  exact ⟨fun ⟨ℓ, h3, hnℓ, hi1, hj1⟩ ↦ ⟨ℓ, h3, hnℓ, hi1, by omega⟩,
    fun ⟨ℓ, h3, hnℓ, hi1, hj1⟩ ↦ ⟨ℓ, h3, hnℓ, hi1, by omega⟩⟩

/-- Unique walk of length `n - 1` within petal `k` under the 1-based intra-petal condition. -/
theorem existsUnique_arrowWalk_length_sub_one_within_oneBased {m n : ℕ} (hn : 3 ≤ n)
    (k : Fin m) {i j : Fin (m * (n - 1) + 1)}
    (h : (i.1 + 1 = 1 ∧ j.1 + 1 = k.1 * (n - 1) + n) ∨
      (i.1 + 1 = k.1 * (n - 1) + 2 ∧ j.1 + 1 = 1) ∨
      (∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
        i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = i.1)) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  apply existsUnique_arrowWalk_length_sub_one_of_exists hn
  rw [exists_arrowWalk_length_sub_one_four_cases_iff hn i j]
  rcases h with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ | h3
  · exact Or.inl ⟨hi1, k, hj1⟩
  · exact Or.inr (Or.inl ⟨hj1, k, hi1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, h3⟩))

/-- Between non-center vertices of petals `k` and `r` (for `i ∈ V^k \ {1}` and
`j ∈ V^r \ {1}`), a walk of length `n - 1` exists iff `j₁.1 = j₂.1 + 1`. -/
theorem exists_arrowWalk_length_sub_one_between_iff {m n : ℕ} (hn : 3 ≤ n) {k r : Fin m}
    {i j : Fin (m * (n - 1) + 1)}
    (hi : i ∈ windmillCycleVertices m n k) (hi0 : i ≠ windmillCenter m n)
    (hj : j ∈ windmillCycleVertices m n r) (hj0 : j ≠ windmillCenter m n) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      ∃ j₁ j₂ : Fin (n - 1),
        i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧
          j₁.1 = j₂.1 + 1 := by
  rw [exists_arrowWalk_length_sub_one_iff hn i j]
  rw [mem_windmillCycleVertices_iff] at hi hj
  rcases hi with rfl | ⟨j₁', hi1⟩
  · exact absurd rfl hi0
  · rcases hj with rfl | ⟨j₂', hj2⟩
    · exact absurd rfl hj0
    · constructor
      · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨k', r', j₁, j₂, hi', hj', hstep⟩)
        · exact absurd h0 hi0
        · exact absurd h0 hj0
        · obtain ⟨hk', _⟩ := windmillPetalVertex_inj.mp (hi1.symm.trans hi')
          obtain ⟨hr', _⟩ := windmillPetalVertex_inj.mp (hj2.symm.trans hj')
          subst hk' hr'; exact ⟨j₁, j₂, hi', hj', hstep⟩
      · rintro ⟨j₁, j₂, hi', hj', hstep⟩
        exact Or.inr (Or.inr ⟨k, r, j₁, j₂, hi', hj', hstep⟩)

/-- Unique walk of length `n - 1` between non-center vertices of petals `k` and `r`. -/
theorem existsUnique_arrowWalk_length_sub_one_between {m n : ℕ} (hn : 3 ≤ n) {k r : Fin m}
    {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ j₁ j₂ : Fin (n - 1),
      i = windmillPetalVertex m n k j₁ ∧ j = windmillPetalVertex m n r j₂ ∧ j₁.1 = j₂.1 + 1) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  apply existsUnique_arrowWalk_length_sub_one_of_exists hn
  rw [exists_arrowWalk_length_sub_one_iff hn i j]
  obtain ⟨j₁, j₂, hi, hj, hstep⟩ := h
  exact Or.inr (Or.inr ⟨k, r, j₁, j₂, hi, hj, hstep⟩)

/-- 1-based arithmetic bridge for length `n - 1` walks between non-center vertices of petals `k`
and `r`. -/
theorem exists_arrowWalk_length_sub_one_between_oneBased_iff {m n : ℕ} (hn : 3 ≤ n)
    {k r : Fin m} {i j : Fin (m * (n - 1) + 1)}
    (hi : i ∈ windmillCycleVertices m n k) (hi0 : i ≠ windmillCenter m n)
    (hj : j ∈ windmillCycleVertices m n r) (hj0 : j ≠ windmillCenter m n) :
    (∃ p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1) ↔
      ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
        i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1) := by
  rw [exists_arrowWalk_length_sub_one_between_iff hn hi hi0 hj hj0,
    oneBased_step_iff (by omega) k r]

/-- Unique walk of length `n - 1` between non-center vertices of distinct petals `k` and `r`
under the 1-based inter-petal condition. -/
theorem existsUnique_arrowWalk_length_sub_one_between_oneBased {m n : ℕ} (hn : 3 ≤ n)
    {k r : Fin m} (hkr : k ≠ r) {i j : Fin (m * (n - 1) + 1)}
    (h : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ ℓ ≤ n ∧
      i.1 + 1 = k.1 * (n - 1) + ℓ ∧ j.1 + 1 = r.1 * (n - 1) + (ℓ - 1)) :
    ∃! p : TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom i j, p.length = n - 1 := by
  apply existsUnique_arrowWalk_length_sub_one_of_exists hn
  rw [exists_arrowWalk_length_sub_one_four_cases_iff hn i j]
  exact Or.inr (Or.inr (Or.inr ⟨k, r, hkr, h⟩))

end WalksSubOne

end Papers.arxiv_2603_15543
