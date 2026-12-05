module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jensen Bridges and Michael Waite, "A Bijective Proof of an Unbalanced Wilf-Equivalence",
arXiv:2608.21684v2 (submitted 2026-10-06, updated 2026-10-08),
https://arxiv.org/abs/2608.21684v2. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_21684.Preliminaries

/-!
# Single-Step Swap Maps `ϕ`, `ψ` and Iterated Maps `Φ`, `Ψ`

Constructs in `namespace Papers.arxiv_2608_21684` the single-step swap maps `phi`
(Definition 3.1) and `psi` (Definition 4.1), the separation predicate
`Rightmost32LeftOfLeftmost23`, and the iterated maps `forwardPhi` (for Theorem 3.3) and
`backwardPsi` (for Theorem 4.3) on `Equiv.Perm (Fin n)`.

## Main declarations

- `Is4231Mid`, `Is4321Mid`: pairs of positions playing the `23` role in a `4231` pattern or the
  `32` role in a `4321` pattern.
- `leftmost23`, `rightmost32`: the lexicographically leftmost `23`-pair in a `4231` pattern and
  lexicographically rightmost `32`-pair in a `4321` pattern, with minimality / maximality and
  uniqueness characterizations.
- `Rightmost32LeftOfLeftmost23`: the separation condition that every `32`-pair of a `4321`
  pattern lies lexicographically left of every `23`-pair of a `4231` pattern.
- `phi`, `psi`: Definition 3.1 and Definition 4.1 swap maps, with evaluation lemmas and strict
  lexicographic monotonicity (`isLexLt_phi`, `psi_isLexLt`).
- `lexAboveCard`, `lexBelowCard`, `forwardPhi`, `backwardPsi`: computable terminating iterative
  maps `Φ` and `Ψ` with unfolding equations (`forwardPhi_of_avoids`, `forwardPhi_of_contains`,
  `backwardPsi_of_avoids`, `backwardPsi_of_contains`).

## Source correspondence

- `main_3_.tex`, Sections 3–4:
  - Definition 3.1: `Is4231Mid`, `leftmost23`, `phi`.
  - Definition 4.1: `Is4321Mid`, `rightmost32`, `psi`.
  - Theorem 3.3 (map construction & termination): `forwardPhi`.
  - Theorem 4.3 (map construction & termination): `backwardPsi`.
-/

public section

namespace Papers.arxiv_2608_21684

open Equiv (Perm)

/-! ### 1. Middle pairs `23` of `4231` and `32` of `4321` -/

section MidPairs

/-- Positions `(i₂, i₃)` participate as the `23` entries of some `4231` pattern in `ω`. -/
@[expose] def Is4231Mid {n : ℕ} (ω : Perm (Fin n)) (i₂ i₃ : Fin n) : Prop :=
  ∃ i₁ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁

/-- Positions `(i₃, i₂)` participate as the `32` entries of some `4321` pattern in `ω`. -/
@[expose] def Is4321Mid {n : ℕ} (ω : Perm (Fin n)) (i₃ i₂ : Fin n) : Prop :=
  ∃ i₁ i₄ : Fin n, i₁ < i₃ ∧ i₃ < i₂ ∧ i₂ < i₄ ∧ ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁

theorem is4231Mid_def {n : ℕ} (ω : Perm (Fin n)) (i₂ i₃ : Fin n) :
    Is4231Mid ω i₂ i₃ ↔
      ∃ i₁ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁ := Iff.rfl

theorem is4321Mid_def {n : ℕ} (ω : Perm (Fin n)) (i₃ i₂ : Fin n) :
    Is4321Mid ω i₃ i₂ ↔
      ∃ i₁ i₄ : Fin n, i₁ < i₃ ∧ i₃ < i₂ ∧ i₂ < i₄ ∧
        ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁ := Iff.rfl

/-- Computable decidability of `Is4231Mid`. -/
instance instDecidableIs4231Mid {n : ℕ} (ω : Perm (Fin n)) (i₂ i₃ : Fin n) :
    Decidable (Is4231Mid ω i₂ i₃) :=
  inferInstanceAs (Decidable
    (∃ i₁ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
      ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁))

/-- Computable decidability of `Is4321Mid`. -/
instance instDecidableIs4321Mid {n : ℕ} (ω : Perm (Fin n)) (i₃ i₂ : Fin n) :
    Decidable (Is4321Mid ω i₃ i₂) :=
  inferInstanceAs (Decidable
    (∃ i₁ i₄ : Fin n, i₁ < i₃ ∧ i₃ < i₂ ∧ i₂ < i₄ ∧
      ω i₄ < ω i₂ ∧ ω i₂ < ω i₃ ∧ ω i₃ < ω i₁))

/-- The `2`-position of a `4231` middle pair precedes its `3`-position. -/
theorem Is4231Mid.lt {n : ℕ} {ω : Perm (Fin n)} {i₂ i₃ : Fin n}
    (h : Is4231Mid ω i₂ i₃) : i₂ < i₃ := by
  rcases h with ⟨_, _, _, h23, _⟩; exact h23

/-- In a `4231` middle pair `(i₂, i₃)`, the entry at `i₂` is smaller than at `i₃`. -/
theorem Is4231Mid.val_lt {n : ℕ} {ω : Perm (Fin n)} {i₂ i₃ : Fin n}
    (h : Is4231Mid ω i₂ i₃) : ω i₂ < ω i₃ := by
  rcases h with ⟨_, _, _, _, _, _, h23, _⟩; exact h23

/-- The `3`-position of a `4321` middle pair precedes its `2`-position. -/
theorem Is4321Mid.lt {n : ℕ} {ω : Perm (Fin n)} {i₃ i₂ : Fin n}
    (h : Is4321Mid ω i₃ i₂) : i₃ < i₂ := by
  rcases h with ⟨_, _, _, h32, _⟩; exact h32

/-- In a `4321` middle pair `(i₃, i₂)`, the entry at `i₂` is smaller than at `i₃`. -/
theorem Is4321Mid.val_lt {n : ℕ} {ω : Perm (Fin n)} {i₃ i₂ : Fin n}
    (h : Is4321Mid ω i₃ i₂) : ω i₂ < ω i₃ := by
  rcases h with ⟨_, _, _, _, _, _, h23, _⟩; exact h23

/-- `ω` contains `4231` iff some pair `(i₂, i₃)` satisfies `Is4231Mid ω i₂ i₃`. -/
theorem containsPattern_perm4231_iff_exists_is4231Mid {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4231 ↔ ∃ i₂ i₃ : Fin n, Is4231Mid ω i₂ i₃ := by
  rw [containsPattern_perm4231_iff]
  exact ⟨fun ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h42, h23v, h31v⟩ ↦
      ⟨i₂, i₃, i₁, i₄, h12, h23, h34, h42, h23v, h31v⟩,
    fun ⟨i₂, i₃, i₁, i₄, h12, h23, h34, h42, h23v, h31v⟩ ↦
      ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h42, h23v, h31v⟩⟩

/-- `ω` contains `4321` iff some pair `(i₃, i₂)` satisfies `Is4321Mid ω i₃ i₂`. -/
theorem containsPattern_perm4321_iff_exists_is4321Mid {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4321 ↔ ∃ i₃ i₂ : Fin n, Is4321Mid ω i₃ i₂ := by
  rw [containsPattern_perm4321_iff]
  exact ⟨fun ⟨i₁, i₃, i₂, i₄, h13, h32, h24, h42, h23v, h31v⟩ ↦
      ⟨i₃, i₂, i₁, i₄, h13, h32, h24, h42, h23v, h31v⟩,
    fun ⟨i₃, i₂, i₁, i₄, h13, h32, h24, h42, h23v, h31v⟩ ↦
      ⟨i₁, i₃, i₂, i₄, h13, h32, h24, h42, h23v, h31v⟩⟩

end MidPairs

/-! ### 2. Leftmost `23` in `4231` and rightmost `32` in `4321` -/

section CanonicalMidSelection

private def allIndexPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)

private lemma mem_allIndexPairs {n : ℕ} (p : Fin n × Fin n) : p ∈ allIndexPairs n := by
  rw [allIndexPairs, List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

private def pairLexMin {n : ℕ} (a b : Fin n × Fin n) : Fin n × Fin n :=
  if PairLexLe a b then a else b

private def pairLexMax {n : ℕ} (a b : Fin n × Fin n) : Fin n × Fin n :=
  if PairLexLe a b then b else a

private lemma pairLexMin_mem {n : ℕ} (x : Fin n × Fin n) (xs : List (Fin n × Fin n)) :
    xs.foldl pairLexMin x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hmem := ih (pairLexMin x y)
    rcases List.mem_cons.mp hmem with hxy | hys
    · rw [hxy]; dsimp only [pairLexMin]; split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hys)

private lemma pairLexMin_le {n : ℕ} (x : Fin n × Fin n) (xs : List (Fin n × Fin n)) :
    ∀ z ∈ x :: xs, PairLexLe (xs.foldl pairLexMin x) z := by
  induction xs generalizing x with
  | nil =>
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact pairLexLe_refl x
  | cons y ys ih =>
    intro z hz
    simp only [List.foldl_cons]
    have hmin_x : PairLexLe (pairLexMin x y) x := by
      dsimp only [pairLexMin]; split_ifs with h
      · exact pairLexLe_refl x
      · exact (pairLexLe_total x y).resolve_left h
    have hmin_y : PairLexLe (pairLexMin x y) y := by
      dsimp only [pairLexMin]; split_ifs with h
      · exact h
      · exact pairLexLe_refl y
    rcases List.mem_cons.mp hz with rfl | hyz
    · exact pairLexLe_trans (ih (pairLexMin z y) (pairLexMin z y) List.mem_cons_self) hmin_x
    · rcases List.mem_cons.mp hyz with rfl | hys
      · exact pairLexLe_trans (ih (pairLexMin x z) (pairLexMin x z) List.mem_cons_self) hmin_y
      · exact ih (pairLexMin x y) z (List.mem_cons_of_mem (pairLexMin x y) hys)

private lemma pairLexMax_mem {n : ℕ} (x : Fin n × Fin n) (xs : List (Fin n × Fin n)) :
    xs.foldl pairLexMax x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hmem := ih (pairLexMax x y)
    rcases List.mem_cons.mp hmem with hxy | hys
    · rw [hxy]; dsimp only [pairLexMax]; split_ifs
      · exact List.mem_cons_of_mem x List.mem_cons_self
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hys)

private lemma le_pairLexMax {n : ℕ} (x : Fin n × Fin n) (xs : List (Fin n × Fin n)) :
    ∀ z ∈ x :: xs, PairLexLe z (xs.foldl pairLexMax x) := by
  induction xs generalizing x with
  | nil =>
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact pairLexLe_refl x
  | cons y ys ih =>
    intro z hz
    simp only [List.foldl_cons]
    have hmax_x : PairLexLe x (pairLexMax x y) := by
      dsimp only [pairLexMax]; split_ifs with h
      · exact h
      · exact pairLexLe_refl x
    have hmax_y : PairLexLe y (pairLexMax x y) := by
      dsimp only [pairLexMax]; split_ifs with h
      · exact pairLexLe_refl y
      · exact (pairLexLe_total x y).resolve_left h
    rcases List.mem_cons.mp hz with rfl | hyz
    · exact pairLexLe_trans hmax_x (ih (pairLexMax z y) (pairLexMax z y) List.mem_cons_self)
    · rcases List.mem_cons.mp hyz with rfl | hys
      · exact pairLexLe_trans hmax_y (ih (pairLexMax x z) (pairLexMax x z) List.mem_cons_self)
      · exact ih (pairLexMax x y) z (List.mem_cons_of_mem (pairLexMax x y) hys)

/-- The lexicographically leftmost `23`-pair `(i₂, i₃)` participating in a `4231` pattern in `ω`.
-/
def leftmost23 {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4231) :
    Fin n × Fin n :=
  let l := (allIndexPairs n).filter fun p ↦ decide (Is4231Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    obtain ⟨a, b, hab⟩ := (containsPattern_perm4231_iff_exists_is4231Mid ω).mp h
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  l.tail.foldl pairLexMin (l.head hne)

/-- `leftmost23 ω h` participates as the `23` entries of a `4231` pattern in `ω`. -/
theorem leftmost23_is4231Mid {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    Is4231Mid ω (leftmost23 ω h).1 (leftmost23 ω h).2 := by
  dsimp only [leftmost23]
  set l := (allIndexPairs n).filter fun p ↦ decide (Is4231Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    obtain ⟨a, b, hab⟩ := (containsPattern_perm4231_iff_exists_is4231Mid ω).mp h
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  have hmem := pairLexMin_mem (l.head hne) l.tail
  rw [List.cons_head_tail hne] at hmem
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

/-- `leftmost23 ω h` is lexicographically `≤` every `23`-pair of a `4231` pattern in `ω`. -/
theorem leftmost23_le {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) {a b : Fin n} (hab : Is4231Mid ω a b) :
    PairLexLe (leftmost23 ω h) (a, b) := by
  dsimp only [leftmost23]
  set l := (allIndexPairs n).filter fun p ↦ decide (Is4231Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  have hmem : (a, b) ∈ l.head hne :: l.tail := by
    rw [List.cons_head_tail hne]
    exact List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
  exact pairLexMin_le (l.head hne) l.tail (a, b) hmem

/-- Uniqueness characterization of `leftmost23 ω h`. -/
theorem leftmost23_eq_of_isMinimal {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) {a b : Fin n} (hab : Is4231Mid ω a b)
    (hmin : ∀ c d : Fin n, Is4231Mid ω c d → PairLexLe (a, b) (c, d)) :
    leftmost23 ω h = (a, b) :=
  pairLexLe_antisymm (leftmost23_le ω h hab)
    (hmin (leftmost23 ω h).1 (leftmost23 ω h).2 (leftmost23_is4231Mid ω h))

/-- The first coordinate of `leftmost23 ω h` strictly precedes the second. -/
theorem leftmost23_lt {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4231) :
    (leftmost23 ω h).1 < (leftmost23 ω h).2 :=
  (leftmost23_is4231Mid ω h).lt

/-- At `leftmost23 ω h`, the left entry value is strictly smaller than the right entry value. -/
theorem leftmost23_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    ω (leftmost23 ω h).1 < ω (leftmost23 ω h).2 :=
  (leftmost23_is4231Mid ω h).val_lt

/-- The lexicographically rightmost `32`-pair `(i₃, i₂)` participating in a `4321` pattern in `ω`.
-/
def rightmost32 {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4321) :
    Fin n × Fin n :=
  let l := (allIndexPairs n).filter fun p ↦ decide (Is4321Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    obtain ⟨a, b, hab⟩ := (containsPattern_perm4321_iff_exists_is4321Mid ω).mp h
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  l.tail.foldl pairLexMax (l.head hne)

/-- `rightmost32 ω h` participates as the `32` entries of a `4321` pattern in `ω`. -/
theorem rightmost32_is4321Mid {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    Is4321Mid ω (rightmost32 ω h).1 (rightmost32 ω h).2 := by
  dsimp only [rightmost32]
  set l := (allIndexPairs n).filter fun p ↦ decide (Is4321Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    obtain ⟨a, b, hab⟩ := (containsPattern_perm4321_iff_exists_is4321Mid ω).mp h
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  have hmem := pairLexMax_mem (l.head hne) l.tail
  rw [List.cons_head_tail hne] at hmem
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

/-- Every `32`-pair of a `4321` pattern in `ω` is lexicographically `≤ rightmost32 ω h`. -/
theorem le_rightmost32 {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) {a b : Fin n} (hab : Is4321Mid ω a b) :
    PairLexLe (a, b) (rightmost32 ω h) := by
  dsimp only [rightmost32]
  set l := (allIndexPairs n).filter fun p ↦ decide (Is4321Mid ω p.1 p.2)
  have hne : l ≠ [] := by
    intro h0
    have hmem : (a, b) ∈ l :=
      List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
    rw [h0] at hmem
    exact List.not_mem_nil hmem
  have hmem : (a, b) ∈ l.head hne :: l.tail := by
    rw [List.cons_head_tail hne]
    exact List.mem_filter.mpr ⟨mem_allIndexPairs (a, b), decide_eq_true hab⟩
  exact le_pairLexMax (l.head hne) l.tail (a, b) hmem

/-- Uniqueness characterization of `rightmost32 ω h`. -/
theorem rightmost32_eq_of_isMaximal {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) {a b : Fin n} (hab : Is4321Mid ω a b)
    (hmax : ∀ c d : Fin n, Is4321Mid ω c d → PairLexLe (c, d) (a, b)) :
    rightmost32 ω h = (a, b) :=
  pairLexLe_antisymm
    (hmax (rightmost32 ω h).1 (rightmost32 ω h).2 (rightmost32_is4321Mid ω h))
    (le_rightmost32 ω h hab)

/-- The first coordinate of `rightmost32 ω h` strictly precedes the second. -/
theorem rightmost32_lt {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4321) :
    (rightmost32 ω h).1 < (rightmost32 ω h).2 :=
  (rightmost32_is4321Mid ω h).lt

/-- At `rightmost32 ω h`, the right entry value is strictly smaller than the left entry value. -/
theorem rightmost32_val_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    ω (rightmost32 ω h).2 < ω (rightmost32 ω h).1 :=
  (rightmost32_is4321Mid ω h).val_lt

/-- Separation predicate for permutations: every `32`-pair of a `4321` pattern in `ω` lies
lexicographically left of every `23`-pair of a `4231` pattern in `ω` (vacuously true when `ω`
avoids `4321` or avoids `4231`). -/
@[expose] def Rightmost32LeftOfLeftmost23 {n : ℕ} (ω : Perm (Fin n)) : Prop :=
  ∀ a b c d : Fin n, Is4321Mid ω a b → Is4231Mid ω c d → PairLexLt (a, b) (c, d)

theorem rightmost32LeftOfLeftmost23_def {n : ℕ} (ω : Perm (Fin n)) :
    Rightmost32LeftOfLeftmost23 ω ↔
      ∀ a b c d : Fin n, Is4321Mid ω a b → Is4231Mid ω c d → PairLexLt (a, b) (c, d) := Iff.rfl

/-- Any `4321`-avoiding permutation satisfies `Rightmost32LeftOfLeftmost23`. -/
theorem rightmost32LeftOfLeftmost23_of_avoids_perm4321 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm4321) : Rightmost32LeftOfLeftmost23 ω := by
  intro a b _ _ hab _
  exact absurd ((containsPattern_perm4321_iff_exists_is4321Mid ω).mpr ⟨a, b, hab⟩) h

/-- Any `4231`-avoiding permutation satisfies `Rightmost32LeftOfLeftmost23`. -/
theorem rightmost32LeftOfLeftmost23_of_avoids_perm4231 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern perm4231) : Rightmost32LeftOfLeftmost23 ω := by
  intro _ _ c d _ hcd
  exact absurd ((containsPattern_perm4231_iff_exists_is4231Mid ω).mpr ⟨c, d, hcd⟩) h

/-- When `ω` contains both `4321` and `4231`, `Rightmost32LeftOfLeftmost23 ω` is equivalent to
comparing `rightmost32 ω` against `leftmost23 ω`. -/
theorem rightmost32LeftOfLeftmost23_iff_pairLexLt {n : ℕ} (ω : Perm (Fin n))
    (h4321 : ω.ContainsPattern perm4321)
    (h4231 : ω.ContainsPattern perm4231) :
    Rightmost32LeftOfLeftmost23 ω ↔ PairLexLt (rightmost32 ω h4321) (leftmost23 ω h4231) := by
  refine ⟨fun h ↦ h _ _ _ _ (rightmost32_is4321Mid ω h4321) (leftmost23_is4231Mid ω h4231), ?_⟩
  intro hlt a b c d hab hcd
  exact pairLexLt_of_le_of_lt (le_rightmost32 ω h4321 hab)
    (pairLexLt_of_lt_of_le hlt (leftmost23_le ω h4231 hcd))

end CanonicalMidSelection

/-! ### 3. Single-step maps `ϕ` (Definition 3.1) and `ψ` (Definition 4.1) -/

section SingleStepMaps

/-- Given a permutation `ω` containing `4231`, `phi ω h` swaps the entries at the
lexicographically leftmost `23`-positions of a `4231` pattern in `ω`. -/
@[expose] def phi {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4231) :
    Perm (Fin n) :=
  let p := leftmost23 ω h
  ω * Equiv.swap p.1 p.2

theorem phi_def {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4231) :
    phi ω h = ω * Equiv.swap (leftmost23 ω h).1 (leftmost23 ω h).2 := rfl

@[simp] theorem phi_apply_left {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    phi ω h (leftmost23 ω h).1 = ω (leftmost23 ω h).2 := by
  simp [phi_def]

@[simp] theorem phi_apply_right {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    phi ω h (leftmost23 ω h).2 = ω (leftmost23 ω h).1 := by
  simp [phi_def]

/-- `phi ω h` agrees with `ω` away from `(leftmost23 ω h).1` and `(leftmost23 ω h).2`. -/
theorem phi_apply_of_ne {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) {k : Fin n}
    (hk1 : k ≠ (leftmost23 ω h).1) (hk2 : k ≠ (leftmost23 ω h).2) :
    phi ω h k = ω k := by
  simp [phi_def, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Applying `phi` strictly increases `ω` in lexicographic order. -/
theorem isLexLt_phi {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    IsLexLt ω (phi ω h) :=
  isLexLt_mul_swap ω (leftmost23_lt ω h) (leftmost23_val_lt ω h)

/-- Given a permutation `ω` containing `4321`, `psi ω h` swaps the entries at the
lexicographically rightmost `32`-positions of a `4321` pattern in `ω`. -/
@[expose] def psi {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4321) :
    Perm (Fin n) :=
  let p := rightmost32 ω h
  ω * Equiv.swap p.1 p.2

theorem psi_def {n : ℕ} (ω : Perm (Fin n)) (h : ω.ContainsPattern perm4321) :
    psi ω h = ω * Equiv.swap (rightmost32 ω h).1 (rightmost32 ω h).2 := rfl

@[simp] theorem psi_apply_left {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    psi ω h (rightmost32 ω h).1 = ω (rightmost32 ω h).2 := by
  simp [psi_def]

@[simp] theorem psi_apply_right {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    psi ω h (rightmost32 ω h).2 = ω (rightmost32 ω h).1 := by
  simp [psi_def]

/-- `psi ω h` agrees with `ω` away from `(rightmost32 ω h).1` and `(rightmost32 ω h).2`. -/
theorem psi_apply_of_ne {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) {k : Fin n}
    (hk1 : k ≠ (rightmost32 ω h).1) (hk2 : k ≠ (rightmost32 ω h).2) :
    psi ω h k = ω k := by
  simp [psi_def, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Applying `psi` strictly decreases `ω` in lexicographic order. -/
theorem psi_isLexLt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    IsLexLt (psi ω h) ω :=
  mul_swap_isLexLt ω (rightmost32_lt ω h) (rightmost32_val_lt ω h)

end SingleStepMaps

/-! ### 4. Iterated maps `Φ` (Theorem 3.3) and `Ψ` (Theorem 4.3) -/

section IteratedMaps

/-- Number of permutations in `Perm (Fin n)` strictly lexicographically larger than `ω`. -/
def lexAboveCard {n : ℕ} (ω : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun τ : Perm (Fin n) ↦ IsLexLt ω τ).card

/-- Number of permutations in `Perm (Fin n)` strictly lexicographically smaller than `ω`. -/
def lexBelowCard {n : ℕ} (ω : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun τ : Perm (Fin n) ↦ IsLexLt τ ω).card

/-- Applying `phi` strictly decreases `lexAboveCard`, giving termination of `forwardPhi`. -/
theorem lexAboveCard_phi_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    lexAboveCard (phi ω h) < lexAboveCard ω := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact isLexLt_trans (isLexLt_phi ω h) hτ
  · intro heq
    have hmem : phi ω h ∈ Finset.univ.filter fun τ : Perm (Fin n) ↦ IsLexLt ω τ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isLexLt_phi ω h⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact isLexLt_irrefl (phi ω h) hmem.2

/-- Applying `psi` strictly decreases `lexBelowCard`, giving termination of `backwardPsi`. -/
theorem lexBelowCard_psi_lt {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    lexBelowCard (psi ω h) < lexBelowCard ω := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact isLexLt_trans hτ (psi_isLexLt ω h)
  · intro heq
    have hmem : psi ω h ∈ Finset.univ.filter fun τ : Perm (Fin n) ↦ IsLexLt τ ω :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, psi_isLexLt ω h⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact isLexLt_irrefl (psi ω h) hmem.2

/-- Iterated forwards map `Φ`, applying `phi` repeatedly until `ω` avoids `4231`. -/
def forwardPhi {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  if h : ω.ContainsPattern perm4231 then
    forwardPhi (phi ω h)
  else ω
termination_by lexAboveCard ω
decreasing_by exact lexAboveCard_phi_lt ω h

/-- Fixed-point equation for `forwardPhi` when `ω` avoids `4231`. -/
theorem forwardPhi_of_avoids {n : ℕ} (ω : Perm (Fin n))
    (h : ω.AvoidsPattern perm4231) : forwardPhi ω = ω := by
  rw [forwardPhi, dite_eq_right (fun hc ↦ absurd hc h)]

/-- Recursive unfolding equation for `forwardPhi` when `ω` contains `4231`. -/
theorem forwardPhi_of_contains {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4231) :
    forwardPhi ω = forwardPhi (phi ω h) := by
  conv_lhs => rw [forwardPhi]
  rw [dite_eq_left h]

/-- `forwardPhi ω` always avoids `4231`. -/
theorem avoidsPattern_perm4231_forwardPhi {n : ℕ} (ω : Perm (Fin n)) :
    (forwardPhi ω).AvoidsPattern perm4231 := by
  induction hk : lexAboveCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h : ω.ContainsPattern perm4231
    · rw [forwardPhi_of_contains ω h]
      exact ih (lexAboveCard (phi ω h)) (hk ▸ lexAboveCard_phi_lt ω h) (phi ω h) rfl
    · rw [forwardPhi_of_avoids ω h]
      exact h

/-- Iterated backwards map `Ψ`, applying `psi` repeatedly until `ω` avoids `4321`. -/
def backwardPsi {n : ℕ} (ω : Perm (Fin n)) : Perm (Fin n) :=
  if h : ω.ContainsPattern perm4321 then
    backwardPsi (psi ω h)
  else ω
termination_by lexBelowCard ω
decreasing_by exact lexBelowCard_psi_lt ω h

/-- Fixed-point equation for `backwardPsi` when `ω` avoids `4321`. -/
theorem backwardPsi_of_avoids {n : ℕ} (ω : Perm (Fin n))
    (h : ω.AvoidsPattern perm4321) : backwardPsi ω = ω := by
  rw [backwardPsi, dite_eq_right (fun hc ↦ absurd hc h)]

/-- Recursive unfolding equation for `backwardPsi` when `ω` contains `4321`. -/
theorem backwardPsi_of_contains {n : ℕ} (ω : Perm (Fin n))
    (h : ω.ContainsPattern perm4321) :
    backwardPsi ω = backwardPsi (psi ω h) := by
  conv_lhs => rw [backwardPsi]
  rw [dite_eq_left h]

/-- `backwardPsi ω` always avoids `4321`. -/
theorem avoidsPattern_perm4321_backwardPsi {n : ℕ} (ω : Perm (Fin n)) :
    (backwardPsi ω).AvoidsPattern perm4321 := by
  induction hk : lexBelowCard ω using Nat.strong_induction_on generalizing ω with
  | _ k ih =>
    by_cases h : ω.ContainsPattern perm4321
    · rw [backwardPsi_of_contains ω h]
      exact ih (lexBelowCard (psi ω h)) (hk ▸ lexBelowCard_psi_lt ω h) (psi ω h) rfl
    · rw [backwardPsi_of_avoids ω h]
      exact h

end IteratedMaps

end Papers.arxiv_2608_21684
