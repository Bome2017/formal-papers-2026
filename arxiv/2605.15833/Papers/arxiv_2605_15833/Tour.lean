module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2605_15833.Defs

/-!
# Circular Intervals and DFS Tours of Spanning Trees

This module formalizes the Section 2 setup of Ivan Lahtin and Viktor Zamaraev,
*"Exploration of $k$-edge-deficient temporal graphs in linear time"* (`arXiv:2605.15833v1`):

* Cyclic state transitions `nextState`, `advanceState`, and forward circular distance `cdist` on
  `Fin N`.
* Circular closed intervals `[i, j]_↻` (`cicc`) and right-open circular intervals `[i, j)_↻`
  (`cico`) on `Fin N`, together with their distance characterizations, nesting properties for
  common endpoints, and interval splitting lemmas.
* `DFSTour T N`: a cyclic depth-first search tour `(v_1, ..., v_N)` of length `N = 2(n - 1)` on a
  spanning tree `T` that visits all vertices of `V`, steps along edges of `T`, and traverses each
  edge of `T` exactly twice (once in each direction).
* `exists_dfsTour`: constructive proof by tree-growing induction that every finite tree `T`
  on `n ≥ 2` vertices admits a `DFSTour T (2 * (n - 1))`.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph

variable {V : Type*}

/-! ### Cyclic State Arithmetic and Forward Circular Distance on `Fin N` -/

/-- Advance one step forward along the cycle `Fin N`: `q ↦ (q + 1) mod N`
(matching `(q mod N) + 1` in 1-indexed `[N]`; Section 2.1, p. 4). -/
def nextState {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩

theorem nextState_def {N : ℕ} (i : Fin N) :
    nextState i = ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp]
theorem nextState_val {N : ℕ} (i : Fin N) :
    (nextState i).1 = (i.1 + 1) % N := by rfl

/-- Advance `d` steps forward along the cycle `Fin N`: `q ↦ (q + d) mod N`. -/
def advanceState {N : ℕ} (i : Fin N) (d : ℕ) : Fin N :=
  ⟨(i.1 + d) % N, Nat.mod_lt _ i.pos⟩

theorem advanceState_def {N : ℕ} (i : Fin N) (d : ℕ) :
    advanceState i d = ⟨(i.1 + d) % N, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp]
theorem advanceState_val {N : ℕ} (i : Fin N) (d : ℕ) :
    (advanceState i d).1 = (i.1 + d) % N := by rfl

@[simp]
theorem advanceState_zero {N : ℕ} (i : Fin N) : advanceState i 0 = i := by
  ext
  simp [advanceState, Nat.mod_eq_of_lt i.2]

@[simp]
theorem advanceState_one {N : ℕ} (i : Fin N) : advanceState i 1 = nextState i := by rfl

theorem advanceState_add {N : ℕ} (i : Fin N) (d₁ d₂ : ℕ) :
    advanceState i (d₁ + d₂) = advanceState (advanceState i d₁) d₂ := by
  ext
  simp [advanceState, Nat.add_assoc]

theorem advanceState_succ {N : ℕ} (i : Fin N) (d : ℕ) :
    advanceState i (d + 1) = nextState (advanceState i d) :=
  advanceState_add i d 1

/-- The forward circular distance from `i` to `j` along the cycle `(0, 1, ..., N - 1, 0)`. -/
def cdist {N : ℕ} (i j : Fin N) : ℕ :=
  if i.1 ≤ j.1 then j.1 - i.1 else N - i.1 + j.1

theorem cdist_def {N : ℕ} (i j : Fin N) :
    cdist i j = if i.1 ≤ j.1 then j.1 - i.1 else N - i.1 + j.1 := by rfl

@[simp]
theorem cdist_self {N : ℕ} (i : Fin N) : cdist i i = 0 := by
  simp [cdist]

theorem cdist_lt {N : ℕ} (i j : Fin N) : cdist i j < N := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  dsimp [cdist]
  split_ifs <;> omega

theorem cdist_eq_zero_iff {N : ℕ} (i j : Fin N) : cdist i j = 0 ↔ i = j := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  constructor
  · intro h
    ext
    dsimp [cdist] at h
    split_ifs at h <;> omega
  · rintro rfl
    exact cdist_self i

theorem cdist_pos_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 0 < cdist i j :=
  Nat.pos_of_ne_zero (mt (cdist_eq_zero_iff i j).mp hij)

theorem advanceState_cdist {N : ℕ} (i j : Fin N) :
    advanceState i (cdist i j) = j := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  ext
  dsimp [advanceState, cdist]
  split_ifs with h
  · have : i.1 + (j.1 - i.1) = j.1 := by omega
    rw [this, Nat.mod_eq_of_lt hj]
  · have : i.1 + (N - i.1 + j.1) = j.1 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem cdist_advanceState {N : ℕ} (i : Fin N) {d : ℕ} (hd : d < N) :
    cdist i (advanceState i d) = d := by
  have hi : i.1 < N := i.2
  change (if i.1 ≤ (i.1 + d) % N then (i.1 + d) % N - i.1 else N - i.1 + (i.1 + d) % N) = d
  by_cases hwrap : i.1 + d < N
  · have hmod : (i.1 + d) % N = i.1 + d := Nat.mod_eq_of_lt hwrap
    rw [hmod]
    split_ifs <;> omega
  · have hmod : (i.1 + d) % N = i.1 + d - N := by
      have h1 : i.1 + d = (i.1 + d - N) + N := by omega
      have h2 : i.1 + d - N < N := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [hmod]
    split_ifs <;> omega

theorem cdist_advanceState_add_one {N : ℕ} (i j : Fin N)
    (h : cdist i j + 1 < N) :
    cdist i (nextState j) = cdist i j + 1 := by
  have h1 : nextState j = advanceState i (cdist i j + 1) := by
    rw [advanceState_succ, advanceState_cdist]
  rw [h1, cdist_advanceState i h]

/-- If `y` lies before `x` starting from `p`, and `x` lies strictly before `r` starting from `p`,
then starting from `r`, `y` is encountered before `x`. -/
theorem cdist_le_cdist_of_between {N : ℕ} (p y x r : Fin N)
    (hyx : cdist p y ≤ cdist p x) (hxr : cdist p x < cdist p r) :
    cdist r y ≤ cdist r x := by
  have hp : p.1 < N := p.2
  have hy : y.1 < N := y.2
  have hx : x.1 < N := x.2
  have hr : r.1 < N := r.2
  dsimp [cdist] at hyx hxr ⊢
  split_ifs at hyx hxr ⊢ <;> omega

/-! ### Circular Intervals `[i, j]_↻` and `[i, j)_↻` -/

/-- The closed circular interval `[i, j]_↻` consisting of all states encountered when moving
forward from `i` to `j` along the cycle `Fin N` (Section 2, p. 4). -/
def cicc {N : ℕ} (i j : Fin N) : Finset (Fin N) :=
  if i.1 ≤ j.1 then
    Finset.univ.filter fun x : Fin N => i.1 ≤ x.1 ∧ x.1 ≤ j.1
  else
    Finset.univ.filter fun x : Fin N => i.1 ≤ x.1 ∨ x.1 ≤ j.1

theorem cicc_def {N : ℕ} (i j : Fin N) :
    cicc i j =
      if i.1 ≤ j.1 then
        Finset.univ.filter fun x : Fin N => i.1 ≤ x.1 ∧ x.1 ≤ j.1
      else
        Finset.univ.filter fun x : Fin N => i.1 ≤ x.1 ∨ x.1 ≤ j.1 := by rfl

/-- The right-open circular interval `[i, j)_↻` obtained from `[i, j]_↻` by excluding its right
endpoint `j` (Section 2, p. 4). -/
def cico {N : ℕ} (i j : Fin N) : Finset (Fin N) :=
  cicc i j \ {j}

theorem cico_def {N : ℕ} (i j : Fin N) :
    cico i j = cicc i j \ {j} := by rfl

/-- Characterization of `[i, j]_↻` via forward circular distance from `i`:
`x ∈ [i, j]_↻ ↔ cdist i x ≤ cdist i j`. -/
theorem mem_cicc_iff_cdist_le {N : ℕ} {i j x : Fin N} :
    x ∈ cicc i j ↔ cdist i x ≤ cdist i j := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hx : x.1 < N := x.2
  dsimp [cicc, cdist]
  split_ifs <;> simp <;> omega

/-- Additivity of circular distance along `[i, j]_↻`: `x ∈ [i, j]_↻` if and only if
`cdist i x + cdist x j = cdist i j`. -/
theorem mem_cicc_iff_cdist_add {N : ℕ} {i j x : Fin N} :
    x ∈ cicc i j ↔ cdist i x + cdist x j = cdist i j := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hx : x.1 < N := x.2
  rw [mem_cicc_iff_cdist_le]
  dsimp [cdist]
  split_ifs <;> omega

/-- Characterization of `[i, j]_↻` via backward circular distance to `j`:
`x ∈ [i, j]_↻ ↔ cdist x j ≤ cdist i j`. -/
theorem mem_cicc_iff_cdist_right_le {N : ℕ} {i j x : Fin N} :
    x ∈ cicc i j ↔ cdist x j ≤ cdist i j := by
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hx : x.1 < N := x.2
  rw [mem_cicc_iff_cdist_le]
  dsimp [cdist]
  split_ifs <;> omega

theorem mem_cico_iff_cdist_lt {N : ℕ} {i j x : Fin N} :
    x ∈ cico i j ↔ cdist i x < cdist i j := by
  rw [cico, Finset.mem_sdiff, Finset.mem_singleton, mem_cicc_iff_cdist_le]
  constructor
  · rintro ⟨hle, hne⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hne
    rw [← advanceState_cdist i x, ← advanceState_cdist i j, heq]
  · intro hlt
    refine ⟨le_of_lt hlt, ?_⟩
    rintro rfl
    exact lt_irrefl _ hlt

@[simp]
theorem left_mem_cicc {N : ℕ} (i j : Fin N) : i ∈ cicc i j := by
  rw [mem_cicc_iff_cdist_le, cdist_self]
  exact Nat.zero_le _

@[simp]
theorem right_mem_cicc {N : ℕ} (i j : Fin N) : j ∈ cicc i j := by
  rw [mem_cicc_iff_cdist_le]

@[simp]
theorem cicc_self {N : ℕ} (i : Fin N) : cicc i i = {i} := by
  ext x
  rw [mem_cicc_iff_cdist_le, cdist_self, Nat.le_zero, cdist_eq_zero_iff, Finset.mem_singleton,
    eq_comm]

@[simp]
theorem cico_self {N : ℕ} (i : Fin N) : cico i i = ∅ := by
  simp [cico]

theorem left_mem_cico {N : ℕ} {i j : Fin N} (hij : i ≠ j) : i ∈ cico i j := by
  rw [cico, Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨left_mem_cicc i j, hij⟩

/-- Any two circular intervals `[i, j₁]_↻` and `[i, j₂]_↻` starting at the same point `i` are
nested according to `cdist i j₁ ≤ cdist i j₂`. -/
theorem cicc_subset_cicc_left_iff {N : ℕ} (i j₁ j₂ : Fin N) :
    cicc i j₁ ⊆ cicc i j₂ ↔ cdist i j₁ ≤ cdist i j₂ := by
  constructor
  · intro h
    have hj₁ := h (right_mem_cicc i j₁)
    rwa [mem_cicc_iff_cdist_le] at hj₁
  · intro h x hx
    rw [mem_cicc_iff_cdist_le] at hx ⊢
    exact le_trans hx h

/-- Any two circular intervals `[i₁, q]_↻` and `[i₂, q]_↻` ending at the same point `q` are
nested according to `cdist i₁ q ≤ cdist i₂ q` (used in Lemma 2.2 and Lemma 2.3). -/
theorem cicc_subset_cicc_right_iff {N : ℕ} (i₁ i₂ q : Fin N) :
    cicc i₁ q ⊆ cicc i₂ q ↔ cdist i₁ q ≤ cdist i₂ q := by
  constructor
  · intro h
    have hi₁ := h (left_mem_cicc i₁ q)
    rwa [mem_cicc_iff_cdist_right_le] at hi₁
  · intro h x hx
    rw [mem_cicc_iff_cdist_right_le] at hx ⊢
    exact le_trans hx h

/-- Any two circular intervals with a common right endpoint `q` are comparable under inclusion
(key fact in Lemma 2.2, `obs:diff-states`). -/
theorem cicc_subset_or_subset_of_same_right {N : ℕ} (i j q : Fin N) :
    cicc i q ⊆ cicc j q ∨ cicc j q ⊆ cicc i q := by
  rcases le_total (cdist i q) (cdist j q) with h | h
  · left
    exact (cicc_subset_cicc_right_iff i j q).mpr h
  · right
    exact (cicc_subset_cicc_right_iff j i q).mpr h

/-- Splitting a circular interval `[i, j]_↻` at an interior point `q ∈ [i, j]_↻`:
`[i, j]_↻ = [i, q]_↻ ∪ [q, j]_↻` (used in Lemma 2.3, `obs:1-state-3-agents`). -/
theorem cicc_eq_union_of_mem {N : ℕ} {i j q : Fin N} (hq : q ∈ cicc i j) :
    cicc i j = cicc i q ∪ cicc q j := by
  have hq_add : cdist i q + cdist q j = cdist i j := mem_cicc_iff_cdist_add.mp hq
  ext x
  rw [Finset.mem_union, mem_cicc_iff_cdist_le, mem_cicc_iff_cdist_le, mem_cicc_iff_cdist_right_le]
  have hi : i.1 < N := i.2
  have hj : j.1 < N := j.2
  have hq' : q.1 < N := q.2
  have hx : x.1 < N := x.2
  dsimp [cdist] at hq_add ⊢
  split_ifs at hq_add ⊢ <;> omega

/-- Image characterization of `[i, advanceState i m]_↻` for `m < N`:
`[i, advanceState i m]_↻` is the image of `Fin (m + 1)` under `d ↦ advanceState i d`, and has
cardinality `m + 1`. -/
theorem cicc_advanceState_eq_image {N : ℕ} (i : Fin N) {m : ℕ} (hm : m < N) :
    cicc i (advanceState i m) =
      Finset.univ.image (fun d : Fin (m + 1) => advanceState i d.1) := by
  ext x
  rw [mem_cicc_iff_cdist_le, cdist_advanceState i hm, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨⟨cdist i x, Nat.lt_succ_of_le hx⟩, Finset.mem_univ _, ?_⟩
    exact advanceState_cdist i x
  · rintro ⟨d, _, rfl⟩
    have hd : d.1 ≤ m := Nat.le_of_lt_succ d.2
    rw [cdist_advanceState i (lt_of_le_of_lt hd hm)]
    exact hd

theorem card_cicc_advanceState {N : ℕ} (i : Fin N) {m : ℕ} (hm : m < N) :
    (cicc i (advanceState i m)).card = m + 1 := by
  rw [cicc_advanceState_eq_image i hm, Finset.card_image_of_injective]
  · simp
  · intro d₁ d₂ h
    change advanceState i d₁.1 = advanceState i d₂.1 at h
    have hd₁ : d₁.1 < N := lt_of_lt_of_le d₁.2 hm
    have hd₂ : d₂.1 < N := lt_of_lt_of_le d₂.2 hm
    ext
    calc
      d₁.1 = cdist i (advanceState i d₁.1) := (cdist_advanceState i hd₁).symm
      _ = cdist i (advanceState i d₂.1) := by rw [h]
      _ = d₂.1 := cdist_advanceState i hd₂

/-- Containment of circular intervals: if `p ≠ q`, `q ∉ [p, a)_↻`, `q ∉ [a, b)_↻`, and
`p ∉ (a, b)_↻`, then `[a, b)_↻ ⊆ [p, q)_↻` (used in Lemma 2.8, `lem:visited-interval`). -/
theorem cico_subset_cico_of_between {N : ℕ} {p q a b : Fin N}
    (hpq : p ≠ q)
    (hpa : q ∉ cico p a)
    (hqab : q ∉ cico a b)
    (hpab : p = a ∨ p ∉ cico a b) :
    cico a b ⊆ cico p q := by
  intro x hx
  rw [mem_cico_iff_cdist_lt] at hx hpa hqab ⊢
  have h1 : cdist p a ≤ cdist p q := Nat.le_of_not_lt hpa
  have h2 : cdist a b ≤ cdist a q := Nat.le_of_not_lt hqab
  have h0 : 0 < cdist p q := cdist_pos_of_ne hpq
  have hp : p.1 < N := p.2
  have hq : q.1 < N := q.2
  have ha : a.1 < N := a.2
  have hb : b.1 < N := b.2
  have hx' : x.1 < N := x.2
  rcases hpab with rfl | hpa'
  · dsimp [cdist] at *
    split_ifs at * <;> omega
  · rw [mem_cico_iff_cdist_lt] at hpa'
    have h3 : cdist a b ≤ cdist a p := Nat.le_of_not_lt hpa'
    dsimp [cdist] at *
    split_ifs at * <;> omega

/-- If `M ⊆ Fin N` has at least two elements ordered increasingly by `m : Fin M.card ≃o M`, then
the right-open circular intervals `[m ℓ, m (nextState ℓ))_↻` cover all of `Fin N`
(used in Lemma 2.10, `lem:tuple-to-exploration`). -/
theorem exists_mem_cico_of_sorted {N : ℕ} {M : Finset (Fin N)} (hM : 2 ≤ M.card)
    (m : Fin M.card ≃o M) (x : Fin N) :
    ∃ ℓ : Fin M.card, x ∈ cico (m ℓ).1 (m (nextState ℓ)).1 := by
  let S : Finset (Fin M.card) := Finset.univ.filter fun ℓ => (m ℓ).1.1 ≤ x.1
  by_cases hS : S.Nonempty
  · let ℓ := S.max' hS
    have hℓ_mem : ℓ ∈ S := Finset.max'_mem S hS
    have hℓ_le : (m ℓ).1.1 ≤ x.1 := (Finset.mem_filter.mp hℓ_mem).2
    refine ⟨ℓ, ?_⟩
    rw [mem_cico_iff_cdist_lt]
    by_cases hlast : ℓ.1 + 1 < M.card
    · have hnext_val : (nextState ℓ).1 = ℓ.1 + 1 := by
        dsimp [nextState]
        exact Nat.mod_eq_of_lt hlast
      have hlt_idx : ℓ < nextState ℓ := by
        change ℓ.1 < (nextState ℓ).1
        omega
      have hnot_mem : nextState ℓ ∉ S := by
        intro hmem
        have hle := Finset.le_max' S (nextState ℓ) hmem
        exact not_lt_of_ge hle hlt_idx
      have hx_lt : x.1 < (m (nextState ℓ)).1.1 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_mem
        exact hnot_mem
      have hm_lt : (m ℓ).1 < (m (nextState ℓ)).1 :=
        Subtype.coe_lt_coe.mpr (m.strictMono hlt_idx)
      have hm_val : (m ℓ).1.1 < (m (nextState ℓ)).1.1 := hm_lt
      dsimp [cdist]
      split_ifs <;> omega
    · have hℓ_eq : ℓ.1 = M.card - 1 := by omega
      have hnext0 : nextState ℓ = ⟨0, by omega⟩ := by
        ext
        dsimp [nextState]
        have : ℓ.1 + 1 = M.card := by omega
        simp [this]
      have h0_lt : (⟨0, by omega⟩ : Fin M.card) < ℓ := by
        change 0 < ℓ.1
        omega
      have hm_lt : (m ⟨0, by omega⟩).1 < (m ℓ).1 :=
        Subtype.coe_lt_coe.mpr (m.strictMono h0_lt)
      have hm_val : (m ⟨0, by omega⟩).1.1 < (m ℓ).1.1 := hm_lt
      rw [hnext0]
      have h1 : (m ℓ).1.1 < N := (m ℓ).1.2
      have h2 : (m ⟨0, by omega⟩).1.1 < N := (m ⟨0, by omega⟩).1.2
      have h3 : x.1 < N := x.2
      dsimp [cdist]
      split_ifs <;> omega
  · let ℓ : Fin M.card := ⟨M.card - 1, by omega⟩
    have hall : ∀ k : Fin M.card, x.1 < (m k).1.1 := by
      intro k
      by_contra! hle
      exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩⟩
    have hnext0 : nextState ℓ = ⟨0, by omega⟩ := by
      ext
      dsimp [nextState, ℓ]
      have : M.card - 1 + 1 = M.card := by omega
      simp [this]
    have h0_lt : (⟨0, by omega⟩ : Fin M.card) < ℓ := by
      change 0 < M.card - 1
      omega
    have hm_lt : (m ⟨0, by omega⟩).1 < (m ℓ).1 :=
      Subtype.coe_lt_coe.mpr (m.strictMono h0_lt)
    have hx_lt : x.1 < (m ⟨0, by omega⟩).1.1 := hall ⟨0, by omega⟩
    have hm_val : (m ⟨0, by omega⟩).1.1 < (m ℓ).1.1 := hm_lt
    refine ⟨ℓ, ?_⟩
    rw [mem_cico_iff_cdist_lt, hnext0]
    have h1 : (m ℓ).1.1 < N := (m ℓ).1.2
    have h2 : (m ⟨0, by omega⟩).1.1 < N := (m ⟨0, by omega⟩).1.2
    have h3 : x.1 < N := x.2
    dsimp [cdist]
    split_ifs <;> omega

/-! ### DFS Tours of Spanning Trees -/

/-- A DFS tour of length `N` of a static graph `T` on vertex set `V` is a cyclic sequence of
vertices `(v_0, v_1, ..., v_{N-1})` such that:
1. `N > 0`,
2. consecutive vertices `(v_i, v_{(i+1) mod N})` are adjacent in `T`,
3. every vertex of `V` is visited at least once, and
4. every undirected edge of `T` is traversed at most twice along the tour (Section 2, p. 3). -/
structure DFSTour (T : SimpleGraph V) (N : ℕ) where
  /-- The tour has positive length `N > 0`. -/
  pos : 0 < N
  /-- The vertex `v_i` at state `i ∈ Fin N`. -/
  vertex : Fin N → V
  /-- Each tour step `e_i = {v_i, v_{i+1}}` is an edge of `T`. -/
  adj_next : ∀ i : Fin N, T.Adj (vertex i) (vertex (nextState i))
  /-- Every vertex in `V` appears along the tour. -/
  surjective : Function.Surjective vertex
  /-- Each edge `e` is traversed by at most two states `i ∈ Fin N`. -/
  card_filter_edge_le_two : ∀ e : Sym2 V,
    (@Finset.filter (Fin N) (fun i : Fin N => s(vertex i, vertex (nextState i)) = e)
      (Classical.decPred _) Finset.univ).card ≤ 2

namespace DFSTour

variable {T : SimpleGraph V} {N : ℕ}

/-- The undirected tour edge `e_i = {v_i, v_{i+1}}` traversed at state `i`. -/
def tourEdge (tour : DFSTour T N) (i : Fin N) : Sym2 V :=
  s(tour.vertex i, tour.vertex (nextState i))

theorem tourEdge_def (tour : DFSTour T N) (i : Fin N) :
    tour.tourEdge i = s(tour.vertex i, tour.vertex (nextState i)) := by rfl

theorem tourEdge_mem_edgeSet (tour : DFSTour T N) (i : Fin N) :
    tour.tourEdge i ∈ T.edgeSet :=
  tour.adj_next i

/-- If a snapshot `G` is `$k$-edge-deficient` with respect to `T`, then at most `2k` states
`i ∈ Fin N` have their tour edge `e_i` missing from `G` (used in the proof of Lemma 2.5,
`lem:agents-after-N-steps`, p. 5). -/
theorem card_missing_states_le_two_mul (tour : DFSTour T N)
    {k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdef : IsKEdgeDeficientSnapshot k T G) :
    (Finset.univ.filter fun i : Fin N =>
      ¬ G.Adj (tour.vertex i) (tour.vertex (nextState i))).card ≤ 2 * k := by
  classical
  let badStates : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N => ¬ G.Adj (tour.vertex i) (tour.vertex (nextState i))
  let badEdges : Finset (Sym2 V) := badStates.image tour.tourEdge
  have hbadEdges_sub : (badEdges : Set (Sym2 V)) ⊆ T.edgeSet \ G.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
    have hi' : ¬ G.Adj (tour.vertex i) (tour.vertex (nextState i)) :=
      (Finset.mem_filter.mp hi).2
    exact ⟨tour.tourEdge_mem_edgeSet i, hi'⟩
  have hbadEdges_card : badEdges.card ≤ k := by
    have hfin : (T.edgeSet \ G.edgeSet).Finite := by
      have : Finite V := Finite.of_surjective tour.vertex tour.surjective
      exact Set.toFinite _
    have hncard := Set.ncard_le_ncard hbadEdges_sub hfin
    rw [Set.ncard_coe_finset] at hncard
    exact le_trans hncard ((isKEdgeDeficientSnapshot_iff k T G).mp hdef)
  have hfiber : ∀ e ∈ badEdges,
      (badStates.filter fun i : Fin N => tour.tourEdge i = e).card ≤ 2 := by
    intro e _
    have hsub : (badStates.filter fun i : Fin N => tour.tourEdge i = e) ⊆
        @Finset.filter (Fin N) (fun i : Fin N => s(tour.vertex i, tour.vertex (nextState i)) = e)
          (Classical.decPred _) Finset.univ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    exact le_trans (Finset.card_le_card hsub) (tour.card_filter_edge_le_two e)
  calc
    badStates.card = ∑ e ∈ badStates.image tour.tourEdge,
        (badStates.filter fun i : Fin N => tour.tourEdge i = e).card :=
      Finset.card_eq_sum_card_image tour.tourEdge badStates
    _ ≤ ∑ _e ∈ badEdges, 2 := Finset.sum_le_sum hfiber
    _ = 2 * badEdges.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 hbadEdges_card

end DFSTour

/-! ### Constructive Existence of a DFS Tour on Any Finite Tree -/

/-- In a connected simple graph on a finite vertex type `V`, any nonempty proper subset `S` of
vertices has an edge connecting some vertex in `S` to some vertex outside `S`. -/
private theorem exists_adj_outside_of_connected [Fintype V]
    {T : SimpleGraph V} (hT : T.Connected) {S : Finset V}
    (hS_nonempty : S.Nonempty) (hS_lt : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
  classical
  have h_not_univ : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hS_lt
    exact lt_irrefl _ hS_lt
  obtain ⟨v₀, hv₀⟩ := hS_nonempty
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∉ S := by
    by_contra! h_all
    apply h_not_univ
    ext x
    simp [h_all x]
  obtain ⟨w⟩ := hT v₀ u₀
  have h_step : ∀ {a b : V} (p : T.Walk a b), a ∈ S → b ∉ S → ∃ x ∈ S, ∃ y ∉ S, T.Adj x y := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb
      exact (hb ha).elim
    | @cons a c b hadj p ih =>
      intro ha hb
      by_cases hc : c ∈ S
      · exact ih hc hb
      · exact ⟨a, ha, c, hc, hadj⟩
  exact h_step w hv₀ hu₀

/-- Every finite tree `T` on a type `V` with `2 ≤ Fintype.card V` admits a `DFSTour` of length
`N = 2 * (Fintype.card V - 1)` starting at any chosen root `r` (Section 2, p. 3). -/
theorem exists_dfsTour [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (r : V) :
    Nonempty (DFSTour T (2 * (Fintype.card V - 1))) := by
  classical
  -- Grow a connected subtree `S : Finset V` containing `r` from `m = 0` (`S = {r}`) up to
  -- `m = Fintype.card V - 1` (`S = Finset.univ`), maintaining a closed Eulerian dart tour `L`.
  have hGrow : ∀ m ≤ Fintype.card V - 1,
      ∃ (S : Finset V) (L : List (V × V)),
        r ∈ S ∧
        S.card = m + 1 ∧
        (∀ u ∈ S, ∀ v ∈ S, ∃ p : T.Walk u v, ∀ x ∈ p.support, x ∈ S) ∧
        L.length = 2 * m ∧
        L.Nodup ∧
        (∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ T.Adj p.1 p.2) ∧
        (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → (u, v) ∈ L) ∧
        (∀ p ∈ L.head?, p.1 = r) ∧
        (∀ p ∈ L.getLast?, p.2 = r) ∧
        List.IsChain (fun p₁ p₂ : V × V => p₁.2 = p₂.1) L := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨{r}, [], Finset.mem_singleton_self r, by simp, ?_, by simp, List.nodup_nil,
        by simp, ?_, by simp, by simp, List.IsChain.nil⟩
      · intro u hu v hv
        rw [Finset.mem_singleton] at hu hv
        subst hu hv
        exact ⟨Walk.nil, by simp⟩
      · intro u hu v hv hadj
        rw [Finset.mem_singleton] at hu hv
        subst hu hv
        exact (hadj.ne rfl).elim
    | succ m ih =>
      obtain ⟨S', L', hrS', hcard', hconn', hlen', hnodup', hmemS', hall', hhead', hlast',
        hchain'⟩ := ih (by omega)
      have hS'_lt : S'.card < Fintype.card V := by omega
      obtain ⟨w₀, hw₀S', u, hu_not_S', hadj_w₀u⟩ :=
        exists_adj_outside_of_connected hT.connected ⟨r, hrS'⟩ hS'_lt
      have hadj_uw₀ : T.Adj u w₀ := hadj_w₀u.symm
      have huw₀ : u ≠ w₀ := hadj_uw₀.ne
      -- Uniqueness of the neighbor `w₀ ∈ S'` of `u ∉ S'` in the tree `T`:
      have h_unique_nbr : ∀ z ∈ S', T.Adj u z → z = w₀ := by
        intro z hzS' hadj_uz
        obtain ⟨p_zw₀, hp_S'⟩ := hconn' z hzS' w₀ hw₀S'
        let q := p_zw₀.toPath
        have hq_S' : ∀ x ∈ q.1.support, x ∈ S' :=
          fun x hx => hp_S' x (Walk.support_toPath_subset_support p_zw₀ hx)
        have hu_not_q : u ∉ q.1.support := fun hu_q => hu_not_S' (hq_S' u hu_q)
        have hp1_isPath : (Walk.cons hadj_uz q.1).IsPath :=
          Walk.IsPath.cons q.2 hu_not_q
        have hp2_isPath : (Walk.cons hadj_uw₀ Walk.nil).IsPath := by
          refine Walk.IsPath.cons Walk.IsPath.nil ?_
          simp [huw₀]
        have h_uniq := (hT.existsUnique_path u w₀).unique hp1_isPath hp2_isPath
        have hsnd := congrArg Walk.snd h_uniq
        simpa using hsnd
      let S : Finset V := insert u S'
      have hrS : r ∈ S := Finset.mem_insert_of_mem hrS'
      have huS : u ∈ S := Finset.mem_insert_self u S'
      have hw₀S : w₀ ∈ S := Finset.mem_insert_of_mem hw₀S'
      have hcard : S.card = (m + 1) + 1 := by
        rw [Finset.card_insert_of_notMem hu_not_S', hcard']
      have hconn : ∀ a ∈ S, ∀ b ∈ S, ∃ p : T.Walk a b, ∀ x ∈ p.support, x ∈ S := by
        intro a ha b hb
        have step_from (x : V) (hx : x ∈ S) :
            ∃ p : T.Walk x w₀, ∀ z ∈ p.support, z ∈ S := by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · refine ⟨Walk.cons hadj_uw₀ Walk.nil, ?_⟩
            intro z hz
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact huS
            · exact hw₀S
          · obtain ⟨p, hp⟩ := hconn' x hx' w₀ hw₀S'
            exact ⟨p, fun z hz => Finset.mem_insert_of_mem (hp z hz)⟩
        obtain ⟨pa, hpa⟩ := step_from a ha
        obtain ⟨pb, hpb⟩ := step_from b hb
        refine ⟨pa.append pb.reverse, ?_⟩
        intro z hz
        rw [Walk.support_append] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hpa z h1
        · have h2' : z ∈ pb.reverse.support := List.mem_of_mem_tail h2
          rw [Walk.support_reverse, List.mem_reverse] at h2'
          exact hpb z h2'
      -- Now splice `[(w₀, u), (u, w₀)]` into `L'` at a visit to `w₀`.
      by_cases hm0 : m = 0
      · have hS' : S' = {r} := by
          have h1 : S'.card = 1 := by omega
          rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
          rw [hx, Finset.mem_singleton] at hrS'
          subst hrS'
          exact hx
        have hw₀r : w₀ = r := by simpa [hS'] using hw₀S'
        subst w₀ hm0
        have hur : u ≠ r := huw₀
        refine ⟨S, [(r, u), (u, r)], hrS, hcard, hconn, by simp, ?_, ?_, ?_,
          by simp, by simp, by simp⟩
        · simp [hur.symm]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hrS, huS, hadj_w₀u⟩
          · exact ⟨huS, hrS, hadj_uw₀⟩
        · intro a ha b hb hadj
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (hadj.ne rfl).elim
            · rw [hS', Finset.mem_singleton] at hb'
              subst hb'
              simp
          · rw [hS', Finset.mem_singleton] at ha'
            subst ha'
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · simp
            · rw [hS', Finset.mem_singleton] at hb'
              subst hb'
              exact (hadj.ne rfl).elim
      · have hL'_pos : 0 < L'.length := by omega
        have hL'_ne : L' ≠ [] := List.length_pos_iff_ne_nil.mp hL'_pos
        let lastP := L'.getLast hL'_ne
        have hlastP_snd : lastP.2 = r :=
          hlast' lastP (List.getLast?_eq_some_getLast hL'_ne)
        have hex_idx : ∃ k : Fin L'.length, (L'.get k).2 = w₀ := by
          by_cases hw₀r : w₀ = r
          · refine ⟨⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩, ?_⟩
            have hget : L'.get ⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩ = lastP := by
              dsimp [lastP]
              rw [List.getLast_eq_getElem]
            rw [hget, hlastP_snd, hw₀r]
          · obtain ⟨p_w₀r, hp_w₀r⟩ := hconn' w₀ hw₀S' r hrS'
            have hp_ne : ¬ p_w₀r.Nil := Walk.not_nil_of_ne hw₀r
            let prev := p_w₀r.snd
            have hadj_prev : T.Adj prev w₀ := (p_w₀r.adj_snd hp_ne).symm
            have hprev_mem : prev ∈ p_w₀r.support :=
              List.mem_of_mem_tail (Walk.snd_mem_tail_support hp_ne)
            have hprev_S' : prev ∈ S' := hp_w₀r prev hprev_mem
            have hmem_L' : (prev, w₀) ∈ L' := hall' prev hprev_S' w₀ hw₀S' hadj_prev
            rcases List.mem_iff_get.mp hmem_L' with ⟨k, hk⟩
            exact ⟨k, by rw [hk]⟩
        obtain ⟨k, hk⟩ := hex_idx
        let L₁ := L'.take (k.1 + 1)
        let L₂ := L'.drop (k.1 + 1)
        have hL'_split : L₁ ++ L₂ = L' := List.take_append_drop (k.1 + 1) L'
        let detour : List (V × V) := [(w₀, u), (u, w₀)]
        let L : List (V × V) := L₁ ++ detour ++ L₂
        have hL₁_pos : 0 < L₁.length := by
          have hk_lt : k.1 < L'.length := k.2
          simp only [L₁, List.length_take]
          omega
        have hL₁_ne : L₁ ≠ [] := List.length_pos_iff_ne_nil.mp hL₁_pos
        have hL₁_last : (L₁.getLast hL₁_ne).2 = w₀ := by
          have hk_lt : k.1 < L'.length := k.2
          have h1 : L₁.getLast hL₁_ne = L'.get k := by
            rw [List.getLast_eq_getElem]
            simp only [L₁, List.length_take, Nat.min_eq_left (by omega : k.1 + 1 ≤ L'.length),
              Nat.add_sub_cancel, List.getElem_take]
            rfl
          rw [h1, hk]
        refine ⟨S, L, hrS, hcard, hconn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hlen_sum : L₁.length + L₂.length = L'.length := by
            rw [← List.length_append, hL'_split]
          have hdet_len : detour.length = 2 := rfl
          have hL_len : L.length = (L₁ ++ detour).length + L₂.length :=
            List.length_append
          have hL₁_det_len : (L₁ ++ detour).length = L₁.length + detour.length :=
            List.length_append
          omega
        · have hnot1 : (w₀, u) ∉ L' := by
            intro hmem
            exact hu_not_S' (hmemS' _ hmem).2.1
          have hnot2 : (u, w₀) ∉ L' := by
            intro hmem
            exact hu_not_S' (hmemS' _ hmem).1
          have hdet_nodup : detour.Nodup := by
            simp [detour, huw₀.symm]
          have hperm : (L₁ ++ detour ++ L₂).Perm (detour ++ (L₁ ++ L₂)) := by
            simpa [List.append_assoc] using
              (List.perm_append_comm.append_right L₂).trans
                (by simp [List.append_assoc])
          rw [hperm.nodup_iff, hL'_split, List.nodup_append]
          refine ⟨hdet_nodup, hnodup', ?_⟩
          intro x hx y hy hxy
          subst hxy
          simp only [detour, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hnot1 hy
          · exact hnot2 hy
        · intro p hp
          simp only [L, detour, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (hp₁ | (rfl | rfl)) | hp₂
          · have hp' : p ∈ L' := by
              rw [← hL'_split, List.mem_append]
              exact Or.inl hp₁
            rcases hmemS' p hp' with ⟨h1, h2, h3⟩
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
          · exact ⟨hw₀S, huS, hadj_w₀u⟩
          · exact ⟨huS, hw₀S, hadj_uw₀⟩
          · have hp' : p ∈ L' := by
              rw [← hL'_split, List.mem_append]
              exact Or.inr hp₂
            rcases hmemS' p hp' with ⟨h1, h2, h3⟩
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
        · intro a ha b hb hadj
          simp only [L, detour, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (hadj.ne rfl).elim
            · have hbw₀ : b = w₀ := h_unique_nbr b hb' hadj
              subst hbw₀
              exact Or.inl (Or.inr (Or.inr rfl))
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · have haw₀ : a = w₀ := h_unique_nbr a ha' hadj.symm
              subst haw₀
              exact Or.inl (Or.inr (Or.inl rfl))
            · have hmem : (a, b) ∈ L₁ ++ L₂ := by
                rw [hL'_split]
                exact hall' a ha' b hb' hadj
              rcases List.mem_append.mp hmem with h1 | h2
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h2
        · intro p hp
          have hhead_eq : L.head? = L'.head? := by
            simp [L, List.append_assoc, List.head?_append_of_ne_nil L₁ hL₁_ne,
              ← hL'_split]
          rw [hhead_eq] at hp
          exact hhead' p hp
        · intro p hp
          by_cases hL₂_nil : L₂ = []
          · have hk_lt : k.1 < L'.length := k.2
            have hk_last : k.1 = L'.length - 1 := by
              have : L'.length ≤ k.1 + 1 := List.drop_eq_nil_iff.mp hL₂_nil
              omega
            have hw₀r : w₀ = r := by
              rw [← hk, ← hlastP_snd]
              dsimp [lastP]
              rw [List.getLast_eq_getElem]
              have hfin_eq : (⟨k.1, hk_lt⟩ : Fin L'.length) =
                  ⟨L'.length - 1, Nat.sub_lt hL'_pos Nat.one_pos⟩ := by
                ext
                exact hk_last
              exact congrArg Prod.snd (congrArg L'.get hfin_eq)
            have hp_eq : (u, w₀) = p := by
              simpa [L, detour, hL₂_nil] using hp
            rw [← hp_eq]
            exact hw₀r
          · have hlast_L : L.getLast? = L₂.getLast? :=
              List.getLast?_append_of_ne_nil (L₁ ++ detour) hL₂_nil
            have hlast_L' : L'.getLast? = L₂.getLast? := by
              rw [← hL'_split]
              exact List.getLast?_append_of_ne_nil L₁ hL₂_nil
            rw [hlast_L, ← hlast_L'] at hp
            exact hlast' p hp
        · rw [← hL'_split] at hchain'
          have hchain₁ : List.IsChain (fun p₁ p₂ : V × V => p₁.2 = p₂.1) L₁ :=
            hchain'.left_of_append
          have hchain₂ : List.IsChain (fun p₁ p₂ : V × V => p₁.2 = p₂.1) L₂ :=
            hchain'.right_of_append
          have hdet_chain : List.IsChain (fun p₁ p₂ : V × V => p₁.2 = p₂.1) detour := by
            simp [detour]
          have hL₁_det : List.IsChain (fun p₁ p₂ : V × V => p₁.2 = p₂.1) (L₁ ++ detour) := by
            rw [List.isChain_append]
            refine ⟨hchain₁, hdet_chain, ?_⟩
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast hL₁_ne, Option.mem_def, Option.some.injEq] at hx
            subst hx
            simp only [detour, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact hL₁_last
          rw [List.isChain_append]
          refine ⟨hL₁_det, hchain₂, ?_⟩
          intro x hx y hy
          have hx_eq : x = (u, w₀) := by
            simp [detour] at hx
            exact hx.symm
          subst hx_eq
          rw [List.isChain_append] at hchain'
          have hlink := hchain'.2.2 (L₁.getLast hL₁_ne)
            (List.getLast?_eq_some_getLast hL₁_ne) y hy
          rwa [hL₁_last] at hlink
  -- Evaluate `hGrow` at `m = Fintype.card V - 1`.
  obtain ⟨S, L, _, hScard, _, hlen, hnodup, hmem, hall, hhead, hlast, hchain⟩ :=
    hGrow (Fintype.card V - 1) (le_refl _)
  have hS_univ : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    omega
  let N := 2 * (Fintype.card V - 1)
  have hN_pos : 0 < N := by omega
  have hL_pos : 0 < L.length := by omega
  have hL_ne : L ≠ [] := List.length_pos_iff_ne_nil.mp hL_pos
  let getStep (i : Fin N) : V × V := L.get ⟨i.1, by omega⟩
  have hnext_fst : ∀ i : Fin N, (getStep i).2 = (getStep (nextState i)).1 := by
    intro i
    have hi : i.1 < N := i.2
    by_cases hlast_i : i.1 + 1 < N
    · have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt hlast_i
      have hchain_get := List.IsChain.getElem hchain i.1 (by omega)
      simpa [getStep, hmod] using hchain_get
    · have hi_eq : i.1 = L.length - 1 := by omega
      have hmod : (i.1 + 1) % N = 0 := by
        have : i.1 + 1 = N := by omega
        simp [this]
      have h1 : (getStep i).2 = r := by
        have hget : getStep i = L.getLast hL_ne := by
          dsimp [getStep]
          rw [List.getLast_eq_getElem]
          simp [hi_eq]
        rw [hget]
        exact hlast (L.getLast hL_ne) (List.getLast?_eq_some_getLast hL_ne)
      have h2 : (getStep (nextState i)).1 = r := by
        have hget : getStep (nextState i) = L.head hL_ne := by
          dsimp [getStep]
          rw [List.head_eq_getElem]
          simp [hmod]
        rw [hget]
        exact hhead (L.head hL_ne) (List.head?_eq_some_head hL_ne)
      exact h1.trans h2.symm
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨{
    pos := hN_pos
    vertex := fun i => (getStep i).1
    adj_next := fun i => by
      rw [← hnext_fst i]
      exact (hmem (getStep i) (List.get_mem L _)).2.2
    surjective := fun v => by
      obtain ⟨w, hadj⟩ : ∃ w, T.Adj v w := by
        obtain ⟨u, huv⟩ : ∃ u, u ≠ v := exists_ne v
        obtain ⟨p⟩ := hT.connected v u
        have hp : ¬ p.Nil := Walk.not_nil_of_ne huv.symm
        exact ⟨p.snd, p.adj_snd hp⟩
      have hvS : v ∈ S := by rw [hS_univ]; exact Finset.mem_univ v
      have hwS : w ∈ S := by rw [hS_univ]; exact Finset.mem_univ w
      have hmem_vw : (v, w) ∈ L := hall v hvS w hwS hadj
      rcases List.mem_iff_get.mp hmem_vw with ⟨k, hk⟩
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      change (L.get k).1 = v
      rw [hk]
    card_filter_edge_le_two := fun e => by
      induction e using Sym2.ind with
      | _ u v =>
        let S_e := @Finset.filter (Fin N)
          (fun i : Fin N => s((getStep i).1, (getStep (nextState i)).1) = s(u, v))
          (Classical.decPred _) Finset.univ
        have h_inj : ∀ i ∈ S_e, getStep i ∈ ({(u, v), (v, u)} : Finset (V × V)) := by
          intro i hi
          simp only [S_e, Finset.mem_filter, Finset.mem_univ, true_and, ← hnext_fst i,
            Sym2.eq_iff] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            exact Prod.ext h1 h2
          · right
            exact Prod.ext h1 h2
        have hstep_inj : Function.Injective getStep := by
          intro i₁ i₂ h
          have hk := (List.Nodup.get_inj_iff hnodup).mp h
          ext
          exact Fin.mk.inj_iff.mp hk
        have hcard_img : S_e.card = (S_e.image getStep).card :=
          (Finset.card_image_of_injective S_e hstep_inj).symm
        rw [hcard_img]
        have hsub : S_e.image getStep ⊆ ({(u, v), (v, u)} : Finset (V × V)) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact h_inj i hi
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  }⟩

end Papers.arxiv_2605_15833
