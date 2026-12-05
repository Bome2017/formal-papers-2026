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

public import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# Oriented Dutch Windmill Digraphs: Canonical Model and Adjacency Structure

Canonical formalization of the oriented Dutch windmill digraph $D_n^m$ on $m(n - 1) + 1$ vertices
and its adjacency structure from Sections 1--2 (`lines 306--380`) of C. Mendes Araújo, Faustino
Maciala, and Pedro Patrício, *Drazin inverses and walk structure of oriented Dutch windmill
graphs*, `arXiv:2603.15543v1` (`Oriented_Duch_Windmill.tex`).

The paper labels the vertices $\{1, \ldots, m(n - 1) + 1\}$ with central vertex $1$ and $m$
directed $n$-cycles $C^1, \ldots, C^m$ coalesced at $1$. We model the vertex set canonically on
`Fin (m * (n - 1) + 1)` via `Papers.arxiv_2603_15543.windmillCenter` (`0`, corresponding to paper
vertex $1$) and `Papers.arxiv_2603_15543.windmillPetalVertex m n k j`
(`k.1 * (n - 1) + j.1 + 1`, corresponding to paper vertex
$(k_{\mathrm{paper}} - 1)(n - 1) + (j.1 + 2)$), together with boundary helpers
`Papers.arxiv_2603_15543.petalStart` and `Papers.arxiv_2603_15543.petalEnd`, the vertex
decomposition equivalence `Papers.arxiv_2603_15543.windmillVertexEquiv`, and the canonical
digraph `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. Vertex degrees, petal cycles, and
isomorphic realizations are developed in `Papers.arxiv_2603_15543.Cycles`.

## Main declarations

- **Canonical vertex coordinates**: `Papers.arxiv_2603_15543.windmillCenter`,
  `Papers.arxiv_2603_15543.windmillPetalVertex`,
  `Papers.arxiv_2603_15543.windmillVertexEquiv`,
  `Papers.arxiv_2603_15543.sum_windmillVertices`, `Papers.arxiv_2603_15543.petalStart`,
  `Papers.arxiv_2603_15543.petalEnd`,
  `Papers.arxiv_2603_15543.eq_windmillCenter_or_exists_windmillPetalVertex`,
  `Papers.arxiv_2603_15543.windmillPetalVertex_oneBased`,
  `Papers.arxiv_2603_15543.eq_windmillCenter_or_exists_oneBased`.
- **Oriented Dutch windmill digraph & adjacency**:
  `Papers.arxiv_2603_15543.orientedDutchWindmill`,
  `Papers.arxiv_2603_15543.instDecidableRelOrientedDutchWindmillAdj`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj_center_left_iff`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj_center_right_iff`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj_petalVertex_left_iff`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj_petalVertex_right_iff`,
  `Papers.arxiv_2603_15543.orientedDutchWindmill_adj_petalVertex_iff`,
  `Papers.arxiv_2603_15543.existsUnique_adj_of_ne_center`,
  `Papers.arxiv_2603_15543.existsUnique_adj_to_ne_center`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 1 (`lines 306--316`) & Section 2 (`lines 366--380`): vertex set
    $\{1, \ldots, m(n - 1) + 1\}$ and directed arc set of $D_n^m$
    (`Papers.arxiv_2603_15543.windmillCenter`, `Papers.arxiv_2603_15543.windmillPetalVertex`,
    `Papers.arxiv_2603_15543.petalStart`, `Papers.arxiv_2603_15543.petalEnd`,
    `Papers.arxiv_2603_15543.windmillVertexEquiv`,
    `Papers.arxiv_2603_15543.orientedDutchWindmill`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Canonical Vertices and Coordinates -/

section Vertices

/-- The central vertex shared by all petals of the oriented Dutch windmill digraph $D_n^m$,
represented by `0 : Fin (m * (n - 1) + 1)` (corresponding to vertex $1$ in 1-based paper
notation). -/
@[expose] def windmillCenter (m n : ℕ) : Fin (m * (n - 1) + 1) := 0

/-- Definitional unfolding of `Papers.arxiv_2603_15543.windmillCenter`. -/
theorem windmillCenter_def (m n : ℕ) : windmillCenter m n = 0 := rfl

/-- The `ℕ`-value of `Papers.arxiv_2603_15543.windmillCenter m n` is `0`. -/
@[simp, grind =] theorem windmillCenter_val (m n : ℕ) : (windmillCenter m n).1 = 0 := rfl

/-- In 1-based paper coordinates, `Papers.arxiv_2603_15543.windmillCenter m n` has index `1`. -/
theorem windmillCenter_val_add_one (m n : ℕ) : (windmillCenter m n).1 + 1 = 1 := rfl

/-- A vertex equals `Papers.arxiv_2603_15543.windmillCenter m n` if and only if its `ℕ`-value
is `0`. -/
theorem eq_windmillCenter_iff_val_eq_zero {m n : ℕ} {v : Fin (m * (n - 1) + 1)} :
    v = windmillCenter m n ↔ v.1 = 0 :=
  Fin.ext_iff

/-- The `(j.1 + 1)`-th non-center vertex on petal `k` of the oriented Dutch windmill digraph,
located at `0`-based index `k.1 * (n - 1) + j.1 + 1` (corresponding to
$(k_{\mathrm{paper}} - 1)(n - 1) + (j.1 + 2)$ in 1-based paper notation). -/
@[expose] def windmillPetalVertex (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    Fin (m * (n - 1) + 1) :=
  ⟨k.1 * (n - 1) + j.1 + 1, by
    have h1 : k.1 * (n - 1) + j.1 < (k.1 + 1) * (n - 1) := by
      rw [Nat.add_one_mul]
      exact Nat.add_lt_add_left j.isLt _
    have h2 : (k.1 + 1) * (n - 1) ≤ m * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) k.isLt
    exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le h1 h2) 1⟩

/-- Definitional unfolding of `Papers.arxiv_2603_15543.windmillPetalVertex`. -/
theorem windmillPetalVertex_def (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    windmillPetalVertex m n k j =
      ⟨k.1 * (n - 1) + j.1 + 1, (windmillPetalVertex m n k j).isLt⟩ := rfl

/-- The `ℕ`-value of `Papers.arxiv_2603_15543.windmillPetalVertex m n k j` is
`k.1 * (n - 1) + j.1 + 1`. -/
@[simp, grind =] theorem windmillPetalVertex_val (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    (windmillPetalVertex m n k j).1 = k.1 * (n - 1) + j.1 + 1 := rfl

/-- In 1-based paper coordinates, `Papers.arxiv_2603_15543.windmillPetalVertex m n k j` has index
`k.1 * (n - 1) + (j.1 + 2)`. -/
theorem windmillPetalVertex_val_add_one (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    (windmillPetalVertex m n k j).1 + 1 = k.1 * (n - 1) + (j.1 + 2) := by
  rw [windmillPetalVertex_val]; omega

/-- Bridge between 1-based paper coordinates `(k - 1) * (n - 1) + ℓ` (with `1 ≤ k ≤ m` and
`2 ≤ ℓ ≤ n`) and `Papers.arxiv_2603_15543.windmillPetalVertex`. -/
theorem windmillPetalVertex_oneBased (m n k ℓ : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ m)
    (hℓ₁ : 2 ≤ ℓ) (hℓ₂ : ℓ ≤ n) :
    (windmillPetalVertex m n ⟨k - 1, by omega⟩ ⟨ℓ - 2, by omega⟩).1 + 1 =
      (k - 1) * (n - 1) + ℓ := by
  rw [windmillPetalVertex_val]; dsimp only; omega

/-- No petal vertex equals `Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[simp] theorem windmillPetalVertex_ne_center (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    windmillPetalVertex m n k j ≠ windmillCenter m n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [windmillPetalVertex_val, windmillCenter_val] at hv; omega

/-- `Papers.arxiv_2603_15543.windmillCenter m n` never equals any petal vertex. -/
@[simp] theorem center_ne_windmillPetalVertex (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    windmillCenter m n ≠ windmillPetalVertex m n k j :=
  (windmillPetalVertex_ne_center m n k j).symm

private lemma mul_add_lt_of_lt {d k₁ k₂ j₁ j₂ : ℕ} (hk : k₁ < k₂) (hj₁ : j₁ < d) :
    k₁ * d + j₁ < k₂ * d + j₂ := by
  have h1 : k₁ * d + j₁ < (k₁ + 1) * d := by rw [Nat.add_one_mul]; exact Nat.add_lt_add_left hj₁ _
  have h2 : (k₁ + 1) * d ≤ k₂ * d := Nat.mul_le_mul_right d hk
  omega

/-- Pairwise injectivity of `Papers.arxiv_2603_15543.windmillPetalVertex m n` in `(k, j)`. -/
theorem windmillPetalVertex_injective (m n : ℕ) :
    Injective (fun p : Fin m × Fin (n - 1) ↦ windmillPetalVertex m n p.1 p.2) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  have hv := congrArg Fin.val h
  simp only [windmillPetalVertex_val] at hv
  have hk : k₁.1 = k₂.1 := by
    rcases Nat.lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · exact absurd hv (Nat.ne_of_lt (Nat.add_lt_add_right (mul_add_lt_of_lt hlt j₁.isLt) 1))
    · exact heq
    · exact absurd hv.symm (Nat.ne_of_lt (Nat.add_lt_add_right (mul_add_lt_of_lt hgt j₂.isLt) 1))
  have hj : j₁.1 = j₂.1 := by rw [hk] at hv; omega
  exact Prod.ext (Fin.ext hk) (Fin.ext hj)

/-- Two petal vertices `windmillPetalVertex m n k₁ j₁` and `windmillPetalVertex m n k₂ j₂` are
equal if and only if `k₁ = k₂` and `j₁ = j₂`. -/
@[simp] theorem windmillPetalVertex_inj {m n : ℕ} {k₁ k₂ : Fin m} {j₁ j₂ : Fin (n - 1)} :
    windmillPetalVertex m n k₁ j₁ = windmillPetalVertex m n k₂ j₂ ↔ k₁ = k₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hp := @windmillPetalVertex_injective m n (k₁, j₁) (k₂, j₂) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every vertex of `Fin (m * (n - 1) + 1)` is either `Papers.arxiv_2603_15543.windmillCenter m n`
or a unique `Papers.arxiv_2603_15543.windmillPetalVertex m n k j`. -/
theorem eq_windmillCenter_or_exists_windmillPetalVertex (m n : ℕ)
    (v : Fin (m * (n - 1) + 1)) :
    v = windmillCenter m n ∨
      ∃ (k : Fin m) (j : Fin (n - 1)), v = windmillPetalVertex m n k j := by
  by_cases hv : v.1 = 0
  · exact Or.inl (Fin.ext hv)
  · right
    have hvlt : v.1 - 1 < m * (n - 1) := by omega
    have hpos : 0 < n - 1 := by
      by_contra h
      have hn0 : n - 1 = 0 := by omega
      have hm0 : m * (n - 1) = 0 := by rw [hn0, Nat.mul_zero]
      omega
    have hvlt' : v.1 - 1 < (n - 1) * m := Nat.lt_of_lt_of_eq hvlt (Nat.mul_comm m (n - 1))
    refine ⟨⟨(v.1 - 1) / (n - 1), Nat.div_lt_of_lt_mul hvlt'⟩,
      ⟨(v.1 - 1) % (n - 1), Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
    rw [windmillPetalVertex_val]; dsimp only
    have hdm : (v.1 - 1) / (n - 1) * (n - 1) + (v.1 - 1) % (n - 1) = v.1 - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (v.1 - 1) (n - 1)
    omega

/-- In 1-based coordinates, every vertex `v : Fin (m * (n - 1) + 1)` satisfies either
`v.1 + 1 = 1` or `v.1 + 1 = (k - 1) * (n - 1) + ℓ` with `1 ≤ k ≤ m` and `2 ≤ ℓ ≤ n`. -/
theorem eq_windmillCenter_or_exists_oneBased (m n : ℕ) (v : Fin (m * (n - 1) + 1)) :
    (v = windmillCenter m n ∧ v.1 + 1 = 1) ∨
      ∃ k ℓ : ℕ, 1 ≤ k ∧ k ≤ m ∧ 2 ≤ ℓ ∧ ℓ ≤ n ∧ v.1 + 1 = (k - 1) * (n - 1) + ℓ := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n v with rfl | ⟨k, j, rfl⟩
  · exact Or.inl ⟨rfl, windmillCenter_val_add_one m n⟩
  · have hn : 2 ≤ n := by have := j.isLt; omega
    refine Or.inr ⟨k.1 + 1, j.1 + 2, by omega, k.isLt, by omega, by omega, ?_⟩
    rw [windmillPetalVertex_val_add_one, Nat.add_sub_cancel]

/-- Canonical decomposition equivalence between `Fin (m * (n - 1) + 1)` and
`Option (Fin m × Fin (n - 1))`, sending `Papers.arxiv_2603_15543.windmillCenter m n` to `none` and
`Papers.arxiv_2603_15543.windmillPetalVertex m n k j` to `some (k, j)`. -/
@[expose] def windmillVertexEquiv (m n : ℕ) :
    Fin (m * (n - 1) + 1) ≃ Option (Fin m × Fin (n - 1)) where
  toFun v :=
    if hv : v.1 = 0 then none
    else
      let hlt : v.1 - 1 < m * (n - 1) := by omega
      let hlt' : v.1 - 1 < (n - 1) * m := Nat.lt_of_lt_of_eq hlt (Nat.mul_comm m (n - 1))
      let hpos : 0 < n - 1 := by
        by_contra h
        have hn0 : n - 1 = 0 := by omega
        have hm0 : m * (n - 1) = 0 := by rw [hn0, Nat.mul_zero]
        omega
      some (⟨(v.1 - 1) / (n - 1), Nat.div_lt_of_lt_mul hlt'⟩,
        ⟨(v.1 - 1) % (n - 1), Nat.mod_lt _ hpos⟩)
  invFun x := x.elim (windmillCenter m n) (fun p ↦ windmillPetalVertex m n p.1 p.2)
  left_inv v := by
    by_cases hv : v.1 = 0
    · simp [hv, Fin.ext_iff]
    · simp only [hv, ↓reduceDIte, Option.elim_some]
      apply Fin.ext
      rw [windmillPetalVertex_val]; dsimp only
      have hdm : (v.1 - 1) / (n - 1) * (n - 1) + (v.1 - 1) % (n - 1) = v.1 - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (v.1 - 1) (n - 1)
      omega
  right_inv
    | none => by simp [windmillCenter_val]
    | some ⟨k, j⟩ => by
      have hne : (windmillPetalVertex m n k j).1 ≠ 0 := by simp
      have hpos : 0 < n - 1 := (Nat.zero_le j.1).trans_lt j.isLt
      dsimp only [Option.elim]
      split_ifs with h0
      · exact absurd h0 hne
      simp only [windmillPetalVertex_val, Nat.add_sub_cancel]
      have hdiv : (k.1 * (n - 1) + j.1) / (n - 1) = k.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (k.1 * (n - 1) + j.1) % (n - 1) = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      exact congrArg some (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))

/-- `Papers.arxiv_2603_15543.windmillVertexEquiv` maps `windmillCenter m n` to `none`. -/
@[simp] theorem windmillVertexEquiv_apply_center (m n : ℕ) :
    windmillVertexEquiv m n (windmillCenter m n) = none :=
  (windmillVertexEquiv m n).apply_symm_apply none

/-- `Papers.arxiv_2603_15543.windmillVertexEquiv` maps `windmillPetalVertex m n k j` to
`some (k, j)`. -/
@[simp] theorem windmillVertexEquiv_apply_petalVertex (m n : ℕ) (k : Fin m)
    (j : Fin (n - 1)) :
    windmillVertexEquiv m n (windmillPetalVertex m n k j) = some (k, j) :=
  (windmillVertexEquiv m n).apply_symm_apply (some (k, j))

/-- `(windmillVertexEquiv m n).symm none` equals `Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[simp] theorem windmillVertexEquiv_symm_apply_none (m n : ℕ) :
    (windmillVertexEquiv m n).symm none = windmillCenter m n := rfl

/-- `(windmillVertexEquiv m n).symm (some p)` equals `windmillPetalVertex m n p.1 p.2`. -/
@[simp] theorem windmillVertexEquiv_symm_apply_some (m n : ℕ) (p : Fin m × Fin (n - 1)) :
    (windmillVertexEquiv m n).symm (some p) = windmillPetalVertex m n p.1 p.2 := rfl

/-- Evaluation of `(windmillVertexEquiv m n).symm` via `Option.elim`. -/
theorem windmillVertexEquiv_symm_apply (m n : ℕ) (x : Option (Fin m × Fin (n - 1))) :
    (windmillVertexEquiv m n).symm x =
      x.elim (windmillCenter m n) (fun p ↦ windmillPetalVertex m n p.1 p.2) := by cases x <;> rfl

/-- `windmillVertexEquiv m n v = none` if and only if `v = windmillCenter m n`. -/
theorem windmillVertexEquiv_apply_eq_none_iff {m n : ℕ} {v : Fin (m * (n - 1) + 1)} :
    windmillVertexEquiv m n v = none ↔ v = windmillCenter m n :=
  (windmillVertexEquiv m n).eq_symm_apply.symm

/-- `windmillVertexEquiv m n v = some (k, j)` if and only if `v = windmillPetalVertex m n k j`. -/
theorem windmillVertexEquiv_apply_eq_some_iff {m n : ℕ} {v : Fin (m * (n - 1) + 1)}
    {k : Fin m} {j : Fin (n - 1)} :
    windmillVertexEquiv m n v = some (k, j) ↔ v = windmillPetalVertex m n k j :=
  (windmillVertexEquiv m n).eq_symm_apply.symm

/-- Decomposition of a sum over `Fin (m * (n - 1) + 1)` into the central vertex and the
double sum over petals and petal positions. -/
theorem sum_windmillVertices {α : Type*} [AddCommMonoid α] (m n : ℕ)
    (f : Fin (m * (n - 1) + 1) → α) :
    ∑ v : Fin (m * (n - 1) + 1), f v =
      f (windmillCenter m n) +
        ∑ k : Fin m, ∑ j : Fin (n - 1), f (windmillPetalVertex m n k j) := by
  rw [← (windmillVertexEquiv m n).symm.sum_comp, Fintype.sum_option, Fintype.sum_prod_type]; simp

/-- The first non-center vertex on petal `k` (following `windmillCenter m n`),
corresponding to $(k_{\mathrm{paper}} - 1)(n - 1) + 2$ in 1-based paper notation. -/
@[expose] def petalStart (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) : Fin (m * (n - 1) + 1) :=
  windmillPetalVertex m n k ⟨0, Nat.sub_pos_of_lt hn⟩

/-- Definitional unfolding of `Papers.arxiv_2603_15543.petalStart`. -/
theorem petalStart_def (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalStart m n hn k = windmillPetalVertex m n k ⟨0, Nat.sub_pos_of_lt hn⟩ := rfl

/-- The `ℕ`-value of `Papers.arxiv_2603_15543.petalStart m n hn k` is `k.1 * (n - 1) + 1`. -/
@[simp, grind =] theorem petalStart_val (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (petalStart m n hn k).1 = k.1 * (n - 1) + 1 := rfl

/-- In 1-based paper coordinates, `Papers.arxiv_2603_15543.petalStart m n hn k` has index
`k.1 * (n - 1) + 2`. -/
theorem petalStart_val_add_one (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (petalStart m n hn k).1 + 1 = k.1 * (n - 1) + 2 := by
  rw [petalStart_val]

@[simp] theorem petalStart_ne_center (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalStart m n hn k ≠ windmillCenter m n :=
  windmillPetalVertex_ne_center m n k ⟨0, Nat.sub_pos_of_lt hn⟩

@[simp] theorem center_ne_petalStart (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    windmillCenter m n ≠ petalStart m n hn k :=
  (petalStart_ne_center m n hn k).symm

/-- `Papers.arxiv_2603_15543.petalStart m n hn` is injective in the petal index `k`. -/
theorem petalStart_injective (m n : ℕ) (hn : 2 ≤ n) : Injective (petalStart m n hn) := by
  intro k₁ k₂ h
  rw [petalStart_def, petalStart_def, windmillPetalVertex_inj] at h; exact h.1

@[simp] theorem petalStart_inj {m n : ℕ} {hn : 2 ≤ n} {k₁ k₂ : Fin m} :
    petalStart m n hn k₁ = petalStart m n hn k₂ ↔ k₁ = k₂ :=
  (petalStart_injective m n hn).eq_iff

@[simp] theorem petalStart_eq_windmillPetalVertex_iff {m n : ℕ} {hn : 2 ≤ n}
    {k₁ k₂ : Fin m} {j : Fin (n - 1)} :
    petalStart m n hn k₁ = windmillPetalVertex m n k₂ j ↔ k₁ = k₂ ∧ j.1 = 0 := by
  rw [petalStart_def, windmillPetalVertex_inj,
    and_congr_right fun _ ↦ ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩]

@[simp] theorem windmillPetalVertex_eq_petalStart_iff {m n : ℕ} {hn : 2 ≤ n}
    {k₁ k₂ : Fin m} {j : Fin (n - 1)} :
    windmillPetalVertex m n k₂ j = petalStart m n hn k₁ ↔ k₂ = k₁ ∧ j.1 = 0 := by
  rw [eq_comm, petalStart_eq_windmillPetalVertex_iff, eq_comm (a := k₁) (b := k₂)]

/-- The last non-center vertex on petal `k` (preceding `windmillCenter m n`),
corresponding to $(k_{\mathrm{paper}} - 1)(n - 1) + n$ in 1-based paper notation. -/
@[expose] def petalEnd (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) : Fin (m * (n - 1) + 1) :=
  windmillPetalVertex m n k ⟨n - 2, Nat.sub_lt_self Nat.zero_lt_one (Nat.sub_pos_of_lt hn)⟩

/-- Definitional unfolding of `Papers.arxiv_2603_15543.petalEnd`. -/
theorem petalEnd_def (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalEnd m n hn k =
      windmillPetalVertex m n k ⟨n - 2, Nat.sub_lt_self Nat.zero_lt_one (Nat.sub_pos_of_lt hn)⟩ :=
  rfl

/-- The `ℕ`-value of `Papers.arxiv_2603_15543.petalEnd m n hn k` is
`k.1 * (n - 1) + (n - 1)`. -/
@[simp, grind =] theorem petalEnd_val (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (petalEnd m n hn k).1 = k.1 * (n - 1) + (n - 1) := by
  rw [petalEnd_def, windmillPetalVertex_val]; dsimp only; omega

/-- In 1-based paper coordinates, `Papers.arxiv_2603_15543.petalEnd m n hn k` has index
`k.1 * (n - 1) + n`. -/
theorem petalEnd_val_add_one (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (petalEnd m n hn k).1 + 1 = k.1 * (n - 1) + n := by
  rw [petalEnd_val]; omega

@[simp] theorem petalEnd_ne_center (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalEnd m n hn k ≠ windmillCenter m n :=
  windmillPetalVertex_ne_center m n k _

@[simp] theorem center_ne_petalEnd (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    windmillCenter m n ≠ petalEnd m n hn k :=
  (petalEnd_ne_center m n hn k).symm

/-- `Papers.arxiv_2603_15543.petalEnd m n hn` is injective in the petal index `k`. -/
theorem petalEnd_injective (m n : ℕ) (hn : 2 ≤ n) : Injective (petalEnd m n hn) := by
  intro k₁ k₂ h
  rw [petalEnd_def, petalEnd_def, windmillPetalVertex_inj] at h; exact h.1

@[simp] theorem petalEnd_inj {m n : ℕ} {hn : 2 ≤ n} {k₁ k₂ : Fin m} :
    petalEnd m n hn k₁ = petalEnd m n hn k₂ ↔ k₁ = k₂ :=
  (petalEnd_injective m n hn).eq_iff

@[simp] theorem petalEnd_eq_windmillPetalVertex_iff {m n : ℕ} {hn : 2 ≤ n}
    {k₁ k₂ : Fin m} {j : Fin (n - 1)} :
    petalEnd m n hn k₁ = windmillPetalVertex m n k₂ j ↔ k₁ = k₂ ∧ j.1 + 2 = n := by
  rw [petalEnd_def, windmillPetalVertex_inj, and_congr_right fun _ ↦ Fin.ext_iff]
  dsimp only; omega

@[simp] theorem windmillPetalVertex_eq_petalEnd_iff {m n : ℕ} {hn : 2 ≤ n}
    {k₁ k₂ : Fin m} {j : Fin (n - 1)} :
    windmillPetalVertex m n k₂ j = petalEnd m n hn k₁ ↔ k₂ = k₁ ∧ j.1 + 2 = n := by
  rw [eq_comm, petalEnd_eq_windmillPetalVertex_iff, eq_comm (a := k₁) (b := k₂)]

/-- `petalStart m n hn k₁ = petalEnd m n hn k₂` if and only if `k₁ = k₂` and `n = 2`. -/
theorem petalStart_eq_petalEnd_iff {m n : ℕ} {hn : 2 ≤ n} {k₁ k₂ : Fin m} :
    petalStart m n hn k₁ = petalEnd m n hn k₂ ↔ k₁ = k₂ ∧ n = 2 := by
  rw [petalStart_def, petalEnd_def, windmillPetalVertex_inj, and_congr_right fun _ ↦ Fin.ext_iff]
  dsimp only; omega

/-- When `3 ≤ n`, the start and end vertices of petals are always distinct. -/
theorem petalStart_ne_petalEnd {m n : ℕ} (hn : 3 ≤ n) (k₁ k₂ : Fin m) :
    petalStart m n (by omega) k₁ ≠ petalEnd m n (by omega) k₂ := by
  rw [ne_eq, petalStart_eq_petalEnd_iff]; omega

end Vertices

/-! ### Oriented Dutch Windmill Digraph and Adjacency API -/

section WindmillDigraph

/-- The oriented Dutch windmill digraph $D_n^m$ on `Fin (m * (n - 1) + 1)` obtained by coalescing
$m$ directed $n$-cycles at `Papers.arxiv_2603_15543.windmillCenter m n`. -/
@[expose] def orientedDutchWindmill (m n : ℕ) : Digraph (Fin (m * (n - 1) + 1)) where
  Adj u v :=
    (u.1 = 0 ∧ ∃ k : Fin m, 2 ≤ n ∧ v.1 = k.1 * (n - 1) + 1) ∨
    (∃ k : Fin m, ∃ j : Fin n,
      1 ≤ j.1 ∧ j.1 + 1 < n ∧ u.1 = k.1 * (n - 1) + j.1 ∧ v.1 = u.1 + 1) ∨
    (∃ k : Fin m, 2 ≤ n ∧ u.1 = k.1 * (n - 1) + (n - 1) ∧ v.1 = 0)

/-- Constructive decidability of adjacency in `Papers.arxiv_2603_15543.orientedDutchWindmill m n`.
-/
instance instDecidableRelOrientedDutchWindmillAdj (m n : ℕ) :
    DecidableRel (orientedDutchWindmill m n).Adj := fun u v ↦ by
  unfold orientedDutchWindmill
  dsimp only
  infer_instance

/-- Definitional unfolding of `Papers.arxiv_2603_15543.orientedDutchWindmill`. -/
theorem orientedDutchWindmill_def (m n : ℕ) :
    orientedDutchWindmill m n =
      { Adj := fun u v ↦
          (u.1 = 0 ∧ ∃ k : Fin m, 2 ≤ n ∧ v.1 = k.1 * (n - 1) + 1) ∨
          (∃ k : Fin m, ∃ j : Fin n,
            1 ≤ j.1 ∧ j.1 + 1 < n ∧ u.1 = k.1 * (n - 1) + j.1 ∧ v.1 = u.1 + 1) ∨
          (∃ k : Fin m, 2 ≤ n ∧ u.1 = k.1 * (n - 1) + (n - 1) ∧ v.1 = 0) } := rfl

/-- Adjacency characterization for `Papers.arxiv_2603_15543.orientedDutchWindmill m n`. -/
@[grind =] theorem orientedDutchWindmill_adj {m n : ℕ} {u v : Fin (m * (n - 1) + 1)} :
    (orientedDutchWindmill m n).Adj u v ↔
      (u.1 = 0 ∧ ∃ k : Fin m, 2 ≤ n ∧ v.1 = k.1 * (n - 1) + 1) ∨
      (∃ k : Fin m, ∃ j : Fin n,
        1 ≤ j.1 ∧ j.1 + 1 < n ∧ u.1 = k.1 * (n - 1) + j.1 ∧ v.1 = u.1 + 1) ∨
      (∃ k : Fin m, 2 ≤ n ∧ u.1 = k.1 * (n - 1) + (n - 1) ∧ v.1 = 0) := .rfl

/-- `windmillCenter m n` has no self-loop in `orientedDutchWindmill m n`. -/
@[simp] theorem orientedDutchWindmill_adj_center_center (m n : ℕ) :
    ¬ (orientedDutchWindmill m n).Adj (windmillCenter m n) (windmillCenter m n) := by
  rw [orientedDutchWindmill_adj]
  rintro (⟨_, k, hn, hv⟩ | ⟨k, j, hj₁, hj₂, hu, hv⟩ | ⟨k, hn, hu, _⟩)
  · simp only [windmillCenter_val] at hv; omega
  · simp only [windmillCenter_val] at hv; omega
  · simp only [windmillCenter_val] at hu; have hpos := Nat.sub_pos_of_lt hn; nlinarith [k.isLt]

/-- Characterization of outgoing arcs from `Papers.arxiv_2603_15543.windmillCenter m n`. -/
theorem orientedDutchWindmill_adj_center_left_iff {m n : ℕ} {v : Fin (m * (n - 1) + 1)} :
    (orientedDutchWindmill m n).Adj (windmillCenter m n) v ↔
      ∃ (hn : 2 ≤ n) (k : Fin m), v = petalStart m n hn k := by
  rw [orientedDutchWindmill_adj]
  refine ⟨?_, fun ⟨hn, k, h⟩ ↦ h ▸ Or.inl ⟨windmillCenter_val m n, k, hn, petalStart_val m n hn k⟩⟩
  rintro (⟨_, k, hn, hv⟩ | ⟨k, j, _, _, hu, _⟩ | ⟨k, hn, hu, _⟩)
  · exact ⟨hn, k, Fin.ext (hv.trans (petalStart_val m n hn k).symm)⟩
  · simp only [windmillCenter_val] at hu; omega
  · simp only [windmillCenter_val] at hu; have hpos := Nat.sub_pos_of_lt hn; nlinarith

/-- Characterization of incoming arcs to `Papers.arxiv_2603_15543.windmillCenter m n`. -/
theorem orientedDutchWindmill_adj_center_right_iff {m n : ℕ} {u : Fin (m * (n - 1) + 1)} :
    (orientedDutchWindmill m n).Adj u (windmillCenter m n) ↔
      ∃ (hn : 2 ≤ n) (k : Fin m), u = petalEnd m n hn k := by
  rw [orientedDutchWindmill_adj]
  refine ⟨?_, fun ⟨hn, k, h⟩ ↦
    h ▸ Or.inr (Or.inr ⟨k, hn, petalEnd_val m n hn k, windmillCenter_val m n⟩)⟩
  rintro (⟨_, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨k, hn, hu, _⟩)
  · simp only [windmillCenter_val] at hv; omega
  · simp only [windmillCenter_val] at hv; omega
  · exact ⟨hn, k, Fin.ext (hu.trans (petalEnd_val m n hn k).symm)⟩

/-- There is a directed arc from `windmillCenter m n` to `petalStart m n hn k`. -/
@[simp] theorem orientedDutchWindmill_adj_center_petalStart (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (orientedDutchWindmill m n).Adj (windmillCenter m n) (petalStart m n hn k) :=
  orientedDutchWindmill_adj_center_left_iff.mpr ⟨hn, k, rfl⟩

/-- There is a directed arc from `petalEnd m n hn k` to `windmillCenter m n`. -/
@[simp] theorem orientedDutchWindmill_adj_petalEnd_center (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (orientedDutchWindmill m n).Adj (petalEnd m n hn k) (windmillCenter m n) :=
  orientedDutchWindmill_adj_center_right_iff.mpr ⟨hn, k, rfl⟩

/-- `windmillCenter m n` is adjacent to `windmillPetalVertex m n k j` iff `j.1 = 0`. -/
@[simp] theorem orientedDutchWindmill_adj_center_petalVertex_iff (m n : ℕ) (k : Fin m)
    (j : Fin (n - 1)) :
    (orientedDutchWindmill m n).Adj (windmillCenter m n) (windmillPetalVertex m n k j) ↔
      j.1 = 0 := by
  rw [orientedDutchWindmill_adj_center_left_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ((windmillPetalVertex_eq_petalStart_iff).mp h).2, fun hj ↦ ?_⟩
  have hn : 2 ≤ n := by have := j.isLt; omega
  exact ⟨hn, k, (windmillPetalVertex_eq_petalStart_iff (hn := hn)).mpr ⟨rfl, hj⟩⟩

/-- `windmillPetalVertex m n k j` is adjacent to `windmillCenter m n` iff `j.1 + 2 = n`. -/
@[simp] theorem orientedDutchWindmill_adj_petalVertex_center_iff (m n : ℕ) (k : Fin m)
    (j : Fin (n - 1)) :
    (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k j) (windmillCenter m n) ↔
      j.1 + 2 = n := by
  rw [orientedDutchWindmill_adj_center_right_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ((windmillPetalVertex_eq_petalEnd_iff).mp h).2, fun hj ↦ ?_⟩
  have hn : 2 ≤ n := by omega
  exact ⟨hn, k, (windmillPetalVertex_eq_petalEnd_iff (hn := hn)).mpr ⟨rfl, hj⟩⟩

/-- Characterization of outgoing arcs from `Papers.arxiv_2603_15543.windmillPetalVertex m n k j`.
-/
theorem orientedDutchWindmill_adj_petalVertex_left_iff {m n : ℕ} {k : Fin m} {j : Fin (n - 1)}
    {v : Fin (m * (n - 1) + 1)} :
    (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k j) v ↔
      (j.1 + 1 = n - 1 ∧ v = windmillCenter m n) ∨
        (∃ j' : Fin (n - 1), j'.1 = j.1 + 1 ∧ v = windmillPetalVertex m n k j') := by
  rw [orientedDutchWindmill_adj]
  constructor
  · rintro (⟨hu, _⟩ | ⟨k', i, hi₁, hi₂, hu, hv⟩ | ⟨k', hn, hu, hv⟩)
    · simp only [windmillPetalVertex_val] at hu; omega
    · right
      simp only [windmillPetalVertex_val] at hu
      have hmk : windmillPetalVertex m n k j = windmillPetalVertex m n k' ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by simp only [windmillPetalVertex_val]; omega)
      obtain ⟨rfl, hj_eq⟩ := windmillPetalVertex_inj.mp hmk
      have hj_val : j.1 = i.1 - 1 := congrArg Fin.val hj_eq
      refine ⟨⟨j.1 + 1, by omega⟩, rfl, Fin.ext ?_⟩
      simp only [hv, hu, windmillPetalVertex_val]; omega
    · left
      simp only [windmillPetalVertex_val] at hu
      have hmk : windmillPetalVertex m n k j = windmillPetalVertex m n k' ⟨n - 2, by omega⟩ :=
        Fin.ext (by simp only [windmillPetalVertex_val]; omega)
      obtain ⟨rfl, hj_eq⟩ := windmillPetalVertex_inj.mp hmk
      have hj_val : j.1 = n - 2 := congrArg Fin.val hj_eq
      exact ⟨by omega, Fin.ext hv⟩
  · rintro (⟨hj, rfl⟩ | ⟨j', hj', rfl⟩)
    · refine Or.inr (Or.inr ⟨k, by have := j.isLt; omega, ?_, windmillCenter_val m n⟩)
      rw [windmillPetalVertex_val]; omega
    · have hj_lt : j.1 + 1 < n - 1 := by rw [← hj']; exact j'.isLt
      let i : Fin n := ⟨j.1 + 1, by omega⟩
      refine Or.inr (Or.inl ⟨k, i, by dsimp [i]; omega, by dsimp [i]; omega, ?_, ?_⟩)
      · rw [windmillPetalVertex_val]; rfl
      · rw [windmillPetalVertex_val, windmillPetalVertex_val, hj']; omega

/-- Characterization of incoming arcs to `Papers.arxiv_2603_15543.windmillPetalVertex m n r j'`.
-/
theorem orientedDutchWindmill_adj_petalVertex_right_iff {m n : ℕ} {r : Fin m} {j' : Fin (n - 1)}
    {u : Fin (m * (n - 1) + 1)} :
    (orientedDutchWindmill m n).Adj u (windmillPetalVertex m n r j') ↔
      (j'.1 = 0 ∧ u = windmillCenter m n) ∨
        (∃ j : Fin (n - 1), j'.1 = j.1 + 1 ∧ u = windmillPetalVertex m n r j) := by
  rw [orientedDutchWindmill_adj]
  constructor
  · rintro (⟨hu, k, hn, hv⟩ | ⟨k, i, hi₁, hi₂, hu, hv⟩ | ⟨_, _, _, hv⟩)
    · left
      simp only [windmillPetalVertex_val] at hv
      have hmk : windmillPetalVertex m n r j' = windmillPetalVertex m n k ⟨0, by omega⟩ :=
        Fin.ext (by simp only [windmillPetalVertex_val]; omega)
      obtain ⟨rfl, hj_eq⟩ := windmillPetalVertex_inj.mp hmk
      exact ⟨congrArg Fin.val hj_eq, Fin.ext hu⟩
    · right
      simp only [windmillPetalVertex_val] at hv
      have hmk : windmillPetalVertex m n r j' = windmillPetalVertex m n k ⟨i.1, by omega⟩ :=
        Fin.ext (by simp only [windmillPetalVertex_val]; omega)
      obtain ⟨rfl, hj_eq⟩ := windmillPetalVertex_inj.mp hmk
      have hj'_val : j'.1 = i.1 := congrArg Fin.val hj_eq
      refine ⟨⟨j'.1 - 1, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩
      rw [hu, windmillPetalVertex_val]; dsimp only; omega
    · simp only [windmillPetalVertex_val] at hv; omega
  · rintro (⟨hj', rfl⟩ | ⟨j, hj', rfl⟩)
    · refine Or.inl ⟨windmillCenter_val m n, r, by have := j'.isLt; omega, ?_⟩
      rw [windmillPetalVertex_val, hj', Nat.add_zero]
    · have hj_lt : j.1 + 1 < n - 1 := by rw [← hj']; exact j'.isLt
      let i : Fin n := ⟨j.1 + 1, by omega⟩
      refine Or.inr (Or.inl ⟨r, i, by dsimp [i]; omega, by dsimp [i]; omega, ?_, ?_⟩)
      · rw [windmillPetalVertex_val]; rfl
      · rw [windmillPetalVertex_val, windmillPetalVertex_val, hj']; omega

/-- Adjacency between two petal vertices holds iff they lie on the same petal at consecutive
positions `j₂.1 = j₁.1 + 1`. -/
@[simp] theorem orientedDutchWindmill_adj_petalVertex_iff (m n : ℕ) (k₁ k₂ : Fin m)
    (j₁ j₂ : Fin (n - 1)) :
    (orientedDutchWindmill m n).Adj (windmillPetalVertex m n k₁ j₁)
        (windmillPetalVertex m n k₂ j₂) ↔
      k₁ = k₂ ∧ j₂.1 = j₁.1 + 1 := by
  rw [orientedDutchWindmill_adj_petalVertex_left_iff]
  refine ⟨?_, fun ⟨hk, hj⟩ ↦ Or.inr ⟨j₂, hj, hk ▸ rfl⟩⟩
  rintro (⟨_, h⟩ | ⟨j', hj', h⟩)
  · exact absurd h (windmillPetalVertex_ne_center m n k₂ j₂)
  · obtain ⟨hk, rfl⟩ := windmillPetalVertex_inj.mp h; exact ⟨hk.symm, hj'⟩

/-- Every vertex distinct from `windmillCenter m n` has a unique out-neighbor in
`orientedDutchWindmill m n`. -/
theorem existsUnique_adj_of_ne_center {m n : ℕ} {u : Fin (m * (n - 1) + 1)}
    (hu : u ≠ windmillCenter m n) :
    ∃! v, (orientedDutchWindmill m n).Adj u v := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k, j, rfl⟩
  · exact absurd rfl hu
  · by_cases hj : j.1 + 1 = n - 1
    · refine ⟨windmillCenter m n, ?_, fun v hv ↦ ?_⟩
      · dsimp only
        rw [orientedDutchWindmill_adj_petalVertex_left_iff]
        exact Or.inl ⟨hj, rfl⟩
      · simp only [orientedDutchWindmill_adj_petalVertex_left_iff] at hv
        rcases hv with ⟨_, rfl⟩ | ⟨j', hj', _⟩
        · rfl
        · have := j'.isLt; omega
    · have hjlt : j.1 + 1 < n - 1 := by have := j.isLt; omega
      refine ⟨windmillPetalVertex m n k ⟨j.1 + 1, hjlt⟩, ?_, fun v hv ↦ ?_⟩
      · simp
      · simp only [orientedDutchWindmill_adj_petalVertex_left_iff] at hv
        rcases hv with ⟨hj', _⟩ | ⟨j', hj', rfl⟩
        · exact absurd hj' hj
        · simp [Fin.ext_iff, hj']

/-- Every vertex distinct from `windmillCenter m n` has a unique in-neighbor in
`orientedDutchWindmill m n`. -/
theorem existsUnique_adj_to_ne_center {m n : ℕ} {v : Fin (m * (n - 1) + 1)}
    (hv : v ≠ windmillCenter m n) : ∃! u, (orientedDutchWindmill m n).Adj u v := by
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n v with rfl | ⟨r, j', rfl⟩
  · exact absurd rfl hv
  · by_cases hj' : j'.1 = 0
    · refine ⟨windmillCenter m n, by simp [hj'], fun u hu ↦ ?_⟩
      simp only [orientedDutchWindmill_adj_petalVertex_right_iff] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨_, _, _⟩ <;> [rfl; omega]
    · refine ⟨windmillPetalVertex m n r ⟨j'.1 - 1, by omega⟩, ?_, fun u hu ↦ ?_⟩
      · dsimp only; rw [orientedDutchWindmill_adj_petalVertex_iff]
        exact ⟨rfl, by dsimp only; omega⟩
      · simp only [orientedDutchWindmill_adj_petalVertex_right_iff] at hu
        rcases hu with ⟨hj0, _⟩ | ⟨j, hj, rfl⟩
        · exact absurd hj0 hj'
        · rw [windmillPetalVertex_inj, and_congr_right fun _ ↦ Fin.ext_iff]
          exact ⟨rfl, by dsimp only; omega⟩

end WindmillDigraph

end Papers.arxiv_2603_15543
