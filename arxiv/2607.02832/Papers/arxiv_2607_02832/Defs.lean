module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# North-East Lattice Paths, Collinearity Avoidance, and Extremal Move Counts

This module defines north-east lattice paths in `ℤ × ℤ`, their binary step words and cumulative
north-step counts, collinearity avoidance in `ℝ × ℝ`, interval densities, and the extremal move
count `A(k)` from Sections 1, 3, 4, and 5.1 of Samuel Korsky, *North-East Lattice Paths with Few
Collinear Vertices* (`arXiv:2607.02832v1`).

## Main declarations

- `Papers.arxiv_2607_02832.NorthEastPath`: north-east lattice paths in `ℤ × ℤ` starting at the
  origin with steps `(1, 0)` or `(0, 1)`.
- `Papers.arxiv_2607_02832.NorthEastPath.AvoidsCollinear`: property that the visited vertices of a
  north-east lattice path contain no `k` collinear points in `ℝ × ℝ`.
- `Papers.arxiv_2607_02832.NorthEastPath.intervalDensity`: density `α([u, u + L])` of north steps
  on an interval.
- `Papers.arxiv_2607_02832.centralDensityRange`: central density range `[1 / (2h), 1 - 1 / (2h)]`.
- `Papers.arxiv_2607_02832.maxNoCollinearMoves`: the extremal move count `A(k)` over all
  north-east lattice paths with no `k` collinear visited vertices.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`):
  - Section 1 (`NorthEastPath`, `AvoidsCollinear`, `maxNoCollinearMoves`).
  - Section 3 (`stepWord`, `northCount`, `ofStepWord`).
  - Section 4 (`intervalDensity`, `centralDensityRange`).
  - Section 5.1 (`ofDiagWalk`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

/-! ### North-east lattice paths and step encodings -/

/-- A north-east lattice path in `ℤ × ℤ` of `n` moves starting at `(0, 0)`, where each step is
either `(1, 0)` (east) or `(0, 1)` (north). -/
@[ext]
structure NorthEastPath (n : ℕ) where
  /-- The visited lattice vertex `vertex t ∈ ℤ × ℤ` after `t` moves (`0 ≤ t ≤ n`). -/
  vertex : Fin (n + 1) → ℤ × ℤ
  /-- The path starts at the origin `(0, 0)`. -/
  vertex_zero : vertex 0 = (0, 0)
  /-- Every step from `i` to `i + 1` is either `(1, 0)` or `(0, 1)`. -/
  step_mem : ∀ i : Fin n,
    vertex i.succ - vertex i.castSucc = (1, 0) ∨ vertex i.succ - vertex i.castSucc = (0, 1)

namespace NorthEastPath

variable {n : ℕ}

@[simp]
lemma vertex_zero_fst (P : NorthEastPath n) : (P.vertex 0).1 = 0 :=
  congrArg Prod.fst P.vertex_zero

@[simp]
lemma vertex_zero_snd (P : NorthEastPath n) : (P.vertex 0).2 = 0 :=
  congrArg Prod.snd P.vertex_zero

/-- Binary step word `w_i ∈ {0, 1}` of a north-east lattice path (`1` for north, `0` for east). -/
def stepWord (P : NorthEastPath n) (i : Fin n) : ℕ :=
  ((P.vertex i.succ).2 - (P.vertex i.castSucc).2).toNat

lemma stepWord_def (P : NorthEastPath n) (i : Fin n) :
    P.stepWord i = ((P.vertex i.succ).2 - (P.vertex i.castSucc).2).toNat := by rfl

lemma stepWord_eq_zero_or_one (P : NorthEastPath n) (i : Fin n) :
    P.stepWord i = 0 ∨ P.stepWord i = 1 := by
  rcases P.step_mem i with h | h
  · left
    have h2 := congrArg Prod.snd h
    simp [stepWord] at h2 ⊢
    omega
  · right
    have h2 := congrArg Prod.snd h
    simp [stepWord] at h2 ⊢
    omega

lemma stepWord_le_one (P : NorthEastPath n) (i : Fin n) : P.stepWord i ≤ 1 := by
  rcases P.stepWord_eq_zero_or_one i with h | h <;> omega

lemma snd_succ_sub_castSucc (P : NorthEastPath n) (i : Fin n) :
    (P.vertex i.succ).2 - (P.vertex i.castSucc).2 = (P.stepWord i : ℤ) := by
  rcases P.step_mem i with h | h
  · have h2 := congrArg Prod.snd h
    simp [stepWord] at h2 ⊢
    omega
  · have h2 := congrArg Prod.snd h
    simp [stepWord] at h2 ⊢
    omega

lemma fst_succ_sub_castSucc (P : NorthEastPath n) (i : Fin n) :
    (P.vertex i.succ).1 - (P.vertex i.castSucc).1 = 1 - (P.stepWord i : ℤ) := by
  rcases P.step_mem i with h | h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [stepWord] at h1 h2 ⊢
    omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [stepWord] at h1 h2 ⊢
    omega

/-- Cumulative north-step count `S_t = (P.vertex t).2` after `t` moves. -/
def northCount (P : NorthEastPath n) (t : Fin (n + 1)) : ℤ :=
  (P.vertex t).2

lemma northCount_def (P : NorthEastPath n) (t : Fin (n + 1)) :
    P.northCount t = (P.vertex t).2 := by rfl

@[simp]
lemma northCount_zero (P : NorthEastPath n) : P.northCount 0 = 0 :=
  P.vertex_zero_snd

lemma northCount_succ_sub_castSucc (P : NorthEastPath n) (i : Fin n) :
    P.northCount i.succ - P.northCount i.castSucc = (P.stepWord i : ℤ) :=
  P.snd_succ_sub_castSucc i

/-- At step `t`, the sum of coordinates of `P.vertex t` equals `t`. -/
lemma fst_add_snd_eq (P : NorthEastPath n) (t : Fin (n + 1)) :
    (P.vertex t).1 + (P.vertex t).2 = (t.1 : ℤ) := by
  refine Fin.induction ?_ ?_ t
  · simp
  · intro i ih
    have h1 := P.fst_succ_sub_castSucc i
    have h2 := P.snd_succ_sub_castSucc i
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢
    omega

/-- The east coordinate after `t` moves equals `t - S_t`. -/
lemma fst_eq_sub_northCount (P : NorthEastPath n) (t : Fin (n + 1)) :
    (P.vertex t).1 = (t.1 : ℤ) - P.northCount t := by
  have h := P.fst_add_snd_eq t
  rw [northCount_def]
  omega

/-- The cumulative north count `S_t` equals the sum of step bits `w_i` for `i < t`. -/
theorem northCount_eq_sum_stepWord (P : NorthEastPath n) (t : Fin (n + 1)) :
    P.northCount t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < t.1), (P.stepWord i : ℤ) := by
  refine Fin.induction ?_ ?_ t
  · simp
  · intro j ih
    have hstep := P.northCount_succ_sub_castSucc j
    have hfilter :
        Finset.univ.filter (fun i : Fin n ↦ i.1 < j.succ.1) =
          insert j (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hj_not_mem : j ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1) := by simp
    rw [hfilter, Finset.sum_insert hj_not_mem]
    simp only [Fin.val_castSucc] at ih
    linarith

lemma northCount_mono (P : NorthEastPath n) : Monotone P.northCount := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  have h := P.northCount_succ_sub_castSucc i
  have hw : (0 : ℤ) ≤ (P.stepWord i : ℤ) := Nat.cast_nonneg _
  linarith

lemma fst_mono (P : NorthEastPath n) : Monotone (fun t : Fin (n + 1) ↦ (P.vertex t).1) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  have h := P.fst_succ_sub_castSucc i
  have hw : (P.stepWord i : ℤ) ≤ 1 := by exact_mod_cast P.stepWord_le_one i
  linarith

lemma northCount_sub_le (P : NorthEastPath n) {u v : Fin (n + 1)} (huv : u ≤ v) :
    P.northCount v - P.northCount u ≤ (v.1 : ℤ) - (u.1 : ℤ) := by
  have hfst : (P.vertex u).1 ≤ (P.vertex v).1 := P.fst_mono huv
  rw [P.fst_eq_sub_northCount u, P.fst_eq_sub_northCount v] at hfst
  linarith

lemma northCount_nonneg (P : NorthEastPath n) (t : Fin (n + 1)) : 0 ≤ P.northCount t := by
  simpa using P.northCount_mono (Fin.zero_le t)

lemma northCount_le (P : NorthEastPath n) (t : Fin (n + 1)) : P.northCount t ≤ (t.1 : ℤ) := by
  have h := P.northCount_sub_le (Fin.zero_le t)
  simpa using h

/-- Distinct move times visit distinct lattice vertices. -/
theorem vertex_injective (P : NorthEastPath n) : Function.Injective P.vertex := by
  intro t₁ t₂ heq
  have h1 := P.fst_add_snd_eq t₁
  have h2 := P.fst_add_snd_eq t₂
  rw [heq] at h1
  ext
  omega

/-- Construct a north-east lattice path from a boolean step word
(`true` = north, `false` = east). -/
def ofStepWord {n : ℕ} (w : Fin n → Bool) : NorthEastPath n where
  vertex t :=
    let s : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < t.1), if w i then 1 else 0
    ((t.1 : ℤ) - s, s)
  vertex_zero := by simp
  step_mem i := by
    have hfilter :
        Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hi_not_mem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by simp
    let S : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), if w j then 1 else 0
    have hsum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1),
          if w j then (1 : ℤ) else 0) = (if w i then 1 else 0) + S := by
      rw [hfilter, Finset.sum_insert hi_not_mem]
    cases hwi : w i
    · left
      ext
      · dsimp only [Prod.fst_sub, Fin.val_succ, Fin.val_castSucc]
        rw [hsum, hwi]
        change ((i.1 + 1 : ℕ) : ℤ) - (0 + S) - ((i.1 : ℤ) - S) = 1
        push_cast; ring
      · dsimp only [Prod.snd_sub, Fin.val_succ, Fin.val_castSucc]
        rw [hsum, hwi]
        change 0 + S - S = 0
        ring
    · right
      ext
      · dsimp only [Prod.fst_sub, Fin.val_succ, Fin.val_castSucc]
        rw [hsum, hwi]
        change ((i.1 + 1 : ℕ) : ℤ) - (1 + S) - ((i.1 : ℤ) - S) = 0
        push_cast; ring
      · dsimp only [Prod.snd_sub, Fin.val_succ, Fin.val_castSucc]
        rw [hsum, hwi]
        change 1 + S - S = 1
        ring

private lemma even_diagWalk_add_index {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) : 2 ∣ (D t + (t.1 : ℤ)) := by
  refine Fin.induction ?_ ?_ t
  · simp [hD0]
  · intro i ih
    rcases ih with ⟨m, hm⟩
    rcases hstep i with hs | hs
    · refine ⟨m + 1, ?_⟩
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hm ⊢
      omega
    · refine ⟨m, ?_⟩
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hm ⊢
      omega

/-- Construct a north-east lattice path from a `±1` diagonal walk `D : Fin (n + 1) → ℤ` with
`D 0 = 0` via `S_t = (D_t + t) / 2`. -/
def ofDiagWalk {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1) :
    NorthEastPath n where
  vertex t := (((t.1 : ℤ) - D t) / 2, (D t + (t.1 : ℤ)) / 2)
  vertex_zero := by simp [hD0]
  step_mem i := by
    rcases even_diagWalk_add_index D hD0 hstep i.castSucc with ⟨m, hm⟩
    rcases hstep i with hs | hs
    · right
      ext <;>
      · simp only [Prod.fst_sub, Prod.snd_sub, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one] at hm ⊢
        omega
    · left
      ext <;>
      · simp only [Prod.fst_sub, Prod.snd_sub, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one] at hm ⊢
        omega

@[simp]
lemma ofDiagWalk_northCount {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    (ofDiagWalk D hD0 hstep).northCount t = (D t + (t.1 : ℤ)) / 2 := by rfl

lemma two_mul_ofDiagWalk_northCount_sub {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    2 * (ofDiagWalk D hD0 hstep).northCount t - (t.1 : ℤ) = D t := by
  rcases even_diagWalk_add_index D hD0 hstep t with ⟨m, hm⟩
  rw [ofDiagWalk_northCount]
  omega

@[simp]
lemma ofDiagWalk_vertex_fst {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    ((ofDiagWalk D hD0 hstep).vertex t).1 = ((t.1 : ℤ) - D t) / 2 := by rfl

@[simp]
lemma ofDiagWalk_vertex_snd {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    ((ofDiagWalk D hD0 hstep).vertex t).2 = (D t + (t.1 : ℤ)) / 2 := by rfl

lemma ofDiagWalk_snd_sub_fst {n : ℕ} (D : Fin (n + 1) → ℤ) (hD0 : D 0 = 0)
    (hstep : ∀ i : Fin n, D i.succ - D i.castSucc = 1 ∨ D i.succ - D i.castSucc = -1)
    (t : Fin (n + 1)) :
    ((ofDiagWalk D hD0 hstep).vertex t).2 - ((ofDiagWalk D hD0 hstep).vertex t).1 = D t := by
  rcases even_diagWalk_add_index D hD0 hstep t with ⟨m, hm⟩
  simp only [ofDiagWalk_vertex_fst, ofDiagWalk_vertex_snd]
  omega

/-! ### Real vertex embedding and collinearity avoidance -/

/-- The visited vertex after `t` moves embedded in the real affine plane `ℝ × ℝ`. -/
def realVertex (P : NorthEastPath n) (t : Fin (n + 1)) : ℝ × ℝ :=
  (((P.vertex t).1 : ℝ), ((P.vertex t).2 : ℝ))

@[simp]
lemma realVertex_fst (P : NorthEastPath n) (t : Fin (n + 1)) :
    (P.realVertex t).1 = ((P.vertex t).1 : ℝ) := by rfl

@[simp]
lemma realVertex_snd (P : NorthEastPath n) (t : Fin (n + 1)) :
    (P.realVertex t).2 = ((P.vertex t).2 : ℝ) := by rfl

lemma realVertex_injective (P : NorthEastPath n) : Function.Injective P.realVertex := by
  intro t₁ t₂ heq
  apply P.vertex_injective
  ext
  · exact Int.cast_injective (congrArg Prod.fst heq)
  · exact Int.cast_injective (congrArg Prod.snd heq)

/-- The set of visited vertices of `P` in `ℝ × ℝ`. -/
def visitedVertices (P : NorthEastPath n) : Set (ℝ × ℝ) :=
  Set.range P.realVertex

lemma visitedVertices_def (P : NorthEastPath n) :
    P.visitedVertices = Set.range P.realVertex := by rfl

@[simp]
lemma mem_visitedVertices_iff (P : NorthEastPath n) (x : ℝ × ℝ) :
    x ∈ P.visitedVertices ↔ ∃ t : Fin (n + 1), P.realVertex t = x := by rfl

/-- A north-east lattice path avoids `k` collinear points if no `k`-element subset of its visited
vertices is collinear in `ℝ × ℝ`. -/
def AvoidsCollinear (P : NorthEastPath n) (k : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), (↑S : Set (ℝ × ℝ)) ⊆ P.visitedVertices → S.card = k →
    ¬ Collinear ℝ (↑S : Set (ℝ × ℝ))

lemma avoidsCollinear_def (P : NorthEastPath n) (k : ℕ) :
    P.AvoidsCollinear k ↔
      ∀ S : Finset (ℝ × ℝ), (↑S : Set (ℝ × ℝ)) ⊆ P.visitedVertices → S.card = k →
        ¬ Collinear ℝ (↑S : Set (ℝ × ℝ)) := by rfl

/-- Equivalence between `AvoidsCollinear` and index-set collinearity avoidance. -/
theorem avoidsCollinear_iff_index (P : NorthEastPath n) (k : ℕ) :
    P.AvoidsCollinear k ↔
      ∀ T : Finset (Fin (n + 1)), T.card = k →
        ¬ Collinear ℝ (P.realVertex '' (↑T : Set (Fin (n + 1)))) := by
  classical
  constructor
  · intro h T hcard hcol
    let S : Finset (ℝ × ℝ) := T.image P.realVertex
    have hS_sub : (↑S : Set (ℝ × ℝ)) ⊆ P.visitedVertices := by
      intro x hx
      rw [Finset.coe_image] at hx
      rcases hx with ⟨t, -, rfl⟩
      exact ⟨t, rfl⟩
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ P.realVertex_injective, hcard]
    have hS_coe : (↑S : Set (ℝ × ℝ)) = P.realVertex '' (↑T : Set (Fin (n + 1))) :=
      Finset.coe_image
    exact h S hS_sub hS_card (hS_coe ▸ hcol)
  · intro h S hsub hcard hcol
    let T : Finset (Fin (n + 1)) := Finset.univ.filter fun t ↦ P.realVertex t ∈ S
    have hbij : T.image P.realVertex = S := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ht
      · intro hx
        rcases hsub hx with ⟨t, rfl⟩
        exact ⟨t, hx, rfl⟩
    have hT_card : T.card = k := by
      have hc := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective _ P.realVertex_injective, hcard] at hc
      exact hc
    have hT_coe : P.realVertex '' (↑T : Set (Fin (n + 1))) = (↑S : Set (ℝ × ℝ)) := by
      rw [← Finset.coe_image, hbij]
    exact h T hT_card (hT_coe.symm ▸ hcol)

/-- `P.AvoidsCollinear k` holds iff every collinear index subset has cardinality `< k`. -/
theorem avoidsCollinear_iff_card_lt (P : NorthEastPath n) (k : ℕ) :
    P.AvoidsCollinear k ↔
      ∀ T : Finset (Fin (n + 1)),
        Collinear ℝ (P.realVertex '' (↑T : Set (Fin (n + 1)))) → T.card < k := by
  rw [avoidsCollinear_iff_index]
  constructor
  · intro h T hcol
    by_contra hge
    push Not at hge
    rcases Finset.exists_subset_card_eq hge with ⟨T', hT'sub, hT'card⟩
    refine h T' hT'card (hcol.subset ?_)
    exact Set.image_mono (Finset.coe_subset.mpr hT'sub)
  · intro h T hcard hcol
    exact (h T hcol).ne hcard

lemma AvoidsCollinear.mono {P : NorthEastPath n} {k₁ k₂ : ℕ} (h : P.AvoidsCollinear k₁)
    (hk : k₁ ≤ k₂) : P.AvoidsCollinear k₂ := by
  rw [avoidsCollinear_iff_card_lt] at h ⊢
  exact fun T hcol ↦ lt_of_lt_of_le (h T hcol) hk

lemma avoidsCollinear_of_length_lt (P : NorthEastPath n) {k : ℕ} (hnk : n + 1 < k) :
    P.AvoidsCollinear k := by
  rw [avoidsCollinear_iff_card_lt]
  intro T _
  calc
    T.card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ T
    _ = n + 1 := Fintype.card_fin (n + 1)
    _ < k := hnk

lemma not_avoidsCollinear_two_of_pos (P : NorthEastPath n) (hn : 1 ≤ n) :
    ¬ P.AvoidsCollinear 2 := by
  classical
  rw [avoidsCollinear_iff_index]
  push Not
  let t₀ : Fin (n + 1) := ⟨0, by omega⟩
  let t₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hne : t₀ ≠ t₁ := by simp [t₀, t₁]
  refine ⟨{t₀, t₁}, Finset.card_pair hne, ?_⟩
  rw [Finset.coe_pair, Set.image_pair]
  exact collinear_pair ℝ _ _

/-! ### Interval densities and central density range -/

/-- Total north steps `S_m` clamped to `n` for natural-number time indices `m`. -/
def northCountAt (P : NorthEastPath n) (m : ℕ) : ℤ :=
  if hm : m ≤ n then P.northCount ⟨m, Nat.lt_succ_of_le hm⟩
  else P.northCount ⟨n, Nat.lt_succ_self n⟩

@[simp]
lemma northCountAt_of_le (P : NorthEastPath n) {m : ℕ} (hm : m ≤ n) :
    P.northCountAt m = P.northCount ⟨m, Nat.lt_succ_of_le hm⟩ := by
  simp [northCountAt, hm]

lemma northCountAt_zero (P : NorthEastPath n) : P.northCountAt 0 = 0 := by
  simp

lemma northCountAt_mono (P : NorthEastPath n) : Monotone P.northCountAt := by
  intro a b hab
  by_cases hb : b ≤ n
  · have ha : a ≤ n := le_trans hab hb
    rw [P.northCountAt_of_le ha, P.northCountAt_of_le hb]
    exact P.northCount_mono (Fin.mk_le_mk.mpr hab)
  · by_cases ha : a ≤ n
    · simp only [northCountAt, ha, hb, ↓reduceDIte]
      exact P.northCount_mono (Fin.mk_le_mk.mpr ha)
    · simp [northCountAt, ha, hb]

lemma northCountAt_sub_le (P : NorthEastPath n) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ n) :
    P.northCountAt v - P.northCountAt u ≤ (v : ℤ) - (u : ℤ) := by
  have hu : u ≤ n := le_trans huv hv
  rw [P.northCountAt_of_le hu, P.northCountAt_of_le hv]
  exact P.northCount_sub_le (Fin.mk_le_mk.mpr huv)

/-- Density `α([u, u + L]) = (S_{u + L} - S_u) / L` of north steps on `[u, u + L]`. -/
noncomputable def intervalDensity (P : NorthEastPath n) (u L : ℕ) : ℝ :=
  ((P.northCountAt (u + L) - P.northCountAt u : ℤ) : ℝ) / (L : ℝ)

lemma intervalDensity_def (P : NorthEastPath n) (u L : ℕ) :
    P.intervalDensity u L =
      ((P.northCountAt (u + L) - P.northCountAt u : ℤ) : ℝ) / (L : ℝ) := by rfl

lemma intervalDensity_mem_Icc (P : NorthEastPath n) {u L : ℕ} (huL : u + L ≤ n) (hL : 0 < L) :
    P.intervalDensity u L ∈ Set.Icc (0 : ℝ) 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hnonnegZ : 0 ≤ P.northCountAt (u + L) - P.northCountAt u :=
    sub_nonneg.mpr (P.northCountAt_mono (Nat.le_add_right u L))
  have hnonnegR : (0 : ℝ) ≤ ((P.northCountAt (u + L) - P.northCountAt u : ℤ) : ℝ) := by
    exact_mod_cast hnonnegZ
  have hleZ : P.northCountAt (u + L) - P.northCountAt u ≤ (L : ℤ) := by
    have h := P.northCountAt_sub_le (Nat.le_add_right u L) huL
    omega
  refine ⟨div_nonneg hnonnegR hL_pos.le, ?_⟩
  rw [intervalDensity_def, div_le_one hL_pos]
  exact_mod_cast hleZ

end NorthEastPath

/-- The central density range `𝒞_h = [1 / (2h), 1 - 1 / (2h)]` from Section 4. -/
noncomputable def centralDensityRange (h : ℕ) : Set ℝ :=
  Set.Icc (1 / (2 * (h : ℝ))) (1 - 1 / (2 * (h : ℝ)))

@[simp]
lemma mem_centralDensityRange_iff {h : ℕ} {α : ℝ} :
    α ∈ centralDensityRange h ↔ 1 / (2 * (h : ℝ)) ≤ α ∧ α ≤ 1 - 1 / (2 * (h : ℝ)) := by rfl

lemma centralDensityRange_subset_Icc {h : ℕ} (hh : 1 ≤ h) :
    centralDensityRange h ⊆ Set.Icc (0 : ℝ) 1 := by
  intro α hα
  rcases mem_centralDensityRange_iff.mp hα with ⟨h1, h2⟩
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hinv_pos : (0 : ℝ) ≤ 1 / (2 * (h : ℝ)) := by positivity
  exact ⟨le_trans hinv_pos h1, le_trans h2 (by linarith)⟩

/-! ### Extremal move count `A(k)` and basic witnesses -/

/-- Set of achievable move counts `n` of north-east lattice paths avoiding `k` collinear points. -/
def validMoveCounts (k : ℕ) : Set ℕ :=
  {n : ℕ | ∃ P : NorthEastPath n, P.AvoidsCollinear k}

@[simp]
lemma mem_validMoveCounts_iff {k n : ℕ} :
    n ∈ validMoveCounts k ↔ ∃ P : NorthEastPath n, P.AvoidsCollinear k := by rfl

/-- Maximum number of moves `A(k)` in a north-east lattice path with no `k` collinear visited
vertices. -/
noncomputable def maxNoCollinearMoves (k : ℕ) : ℕ :=
  sSup (validMoveCounts k)

lemma maxNoCollinearMoves_def (k : ℕ) :
    maxNoCollinearMoves k = sSup (validMoveCounts k) := by rfl

/-- The trivial `0`-move path starting and ending at `(0, 0)` avoids `k` collinear points for
all `k ≥ 2`. -/
theorem zero_mem_validMoveCounts {k : ℕ} (hk : 2 ≤ k) : 0 ∈ validMoveCounts k := by
  refine ⟨NorthEastPath.ofStepWord Fin.elim0, ?_⟩
  exact NorthEastPath.avoidsCollinear_of_length_lt _ (by omega)

/-- The `2`-move L-shaped path `(0, 0) → (1, 0) → (1, 1)`. -/
def lShapePath : NorthEastPath 2 where
  vertex := ![(0, 0), (1, 0), (1, 1)]
  vertex_zero := rfl
  step_mem i := by fin_cases i <;> decide

/-- The `2`-move L-shaped path `(0, 0) → (1, 0) → (1, 1)` avoids `3` collinear vertices, hence
`2 ∈ validMoveCounts k` for all `k ≥ 3`. -/
theorem two_mem_validMoveCounts {k : ℕ} (hk : 3 ≤ k) : 2 ∈ validMoveCounts k := by
  refine ⟨lShapePath, NorthEastPath.AvoidsCollinear.mono ?_ hk⟩
  rw [NorthEastPath.avoidsCollinear_iff_card_lt]
  intro T hcol
  by_contra hge
  push Not at hge
  have hT_univ : T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    have hle : T.card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    omega
  subst hT_univ
  have himg : lShapePath.realVertex '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
      ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    simp [lShapePath, NorthEastPath.realVertex, eq_comm]
  rw [himg] at hcol
  rcases (collinear_iff_of_mem (by simp : ((0 : ℝ), (0 : ℝ)) ∈
      ({((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)))).mp hcol
    with ⟨v, hv⟩
  rcases hv (1, 0) (by simp) with ⟨r₁, hr₁⟩
  rcases hv (1, 1) (by simp) with ⟨r₂, hr₂⟩
  have h1x : 1 = r₁ * v.1 := by simpa using congrArg Prod.fst hr₁
  have h1y : 0 = r₁ * v.2 := by simpa using congrArg Prod.snd hr₁
  have h2y : 1 = r₂ * v.2 := by simpa using congrArg Prod.snd hr₂
  have hr₁0 : r₁ ≠ 0 := by intro h; simp [h] at h1x
  have hv2 : v.2 = 0 := (mul_eq_zero.mp h1y.symm).resolve_left hr₁0
  simp [hv2] at h2y

end Papers.arxiv_2607_02832
