module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34324.OptimalFace

import Mathlib.Algebra.Order.Star.Real

/-!
# Attaching Pendant Vertices in the Max-Cut SDP

Formalization of the pendant-vertex extension lemma (`\label{lem:pendant}`, lines 192–205)
of Bhardwaj and Narayanan (`arXiv:2610.34324`, Section 2):

1. **Single pendant vertex (`SimpleGraph.attachPendant`, `MaxCut.WeightedGraph.attachPendant`)**:
   Attaching a new vertex `Fin.last n` joined by a single weight-`1` edge to `Fin.castSucc v`
   commutes with `WeightedGraph.ofSimpleGraph`, preserves graph connectedness, adds `1` to
   `sdpVal`, preserves `optRank`, and preserves uniqueness of the optimal solution via the
   correlation-matrix extension `MaxCut.WeightedGraph.extendPendant`.
2. **Iterated pendant leaves (`SimpleGraph.attachPendantLeaves`)**:
   Attaching `k` pendant leaves to a vertex `v` preserves connectedness, increases `sdpVal` by
   `k`, preserves `optRank`, and preserves existence of a unique optimal solution.

## Main declarations

* `SimpleGraph.attachPendant`, `SimpleGraph.Connected.attachPendant`,
  `SimpleGraph.attachPendantLeaves`, `SimpleGraph.Connected.attachPendantLeaves`.
* `MaxCut.WeightedGraph.attachPendant`, `MaxCut.WeightedGraph.ofSimpleGraph_attachPendant`,
  `MaxCut.WeightedGraph.extendPendant`, `MaxCut.WeightedGraph.extendPendant_mem_elliptope`,
  `MaxCut.WeightedGraph.rank_extendPendant`.
* `MaxCut.WeightedGraph.sdpObj_attachPendant`, `MaxCut.WeightedGraph.sdpVal_attachPendant`,
  `MaxCut.WeightedGraph.optFace_attachPendant`, `MaxCut.WeightedGraph.optRank_attachPendant`,
  `MaxCut.WeightedGraph.isUniqueOpt_attachPendant_iff`,
  `MaxCut.WeightedGraph.exists_isUniqueOpt_attachPendant`,
  `MaxCut.WeightedGraph.isUniqueOpt_attachPendant_spec`.
* `MaxCut.WeightedGraph.sdpVal_ofSimpleGraph_attachPendantLeaves`,
  `MaxCut.WeightedGraph.optRank_ofSimpleGraph_attachPendantLeaves`,
  `MaxCut.WeightedGraph.exists_isUniqueOpt_ofSimpleGraph_attachPendantLeaves`.

## Source correspondence

Corresponds to `kneser.tex`, Section 2 (`\label{sec:prelim}`,
lines 192–205), Lemma `\label{lem:pendant}` and its iterated leaf-attachment extension.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-- Attach a pendant vertex `Fin.last n` adjacent solely to `Fin.castSucc v` on a simple graph
`G : SimpleGraph (Fin n)`. -/
def attachPendant {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj x y :=
    if hx : x = Fin.last n then y = Fin.castSucc v
    else if hy : y = Fin.last n then x = Fin.castSucc v
    else G.Adj (x.castPred hx) (y.castPred hy)
  symm := ⟨fun x y h ↦ by
    by_cases hx : x = Fin.last n <;> by_cases hy : y = Fin.last n
    · subst hx hy; simp [(Fin.castSucc_ne_last v).symm] at h
    · subst hx; simpa [hy] using h
    · subst hy; simpa [hx] using h
    · simpa [hx, hy, G.adj_comm] using h⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : x = Fin.last n
    · subst hx; simp [(Fin.castSucc_ne_last v).symm] at h
    · simp only [hx, ↓reduceDIte] at h; exact G.loopless.irrefl _ h⟩

/-- Definitional characterization of adjacency in `SimpleGraph.attachPendant`. -/
theorem attachPendant_def {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (x y : Fin (n + 1)) :
    (G.attachPendant v).Adj x y ↔
      if hx : x = Fin.last n then y = Fin.castSucc v
      else if hy : y = Fin.last n then x = Fin.castSucc v
      else G.Adj (x.castPred hx) (y.castPred hy) :=
  Iff.rfl

@[simp, grind =]
theorem attachPendant_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (v i j : Fin n) :
    (G.attachPendant v).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  simp [attachPendant_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem attachPendant_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n)) (v i : Fin n) :
    (G.attachPendant v).Adj i.castSucc (Fin.last n) ↔ i = v := by
  simp [attachPendant_def, Fin.castSucc_ne_last, Fin.castSucc_inj]

@[simp, grind =]
theorem attachPendant_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (v j : Fin n) :
    (G.attachPendant v).Adj (Fin.last n) j.castSucc ↔ j = v := by
  simp [attachPendant_def, Fin.castSucc_inj]

@[grind =]
theorem attachPendant_adj_last_last {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.attachPendant v).Adj (Fin.last n) (Fin.last n) ↔ False := by
  simp

/-- Attaching a pendant vertex preserves graph connectedness. -/
theorem Connected.attachPendant {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (v : Fin n) :
    (G.attachPendant v).Connected := by
  let f : G →g G.attachPendant v :=
    { toFun := Fin.castSucc
      map_rel' := fun h ↦ (attachPendant_adj_castSucc_castSucc G v _ _).mpr h }
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Fin.castSucc v, fun w ↦ ?_⟩
  cases w using Fin.lastCases with
  | last => exact Adj.reachable ((attachPendant_adj_castSucc_last G v v).mpr rfl)
  | cast j => exact (hG v j).map f

/-- Iteratively attach `k` pendant leaves adjacent to vertex `v` of `G : SimpleGraph (Fin n)`. -/
def attachPendantLeaves {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (k : ℕ) → SimpleGraph (Fin (n + k))
  | 0 => G
  | k + 1 => (attachPendantLeaves G v k).attachPendant (Fin.castAdd k v)

@[simp, grind =]
theorem attachPendantLeaves_zero {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.attachPendantLeaves v 0 = G :=
  rfl

@[simp, grind =]
theorem attachPendantLeaves_succ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ) :
    G.attachPendantLeaves v (k + 1) =
      (G.attachPendantLeaves v k).attachPendant (Fin.castAdd k v) :=
  rfl

/-- Iteratively attaching `k` pendant leaves preserves graph connectedness. -/
theorem Connected.attachPendantLeaves {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (v : Fin n) (k : ℕ) :
    (G.attachPendantLeaves v k).Connected := by
  induction k with
  | zero => exact hG
  | succ k ih => exact ih.attachPendant (Fin.castAdd k v)

end SimpleGraph

namespace MaxCut

open Matrix

noncomputable section

namespace WeightedGraph

/-- Attach a pendant vertex `Fin.last n` with a single edge of weight `1` to `Fin.castSucc v`. -/
def attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    WeightedGraph (Fin (n + 1)) where
  adj x y :=
    if hx : x = Fin.last n then if y = Fin.castSucc v then 1 else 0
    else if hy : y = Fin.last n then if x = Fin.castSucc v then 1 else 0
    else G.adj (x.castPred hx) (y.castPred hy)
  symm x y := by
    by_cases hx : x = Fin.last n <;> by_cases hy : y = Fin.last n
    · subst hx hy; simp [(Fin.castSucc_ne_last v).symm]
    · subst hx; simp [hy]
    · subst hy; simp [hx]
    · simp [hx, hy, G.adj_comm]
  loopless x := by
    by_cases hx : x = Fin.last n
    · subst hx; simp [(Fin.castSucc_ne_last v).symm]
    · simp [hx]
  nonneg x y := by
    by_cases hx : x = Fin.last n
    · simp only [hx, ↓reduceDIte]; split_ifs <;> norm_num
    · by_cases hy : y = Fin.last n
      · simp only [hx, ↓reduceDIte, hy]; split_ifs <;> norm_num
      · simp [hx, hy, G.adj_nonneg]

/-- Definitional equation for `WeightedGraph.attachPendant`. -/
theorem attachPendant_def {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) (x y : Fin (n + 1)) :
    (G.attachPendant v).adj x y =
      if hx : x = Fin.last n then if y = Fin.castSucc v then 1 else 0
      else if hy : y = Fin.last n then if x = Fin.castSucc v then 1 else 0
      else G.adj (x.castPred hx) (y.castPred hy) :=
  rfl

@[simp, grind =]
theorem attachPendant_adj_castSucc_castSucc {n : ℕ} (G : WeightedGraph (Fin n)) (v i j : Fin n) :
    (G.attachPendant v).adj i.castSucc j.castSucc = G.adj i j := by
  simp [attachPendant_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem attachPendant_adj_castSucc_last {n : ℕ} (G : WeightedGraph (Fin n)) (v i : Fin n) :
    (G.attachPendant v).adj i.castSucc (Fin.last n) = if i = v then 1 else 0 := by
  simp [attachPendant_def, Fin.castSucc_ne_last, Fin.castSucc_inj]

@[simp, grind =]
theorem attachPendant_adj_last_castSucc {n : ℕ} (G : WeightedGraph (Fin n)) (v j : Fin n) :
    (G.attachPendant v).adj (Fin.last n) j.castSucc = if j = v then 1 else 0 := by
  simp [attachPendant_def, Fin.castSucc_inj]

@[grind =]
theorem attachPendant_adj_last_last {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    (G.attachPendant v).adj (Fin.last n) (Fin.last n) = 0 := by
  simp

/-- Attaching a pendant vertex commutes with `WeightedGraph.ofSimpleGraph`. -/
theorem ofSimpleGraph_attachPendant {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [DecidableRel G.Adj] [DecidableRel (G.attachPendant v).Adj] :
    WeightedGraph.ofSimpleGraph (G.attachPendant v) =
      (WeightedGraph.ofSimpleGraph G).attachPendant v := by
  ext x y
  simp only [WeightedGraph.ofSimpleGraph_adj]
  cases x using Fin.lastCases <;> cases y using Fin.lastCases <;> simp

/-- Extend an `n × n` matrix `X` to an `(n + 1) × (n + 1)` matrix by placing `-X · v` on the
last column/row and `1` in the bottom-right corner. -/
def extendPendant {n : ℕ} (v : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun x y ↦
    if hx : x = Fin.last n then
      if hy : y = Fin.last n then 1 else -X v (y.castPred hy)
    else
      if hy : y = Fin.last n then -X (x.castPred hx) v else X (x.castPred hx) (y.castPred hy)

/-- Definitional equation for `WeightedGraph.extendPendant`. -/
theorem extendPendant_def {n : ℕ} (v : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    extendPendant v X = Matrix.of fun x y ↦
      if hx : x = Fin.last n then
        if hy : y = Fin.last n then 1 else -X v (y.castPred hy)
      else
        if hy : y = Fin.last n then -X (x.castPred hx) v
        else X (x.castPred hx) (y.castPred hy) :=
  rfl

@[simp, grind =]
theorem extendPendant_apply_castSucc_castSucc {n : ℕ} (v : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    extendPendant v X i.castSucc j.castSucc = X i j := by
  simp [extendPendant_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem extendPendant_apply_castSucc_last {n : ℕ} (v : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    extendPendant v X i.castSucc (Fin.last n) = -X i v := by
  simp [extendPendant_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem extendPendant_apply_last_castSucc {n : ℕ} (v : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    extendPendant v X (Fin.last n) j.castSucc = -X v j := by
  simp [extendPendant_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem extendPendant_apply_last_last {n : ℕ} (v : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    extendPendant v X (Fin.last n) (Fin.last n) = 1 := by
  simp [extendPendant_def]

@[simp, grind =]
theorem extendPendant_submatrix_castSucc {n : ℕ} (v : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    (extendPendant v X).submatrix Fin.castSucc Fin.castSucc = X := by
  ext i j; exact extendPendant_apply_castSucc_castSucc v X i j

private def pendantLiftMatrix {n : ℕ} (v : Fin n) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i x ↦
    if hx : x = Fin.last n then (if i = v then -1 else 0)
    else if i = x.castPred hx then 1 else 0

private lemma extendPendant_eq_mul_lift {n : ℕ} (v : Fin n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXv : X v v = 1) :
    extendPendant v X = (pendantLiftMatrix v)ᵀ * X * pendantLiftMatrix v := by
  have hcast : ∀ j k : Fin n, pendantLiftMatrix v k j.castSucc = if k = j then 1 else 0 :=
    fun j k ↦ by by_cases hkj : k = j <;> simp [pendantLiftMatrix, Fin.castSucc_ne_last, hkj]
  have hlast : ∀ k : Fin n, pendantLiftMatrix v k (Fin.last n) = if k = v then -1 else 0 :=
    fun k ↦ by simp [pendantLiftMatrix]
  have hPX_cast : ∀ a j : Fin n, ((pendantLiftMatrix v)ᵀ * X) j.castSucc a = X j a :=
    fun a j ↦ by simp [Matrix.mul_apply, hcast]
  have hPX_last : ∀ a : Fin n, ((pendantLiftMatrix v)ᵀ * X) (Fin.last n) a = -X v a :=
    fun a ↦ by simp [Matrix.mul_apply, hlast]
  ext x y
  cases x using Fin.lastCases <;> cases y using Fin.lastCases
  · simp [Matrix.mul_apply, hPX_last, hlast, hXv]
  · simp [Matrix.mul_apply, hPX_last, hcast]
  · simp [Matrix.mul_apply, hPX_cast, hlast]
  · simp [Matrix.mul_apply, hPX_cast, hcast]

/-- Extending `X ∈ Matrix.elliptope n` at `v` stays in `Matrix.elliptope (n + 1)`. -/
theorem extendPendant_mem_elliptope {n : ℕ} (v : Fin n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ Matrix.elliptope n) :
    extendPendant v X ∈ Matrix.elliptope (n + 1) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [extendPendant_eq_mul_lift v (Matrix.diag_eq_one_of_mem_elliptope hX v)]
    simpa using (Matrix.posSemidef_of_mem_elliptope hX).conjTranspose_mul_mul_same
      (pendantLiftMatrix v)
  · cases x using Fin.lastCases with
    | last => simp
    | cast i => simp [Matrix.diag_eq_one_of_mem_elliptope hX i]

/-- Extending a correlation matrix `X ∈ Matrix.elliptope n` at `v` preserves matrix rank. -/
theorem rank_extendPendant {n : ℕ} (v : Fin n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ Matrix.elliptope n) :
    (extendPendant v X).rank = X.rank := by
  have hle₁ : (extendPendant v X).rank ≤ X.rank := by
    rw [extendPendant_eq_mul_lift v (Matrix.diag_eq_one_of_mem_elliptope hX v)]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  let Q : Matrix (Fin n) (Fin (n + 1)) ℝ :=
    Matrix.of fun i x ↦ if hx : x = Fin.last n then 0 else if i = x.castPred hx then 1 else 0
  have hQcast : ∀ i k : Fin n, Q i k.castSucc = if i = k then 1 else 0 := fun i k ↦ by
    by_cases hik : i = k <;> simp [Q, Fin.castSucc_ne_last, hik]
  have hQlast : ∀ i : Fin n, Q i (Fin.last n) = 0 := fun i ↦ by simp [Q]
  have hQe : ∀ i a : Fin n, (Q * extendPendant v X) i a.castSucc = X i a := fun i a ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hQcast, hQlast]
  have hQ : Q * extendPendant v X * Qᵀ = X := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hQcast, hQlast, hQe]
  have hle₂ : X.rank ≤ (extendPendant v X).rank := by
    conv_lhs => rw [← hQ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle₁ hle₂

/-- Decomposition of the Max-Cut SDP objective on `G.attachPendant v`. -/
theorem sdpObj_attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n)
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hY : Y ∈ Matrix.elliptope (n + 1)) :
    (G.attachPendant v).sdpObj Y =
      G.sdpObj (Y.submatrix Fin.castSucc Fin.castSucc) +
        (1 - Y (Fin.castSucc v) (Fin.last n)) / 2 := by
  have hYstd : Y.IsStandardized := Matrix.isStandardized_of_mem_elliptope hY
  have hXstd := hYstd.submatrix Fin.castSucc
  rw [(G.attachPendant v).sdpObj_eq_sum_one_sub hYstd, G.sdpObj_eq_sum_one_sub hXstd]
  have hsymm : Y (Fin.last n) (Fin.castSucc v) = Y (Fin.castSucc v) (Fin.last n) :=
    (Matrix.isSymm_of_mem_elliptope hY).apply _ _
  rw [Fin.sum_univ_castSucc]
  have hrow : ∀ i : Fin n, ∑ y : Fin (n + 1),
      (G.attachPendant v).adj i.castSucc y * (1 - Y i.castSucc y) =
      (∑ j : Fin n, G.adj i j * (1 - Y i.castSucc j.castSucc)) +
        (if i = v then 1 - Y (Fin.castSucc v) (Fin.last n) else 0) := fun i ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [attachPendant_adj_castSucc_castSucc, attachPendant_adj_castSucc_last]
    congr 1; by_cases hiv : i = v <;> simp [hiv]
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ v (fun _ ↦ 1 - Y (Fin.castSucc v) (Fin.last n))]
  rw [Fin.sum_univ_castSucc]
  simp only [attachPendant_adj_last_castSucc, attachPendant_adj_last_last, zero_mul, add_zero,
    ite_mul, one_mul, Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply]
  have hlast : ∑ j : Fin n, (if j = v then 1 - Y (Fin.last n) j.castSucc else 0) =
      1 - Y (Fin.castSucc v) (Fin.last n) := by
    simp [hsymm]
  rw [hlast]
  ring

/-- **Pendant lemma (`\label{lem:pendant}`, optimal value)**: attaching a pendant vertex increases
`sdpVal` by `1`. -/
theorem sdpVal_attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    (G.attachPendant v).sdpVal = G.sdpVal + 1 := by
  obtain ⟨X₀, hX₀_ell, hX₀_val⟩ := G.exists_mem_optFace
  have hle : ∀ Y ∈ Matrix.elliptope (n + 1),
      (G.attachPendant v).sdpObj Y ≤ G.sdpVal + 1 := fun Y hY ↦ by
    rw [G.sdpObj_attachPendant v hY]
    have h1 := G.sdpObj_le_sdpVal (Matrix.submatrix_mem_elliptope hY Fin.castSucc)
    have h2 := (Matrix.mem_Icc_of_mem_elliptope hY (Fin.castSucc v) (Fin.last n)).1
    linarith
  have hmem := extendPendant_mem_elliptope v hX₀_ell
  have hval : (G.attachPendant v).sdpObj (extendPendant v X₀) = G.sdpVal + 1 := by
    rw [G.sdpObj_attachPendant v hmem, extendPendant_submatrix_castSucc, hX₀_val,
      extendPendant_apply_castSucc_last, Matrix.diag_eq_one_of_mem_elliptope hX₀_ell v]
    ring
  exact (G.attachPendant v).sdpVal_eq_of_forall_le hle hmem hval

/-- Exact characterization of the optimal face after attaching a pendant vertex:
`(G.attachPendant v).optFace = extendPendant v '' G.optFace`. -/
theorem optFace_attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    (G.attachPendant v).optFace = extendPendant v '' G.optFace := by
  ext Y
  rw [WeightedGraph.mem_optFace_iff, G.sdpVal_attachPendant v]
  constructor
  · rintro ⟨hY_ell, hY_obj⟩
    rw [G.sdpObj_attachPendant v hY_ell] at hY_obj
    let X := Y.submatrix Fin.castSucc Fin.castSucc
    have hX_ell : X ∈ Matrix.elliptope n := Matrix.submatrix_mem_elliptope hY_ell Fin.castSucc
    have hX_le := G.sdpObj_le_sdpVal hX_ell
    have hYvl_ge := (Matrix.mem_Icc_of_mem_elliptope hY_ell (Fin.castSucc v) (Fin.last n)).1
    have hX_obj : G.sdpObj X = G.sdpVal := by linarith
    have hYvl_eq : Y (Fin.castSucc v) (Fin.last n) = -1 := by linarith
    let w : Fin (n + 1) → ℝ := Pi.single (Fin.castSucc v) 1 + Pi.single (Fin.last n) 1
    have hYsymm := Matrix.isSymm_of_mem_elliptope hY_ell
    have hYdiag := Matrix.diag_eq_one_of_mem_elliptope hY_ell
    have hquad : star w ⬝ᵥ (Y *ᵥ w) = 0 := by
      simp only [w, star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply,
        hYdiag (Fin.castSucc v), hYdiag (Fin.last n), hYvl_eq,
        hYsymm.apply (Fin.castSucc v) (Fin.last n)]
      ring
    have hmul0 : Y *ᵥ w = 0 :=
      (Matrix.posSemidef_of_mem_elliptope hY_ell).dotProduct_mulVec_zero_iff.mp hquad
    have hY_ext : extendPendant v X = Y := by
      ext a b
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => rw [extendPendant_apply_last_last, hYdiag]
        | cast j =>
          have hj := congrFun hmul0 j.castSucc
          simp only [w, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply,
            Pi.add_apply, Pi.zero_apply] at hj
          rw [extendPendant_apply_last_castSucc, hYsymm.apply j.castSucc (Fin.last n),
            show X v j = Y (Fin.castSucc j) (Fin.castSucc v) from hYsymm.apply _ _]
          linarith
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          have hi := congrFun hmul0 i.castSucc
          simp only [w, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply,
            Pi.add_apply, Pi.zero_apply] at hi
          rw [extendPendant_apply_castSucc_last]
          change -Y i.castSucc v.castSucc = Y i.castSucc (Fin.last n)
          linarith
        | cast j => rw [extendPendant_apply_castSucc_castSucc]; rfl
    exact ⟨X, ⟨hX_ell, hX_obj⟩, hY_ext⟩
  · rintro ⟨X, hX, rfl⟩
    refine ⟨extendPendant_mem_elliptope v hX.1, ?_⟩
    rw [G.sdpObj_attachPendant v (extendPendant_mem_elliptope v hX.1),
      extendPendant_submatrix_castSucc, hX.2, extendPendant_apply_castSucc_last,
      Matrix.diag_eq_one_of_mem_elliptope hX.1 v]
    ring

/-- **Pendant lemma (`\label{lem:pendant}`, optimal rank)**: attaching a pendant vertex preserves
`optRank`. -/
theorem optRank_attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    (G.attachPendant v).optRank = G.optRank := by
  rw [WeightedGraph.optRank_def, WeightedGraph.optRank_def, G.optFace_attachPendant v,
    Set.image_image]
  congr 1; ext k; simp only [Set.mem_image]
  exact ⟨fun ⟨X, hX, hk⟩ ↦
      ⟨X, hX, (rank_extendPendant v (G.optFace_subset_elliptope hX)).symm.trans hk⟩,
    fun ⟨X, hX, hk⟩ ↦
      ⟨X, hX, (rank_extendPendant v (G.optFace_subset_elliptope hX)).trans hk⟩⟩

/-- `extendPendant v X` is the unique optimal solution of `G.attachPendant v` if and only if
`X` is the unique optimal solution of `G`. -/
theorem isUniqueOpt_attachPendant_iff {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (G.attachPendant v).IsUniqueOpt (extendPendant v X) ↔ G.IsUniqueOpt X := by
  have hinj : Function.Injective (extendPendant v) := fun X₁ X₂ h ↦ by
    simpa using congrArg (fun M ↦ M.submatrix Fin.castSucc Fin.castSucc) h
  rw [WeightedGraph.isUniqueOpt_iff, WeightedGraph.isUniqueOpt_iff,
    G.optFace_attachPendant v, ← Set.image_singleton]
  exact (Set.image_injective.mpr hinj).eq_iff

/-- **Pendant lemma (`\label{lem:pendant}`, uniqueness)**: if `G` has a unique optimal solution,
then so does `G.attachPendant v`. -/
theorem exists_isUniqueOpt_attachPendant {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n) :
    (∃ X, G.IsUniqueOpt X) → ∃ X', (G.attachPendant v).IsUniqueOpt X' := by
  rintro ⟨X, hX⟩; exact ⟨extendPendant v X, (G.isUniqueOpt_attachPendant_iff v X).mpr hX⟩

/-- Explicit entrywise formula for the unique optimum of `G.attachPendant v` when `G` has unique
optimum `X`. -/
theorem isUniqueOpt_attachPendant_spec {n : ℕ} (G : WeightedGraph (Fin n)) (v : Fin n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : G.IsUniqueOpt X) :
    ∃ X', (G.attachPendant v).IsUniqueOpt X' ∧
      (∀ i, X' (Fin.castSucc i) (Fin.last n) = -X i v) ∧
      X' (Fin.last n) (Fin.last n) = 1 ∧
      (∀ i j, X' (Fin.castSucc i) (Fin.castSucc j) = X i j) :=
  ⟨extendPendant v X, (G.isUniqueOpt_attachPendant_iff v X).mpr hX,
    fun i ↦ extendPendant_apply_castSucc_last v X i,
    extendPendant_apply_last_last v X,
    fun i j ↦ extendPendant_apply_castSucc_castSucc v X i j⟩

private lemma ofSimpleGraph_attachPendantLeaves_succ {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (k : ℕ) (inst : DecidableRel (G.attachPendantLeaves v (k + 1)).Adj) :
    @WeightedGraph.ofSimpleGraph (Fin (n + (k + 1))) (G.attachPendantLeaves v (k + 1)) inst =
      (@WeightedGraph.ofSimpleGraph (Fin (n + k)) (G.attachPendantLeaves v k)
        (Classical.decRel _)).attachPendant (Fin.castAdd k v) := by
  classical
  have hcongr := ofSimpleGraph_congr_decidable (G.attachPendantLeaves v (k + 1)) inst
    (Classical.decRel _)
  rw [hcongr]
  exact @ofSimpleGraph_attachPendant _ (G.attachPendantLeaves v k) (Fin.castAdd k v)
    (Classical.decRel _) (Classical.decRel _)

/-- On simple graphs, iteratively attaching `k` pendant leaves adds `k` to `sdpVal`. -/
theorem sdpVal_ofSimpleGraph_attachPendantLeaves {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (k : ℕ) [DecidableRel G.Adj] [inst : DecidableRel (G.attachPendantLeaves v k).Adj] :
    (WeightedGraph.ofSimpleGraph (G.attachPendantLeaves v k)).sdpVal =
      (WeightedGraph.ofSimpleGraph G).sdpVal + k := by
  revert inst
  induction k with
  | zero =>
    intro inst
    rw [ofSimpleGraph_congr_decidable (G.attachPendantLeaves v 0) inst
      (by simpa using inferInstanceAs (DecidableRel G.Adj))]
    simp
  | succ k ih =>
    intro inst
    classical
    rw [ofSimpleGraph_attachPendantLeaves_succ G v k inst, sdpVal_attachPendant,
      @ih (Classical.decRel _)]
    push_cast; ring

/-- On simple graphs, iteratively attaching `k` pendant leaves preserves `optRank`. -/
theorem optRank_ofSimpleGraph_attachPendantLeaves {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (k : ℕ) [DecidableRel G.Adj] [inst : DecidableRel (G.attachPendantLeaves v k).Adj] :
    (WeightedGraph.ofSimpleGraph (G.attachPendantLeaves v k)).optRank =
      (WeightedGraph.ofSimpleGraph G).optRank := by
  revert inst
  induction k with
  | zero =>
    intro inst
    rw [ofSimpleGraph_congr_decidable (G.attachPendantLeaves v 0) inst
      (by simpa using inferInstanceAs (DecidableRel G.Adj))]
    rfl
  | succ k ih =>
    intro inst
    classical
    rw [ofSimpleGraph_attachPendantLeaves_succ G v k inst, optRank_attachPendant,
      @ih (Classical.decRel _)]

/-- On simple graphs, iteratively attaching `k` pendant leaves preserves existence of a unique
optimal solution. -/
theorem exists_isUniqueOpt_ofSimpleGraph_attachPendantLeaves {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (k : ℕ) [dG : DecidableRel G.Adj]
    [inst : DecidableRel (G.attachPendantLeaves v k).Adj] :
    (∃ X, (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X) →
      ∃ X', (WeightedGraph.ofSimpleGraph (G.attachPendantLeaves v k)).IsUniqueOpt X' := by
  revert inst
  induction k with
  | zero =>
    intro inst h
    simpa [ofSimpleGraph_congr_decidable G inst dG] using h
  | succ k ih =>
    intro inst h
    classical
    rw [ofSimpleGraph_attachPendantLeaves_succ G v k inst]
    exact exists_isUniqueOpt_attachPendant _ (Fin.castAdd k v) (@ih (Classical.decRel _) h)

end WeightedGraph

end

end MaxCut
