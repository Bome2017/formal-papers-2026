module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Kamiyama, "Small-Scale Magnitude
   Below One for Cyclic Two-Chunk Finite Metric Spaces", arXiv:2606.00707,
   https://arxiv.org/abs/2606.00707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import PaperLib.Geometry.MetricMagnitude.Basic

/-!
# Distance Matrices and Two-Chunk Cyclic Finite Metric Spaces

This module formalizes the foundational definitions and triangle-inequality characterization
from Tsubasa Kamiyama, *Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces*
(`arXiv:2606.00707v1`):

1. **Distance matrices and generated metric spaces**: `IsDistanceMatrix` and
   `GeneratedMetricSpace` (Definitions 2.4 and 2.5), connecting arbitrary finite distance matrices
   to `MetricSpace` and `MagnitudeHomology.distanceMatrix`.
2. **Two-chunk cyclic matrices and spaces**: `cyclicOffset`, `twoChunkMatrix`, `TwoChunkSpace`
   (Definitions 2.6 and 2.7), and the complete necessary and sufficient metric-inequality
   criterion `isDistanceMatrix_twoChunkMatrix_iff` (Lemma 2.8).
3. **Scale functions, balanced condition, and quadratic discriminant**: `twoChunkA`, `twoChunkB`,
   `twoChunkC` (Definition 3.1), `twoChunkNum`, `twoChunkDen` (Definition 3.3), `IsBalanced`
   (Definition 4.1), and `twoChunkOmega` (Corollary 4.4).

## Main declarations

* `Papers.arxiv_2606_00707.IsDistanceMatrix`, `Papers.arxiv_2606_00707.GeneratedMetricSpace`:
  real distance matrix predicate and generated `MetricSpace` carrier.
* `Papers.arxiv_2606_00707.cyclicOffset`, `Papers.arxiv_2606_00707.twoChunkMatrix`,
  `Papers.arxiv_2606_00707.TwoChunkSpace`: $(n, k; \alpha, \beta, \gamma, \delta)$-two-chunk
  cyclic matrix and generated finite metric space on $\mathcal{A} \sqcup \mathcal{B}$.
* `Papers.arxiv_2606_00707.isDistanceMatrix_twoChunkMatrix_iff`: characterization of when
  $D_{n,k}(\alpha, \beta, \gamma, \delta)$ is a distance matrix for $n \ge 3$ and
  $1 \le k \le \lfloor n/2 \rfloor$.
* `Papers.arxiv_2606_00707.twoChunkA`, `Papers.arxiv_2606_00707.twoChunkB`,
  `Papers.arxiv_2606_00707.twoChunkC`, `Papers.arxiv_2606_00707.twoChunkNum`,
  `Papers.arxiv_2606_00707.twoChunkDen`, `Papers.arxiv_2606_00707.IsBalanced`,
  `Papers.arxiv_2606_00707.twoChunkOmega`: scale functions $A(t), B(t), C(t)$, numerator $N(t)$,
  denominator $D(t)$, balanced condition $2(k\gamma + (n-k)\delta) = (n-1)(\alpha+\beta)$, and
  discriminant $\Omega_{n,k}(\alpha, \beta, \gamma, \delta)$.

## Source correspondence

* Source preprint: `small_scale_magnitude_v1.tex`
  (`arXiv:2606.00707v1`).
* `\label{def:finite-metric-space}`, `\label{def:scaled-metric-space}`:
  modeled via canonical Mathlib `[MetricSpace X] [Fintype X] [DecidableEq X]` together with
  `MagnitudeHomology.similarityMatrix`, `MagnitudeHomology.IsWeightingVector`,
  `MagnitudeHomology.metricMagnitude`, and `Metric.finiteMagAt`.
* `\label{def:distance-matrix}`: `IsDistanceMatrix`.
* `\label{def:generated-space}`: `GeneratedMetricSpace`.
* `\label{def:two-chunk-matrix}`: `cyclicOffset`, `twoChunkMatrix`.
* `\label{def:two-chunk-space}`: `TwoChunkSpace`.
* `\label{lem:metric-conditions}`: `isDistanceMatrix_twoChunkMatrix_iff`.
* `\label{def:alpha-beta-gamma-delta}`: `twoChunkA`, `twoChunkB`, `twoChunkC`.
* `\label{def:N-D}`: `twoChunkNum`, `twoChunkDen`.
* `\label{def:balanced-condition}`: `IsBalanced`.
* `\label{eq:Omega-definition}`: `twoChunkOmega`.
-/

@[expose] public section

namespace Papers.arxiv_2606_00707

/-! ### 1. Distance matrices and generated finite metric spaces -/

/-- A real square matrix `D : Matrix ι ι ℝ` is a *distance matrix* if its diagonal entries vanish,
its off-diagonal entries are symmetric and strictly positive, and it satisfies the triangle
inequality `D i j ≤ D i l + D l j` for all `i, j, l : ι`. -/
def IsDistanceMatrix {ι : Type*} (D : Matrix ι ι ℝ) : Prop :=
  (∀ i : ι, D i i = 0) ∧
    (∀ i j : ι, i ≠ j → D i j = D j i ∧ 0 < D i j) ∧
    (∀ i j l : ι, D i j ≤ D i l + D l j)

/-- Definitional characterization of `IsDistanceMatrix`. -/
lemma isDistanceMatrix_def {ι : Type*} (D : Matrix ι ι ℝ) :
    IsDistanceMatrix D ↔
      (∀ i : ι, D i i = 0) ∧
        (∀ i j : ι, i ≠ j → D i j = D j i ∧ 0 < D i j) ∧
        (∀ i j l : ι, D i j ≤ D i l + D l j) :=
  Iff.rfl

/-- Diagonal entries of a distance matrix vanish. -/
theorem IsDistanceMatrix.diag_eq_zero {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsDistanceMatrix D)
    (i : ι) : D i i = 0 :=
  hD.1 i

/-- A distance matrix is symmetric on all pairs `(i, j)`. -/
theorem IsDistanceMatrix.symm {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsDistanceMatrix D)
    (i j : ι) : D i j = D j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · exact (hD.2.1 i j hij).1

/-- Off-diagonal entries of a distance matrix are strictly positive. -/
theorem IsDistanceMatrix.pos_of_ne {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsDistanceMatrix D)
    {i j : ι} (hij : i ≠ j) : 0 < D i j :=
  (hD.2.1 i j hij).2

/-- Distinct indices have nonzero entry in a distance matrix. -/
theorem IsDistanceMatrix.eq_of_eq_zero {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsDistanceMatrix D)
    {i j : ι} (h : D i j = 0) : i = j := by
  by_contra hij
  exact (hD.pos_of_ne hij).ne' h

/-- Triangle inequality for a distance matrix. -/
theorem IsDistanceMatrix.triangle {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsDistanceMatrix D)
    (i j l : ι) : D i j ≤ D i l + D l j :=
  hD.2.2 i j l

/-- The metric space generated by a real distance matrix `D : Matrix ι ι ℝ`, whose underlying set
is indexed by `ι` with metric `dist x y = D x.idx y.idx`. -/
@[ext]
structure GeneratedMetricSpace {ι : Type*} (D : Matrix ι ι ℝ) (hD : IsDistanceMatrix D) where
  /-- Index of the point in `ι`. -/
  idx : ι

namespace GeneratedMetricSpace

variable {ι : Type*} {D : Matrix ι ι ℝ} {hD : IsDistanceMatrix D}

/-- Equivalence between `GeneratedMetricSpace D hD` and its index type `ι`. -/
def equivIdx : GeneratedMetricSpace D hD ≃ ι where
  toFun x := x.idx
  invFun i := ⟨i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivIdx_apply (x : GeneratedMetricSpace D hD) : equivIdx x = x.idx := rfl

@[simp] theorem equivIdx_symm_idx (D : Matrix ι ι ℝ) (hD : IsDistanceMatrix D) (i : ι) :
    (equivIdx (D := D) (hD := hD) |>.symm i).idx = i := rfl

instance [Fintype ι] : Fintype (GeneratedMetricSpace D hD) :=
  Fintype.ofEquiv ι equivIdx.symm

instance [DecidableEq ι] : DecidableEq (GeneratedMetricSpace D hD) :=
  fun x y ↦ decidable_of_iff (x.idx = y.idx) ⟨fun h ↦ GeneratedMetricSpace.ext h, congrArg idx⟩

/-- Metric space structure on `GeneratedMetricSpace D hD` induced by `D`. -/
instance : MetricSpace (GeneratedMetricSpace D hD) where
  dist x y := D x.idx y.idx
  dist_self x := hD.diag_eq_zero x.idx
  dist_comm x y := hD.symm x.idx y.idx
  dist_triangle x y z := hD.triangle x.idx z.idx y.idx
  eq_of_dist_eq_zero h := GeneratedMetricSpace.ext (hD.eq_of_eq_zero h)

@[simp] theorem dist_eq (x y : GeneratedMetricSpace D hD) : dist x y = D x.idx y.idx := rfl

end GeneratedMetricSpace

/-! ### 2. Two-chunk cyclic matrices and metric spaces -/

/-- Cyclic forward offset `(j - i) mod n` in `{0, ..., n - 1}` for `i, j : Fin n`, so that
`j ≡ i + s (mod n)` for some `s ∈ {0, ..., k - 1}` iff `cyclicOffset n i j < k`. -/
def cyclicOffset (n : ℕ) (i j : Fin n) : ℕ :=
  (j.val + n - i.val) % n

/-- Definitional unfolding of `cyclicOffset`. -/
lemma cyclicOffset_def (n : ℕ) (i j : Fin n) : cyclicOffset n i j = (j.val + n - i.val) % n := rfl

/-- When `0 < n`, `cyclicOffset n i j < n`. -/
theorem cyclicOffset_lt {n : ℕ} (hn : 0 < n) (i j : Fin n) : cyclicOffset n i j < n :=
  Nat.mod_lt _ hn

/-- For fixed `i : Fin n` (`0 < n`), `j ↦ ⟨cyclicOffset n i j, ...⟩` is an equivalence on
`Fin n`. -/
def cyclicOffsetEquivRight {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n ≃ Fin n where
  toFun j := ⟨cyclicOffset n i j, cyclicOffset_lt hn i j⟩
  invFun r := ⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩
  left_inv j := Fin.ext <| by
    dsimp only [cyclicOffset]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    by_cases h : j.val + n - i.val < n
    · rw [Nat.mod_eq_of_lt h, show i.val + (j.val + n - i.val) = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - i.val < n),
        show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  right_inv r := Fin.ext <| by
    dsimp only [cyclicOffset]
    have hi : i.val < n := i.isLt
    have hr : r.val < n := r.isLt
    by_cases h : i.val + r.val < n
    · rw [Nat.mod_eq_of_lt h, show i.val + r.val + n - i.val = r.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have hmod : (i.val + r.val) % n = i.val + r.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : i.val + r.val - n < n)]
      rw [hmod, show i.val + r.val - n + n - i.val = r.val by omega, Nat.mod_eq_of_lt hr]

/-- For fixed `j : Fin n` (`0 < n`), `i ↦ ⟨cyclicOffset n i j, ...⟩` is an equivalence on
`Fin n`. -/
def cyclicOffsetEquivLeft {n : ℕ} (hn : 0 < n) (j : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨cyclicOffset n i j, cyclicOffset_lt hn i j⟩
  invFun r := ⟨(j.val + n - r.val) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext <| by
    dsimp only [cyclicOffset]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    by_cases h : j.val + n - i.val < n
    · rw [Nat.mod_eq_of_lt h, show j.val + n - (j.val + n - i.val) = i.val by omega,
        Nat.mod_eq_of_lt hi]
    · rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - i.val < n),
        show j.val + n - (j.val - i.val) = i.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  right_inv r := Fin.ext <| by
    dsimp only [cyclicOffset]
    have hj : j.val < n := j.isLt
    have hr : r.val < n := r.isLt
    by_cases h : j.val + n - r.val < n
    · rw [Nat.mod_eq_of_lt h, show j.val + n - (j.val + n - r.val) = r.val by omega,
        Nat.mod_eq_of_lt hr]
    · rw [show j.val + n - r.val = (j.val - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - r.val < n),
        show j.val + n - (j.val - r.val) = r.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr]

/-- Number of `j : Fin n` with `cyclicOffset n i j < k` equals `k` whenever `k ≤ n`. -/
theorem card_filter_cyclicOffset_right {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k)).card = k := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ i))
  let e := cyclicOffsetEquivRight hn0 i
  have hbij : (Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k)).card =
      (Finset.univ.filter (fun r : Fin n ↦ r.val < k)).card := by
    refine Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun r hr ↦ ?_)
    refine ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply r⟩
    change (e (e.symm r)).val < k
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hr).2
  rw [hbij]
  have hcard : (Finset.univ.filter (fun r : Fin n ↦ r.val < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    have hmk : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hcard, Finset.card_range]

/-- Number of `i : Fin n` with `cyclicOffset n i j < k` equals `k` whenever `k ≤ n`. -/
theorem card_filter_cyclicOffset_left {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k)).card = k := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ j))
  let e := cyclicOffsetEquivLeft hn0 j
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k)).card =
      (Finset.univ.filter (fun r : Fin n ↦ r.val < k)).card := by
    refine Finset.card_bij (fun i _ ↦ e i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun r hr ↦ ?_)
    refine ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply r⟩
    change (e (e.symm r)).val < k
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hr).2
  rw [hbij]
  have hcard : (Finset.univ.filter (fun r : Fin n ↦ r.val < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    have hmk : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hcard, Finset.card_range]

/-- Number of `j : Fin n` with `¬ cyclicOffset n i j < k` equals `n - k` whenever `k ≤ n`. -/
theorem card_filter_not_cyclicOffset_right {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ ¬ cyclicOffset n i j < k)).card = n - k := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ cyclicOffset n i j < k)
  rw [card_filter_cyclicOffset_right hk i, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- Number of `i : Fin n` with `¬ cyclicOffset n i j < k` equals `n - k` whenever `k ≤ n`. -/
theorem card_filter_not_cyclicOffset_left {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ cyclicOffset n i j < k)).card = n - k := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ cyclicOffset n i j < k)
  rw [card_filter_cyclicOffset_left hk j, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- The `(n, k; α, β, γ, δ)`-two-chunk cyclic matrix `D_{n,k}(α, β, γ, δ)` on
`Fin n ⊕ Fin n`, where `Sum.inl i` represents `a_i ∈ A` and `Sum.inr j` represents `b_j ∈ B`. -/
def twoChunkMatrix (n k : ℕ) (α β γ δ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun x y ↦
    match x, y with
    | Sum.inl i, Sum.inl j => if i = j then 0 else α
    | Sum.inr i, Sum.inr j => if i = j then 0 else β
    | Sum.inl i, Sum.inr j => if cyclicOffset n i j < k then γ else δ
    | Sum.inr j, Sum.inl i => if cyclicOffset n i j < k then γ else δ

@[simp, grind =]
lemma twoChunkMatrix_inl_inl (n k : ℕ) (α β γ δ : ℝ) (i j : Fin n) :
    twoChunkMatrix n k α β γ δ (Sum.inl i) (Sum.inl j) = if i = j then 0 else α := rfl

@[simp, grind =]
lemma twoChunkMatrix_inr_inr (n k : ℕ) (α β γ δ : ℝ) (i j : Fin n) :
    twoChunkMatrix n k α β γ δ (Sum.inr i) (Sum.inr j) = if i = j then 0 else β := rfl

@[simp, grind =]
lemma twoChunkMatrix_inl_inr (n k : ℕ) (α β γ δ : ℝ) (i j : Fin n) :
    twoChunkMatrix n k α β γ δ (Sum.inl i) (Sum.inr j) =
      if cyclicOffset n i j < k then γ else δ := rfl

@[simp, grind =]
lemma twoChunkMatrix_inr_inl (n k : ℕ) (α β γ δ : ℝ) (j i : Fin n) :
    twoChunkMatrix n k α β γ δ (Sum.inr j) (Sum.inl i) =
      if cyclicOffset n i j < k then γ else δ := rfl

/-- The `(n, k; α, β, γ, δ)`-two-chunk cyclic finite metric space `X_{n,k}(α, β, γ, δ)`
generated by `twoChunkMatrix n k α β γ δ`. -/
abbrev TwoChunkSpace (n k : ℕ) (α β γ δ : ℝ)
    (hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)) : Type :=
  GeneratedMetricSpace (twoChunkMatrix n k α β γ δ) hD

/-- Cardinality of `TwoChunkSpace n k α β γ δ hD` is `2 * n`. -/
theorem card_twoChunkSpace {n k : ℕ} {α β γ δ : ℝ}
    {hD : IsDistanceMatrix (twoChunkMatrix n k α β γ δ)} :
    Fintype.card (TwoChunkSpace n k α β γ δ hD) = 2 * n := by
  rw [Fintype.card_congr GeneratedMetricSpace.equivIdx, Fintype.card_sum, Fintype.card_fin]
  ring

/-! ### 3. Necessary and sufficient triangle inequalities (Lemma 2.8) -/

private lemma exists_two_cyclicOffset_lt {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n / 2)
    (j : Fin n) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ cyclicOffset n i₁ j < k ∧ cyclicOffset n i₂ j < k := by
  have hk_le : k ≤ n := by omega
  let S := Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k)
  have hcard : 1 < S.card := by
    rw [card_filter_cyclicOffset_left hk_le j]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩

private lemma exists_two_not_cyclicOffset_lt {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n / 2)
    (j : Fin n) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ ¬ cyclicOffset n i₁ j < k ∧ ¬ cyclicOffset n i₂ j < k := by
  have hk_le : k ≤ n := by omega
  let S := Finset.univ.filter (fun i : Fin n ↦ ¬ cyclicOffset n i j < k)
  have hcard : 1 < S.card := by
    rw [card_filter_not_cyclicOffset_left hk_le j]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2⟩

private lemma exists_mixed_cyclicOffset_left {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) (j : Fin n) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ cyclicOffset n i₁ j < k ∧ ¬ cyclicOffset n i₂ j < k := by
  have hk_le : k ≤ n := by omega
  let S₁ := Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k)
  let S₂ := Finset.univ.filter (fun i : Fin n ↦ ¬ cyclicOffset n i j < k)
  have h1 : S₁.Nonempty :=
    Finset.card_pos.mp (by rw [card_filter_cyclicOffset_left hk_le j]; omega)
  have h2 : S₂.Nonempty :=
    Finset.card_pos.mp (by rw [card_filter_not_cyclicOffset_left hk_le j]; omega)
  obtain ⟨i₁, hi₁⟩ := h1
  obtain ⟨i₂, hi₂⟩ := h2
  have hlt1 : cyclicOffset n i₁ j < k := (Finset.mem_filter.mp hi₁).2
  have hlt2 : ¬ cyclicOffset n i₂ j < k := (Finset.mem_filter.mp hi₂).2
  exact ⟨i₁, i₂, fun h ↦ hlt2 (h ▸ hlt1), hlt1, hlt2⟩

private lemma exists_two_cyclicOffset_lt_right {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n / 2) (i : Fin n) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ cyclicOffset n i j₁ < k ∧ cyclicOffset n i j₂ < k := by
  have hk_le : k ≤ n := by omega
  let S := Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k)
  have hcard : 1 < S.card := by
    rw [card_filter_cyclicOffset_right hk_le i]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨j₁, j₂, hne, (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩

private lemma exists_two_not_cyclicOffset_lt_right {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n / 2)
    (i : Fin n) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ¬ cyclicOffset n i j₁ < k ∧ ¬ cyclicOffset n i j₂ < k := by
  have hk_le : k ≤ n := by omega
  let S := Finset.univ.filter (fun j : Fin n ↦ ¬ cyclicOffset n i j < k)
  have hcard : 1 < S.card := by
    rw [card_filter_not_cyclicOffset_right hk_le i]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨j₁, j₂, hne, (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩

private lemma exists_mixed_cyclicOffset_right {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) (i : Fin n) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ cyclicOffset n i j₁ < k ∧ ¬ cyclicOffset n i j₂ < k := by
  have hk_le : k ≤ n := by omega
  let S₁ := Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k)
  let S₂ := Finset.univ.filter (fun j : Fin n ↦ ¬ cyclicOffset n i j < k)
  have h1 : S₁.Nonempty :=
    Finset.card_pos.mp (by rw [card_filter_cyclicOffset_right hk_le i]; omega)
  have h2 : S₂.Nonempty :=
    Finset.card_pos.mp (by rw [card_filter_not_cyclicOffset_right hk_le i]; omega)
  obtain ⟨j₁, hj₁⟩ := h1
  obtain ⟨j₂, hj₂⟩ := h2
  have hlt1 : cyclicOffset n i j₁ < k := (Finset.mem_filter.mp hj₁).2
  have hlt2 : ¬ cyclicOffset n i j₂ < k := (Finset.mem_filter.mp hj₂).2
  exact ⟨j₁, j₂, fun h ↦ hlt2 (h ▸ hlt1), hlt1, hlt2⟩

private lemma side_triangle_le {s d₁ d₂ γ δ : ℝ} (hd₁ : d₁ = γ ∨ d₁ = δ)
    (hd₂ : d₂ = γ ∨ d₂ = δ) (hdiff : d₁ = d₂ → d₁ = γ → s ≤ 2 * γ)
    (h2d : s ≤ 2 * δ) (hsum : s ≤ γ + δ) (hab : |γ - δ| ≤ s) :
    s ≤ d₁ + d₂ ∧ d₁ ≤ s + d₂ := by
  have hab' := abs_sub_le_iff.mp hab
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
  · have h := hdiff rfl rfl; exact ⟨by linarith, by linarith⟩
  · exact ⟨hsum, by linarith [hab'.1]⟩
  · exact ⟨by linarith, by linarith [hab'.2]⟩
  · exact ⟨by linarith, by linarith⟩

private lemma twoChunk_triangle_AA_B {n k : ℕ} (hk : k ≤ n) {α γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ)
    (h2g : 2 ≤ k → α ≤ 2 * γ) (h2d : α ≤ 2 * δ) (hsum : α ≤ γ + δ) (hdiff : |γ - δ| ≤ α)
    (i₁ i₂ j : Fin n) :
    twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inl i₂) ≤
      twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) +
        twoChunkMatrix n k α 1 γ δ (Sum.inr j) (Sum.inl i₂) ∧
    twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) ≤
      twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inl i₂) +
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inr j) ∧
    twoChunkMatrix n k α 1 γ δ (Sum.inr j) (Sum.inl i₁) ≤
      twoChunkMatrix n k α 1 γ δ (Sum.inr j) (Sum.inl i₂) +
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inl i₁) := by
  by_cases h12 : i₁ = i₂
  · subst h12
    simp only [twoChunkMatrix_inl_inl, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl, ↓reduceIte,
      zero_add, add_zero, le_refl, and_true]
    split_ifs <;> linarith
  · have hd₁ : twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) = γ ∨
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) = δ := by
      simp only [twoChunkMatrix_inl_inr]; split_ifs <;> simp
    have hd₂ : twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inr j) = γ ∨
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inr j) = δ := by
      simp only [twoChunkMatrix_inl_inr]; split_ifs <;> simp
    have hpair : twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) =
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inr j) →
        twoChunkMatrix n k α 1 γ δ (Sum.inl i₁) (Sum.inr j) = γ → α ≤ 2 * γ := by
      intro heq hγ₁
      have hγ₂ : twoChunkMatrix n k α 1 γ δ (Sum.inl i₂) (Sum.inr j) = γ := heq.symm.trans hγ₁
      by_cases hgd : γ = δ
      · linarith
      · have hc₁ : cyclicOffset n i₁ j < k := by
          simp only [twoChunkMatrix_inl_inr] at hγ₁
          split_ifs at hγ₁ with hc
          · exact hc
          · exact absurd hγ₁ (Ne.symm hgd)
        have hc₂ : cyclicOffset n i₂ j < k := by
          simp only [twoChunkMatrix_inl_inr] at hγ₂
          split_ifs at hγ₂ with hc
          · exact hc
          · exact absurd hγ₂ (Ne.symm hgd)
        have hk2 : 2 ≤ k := by
          let S := Finset.univ.filter (fun i : Fin n ↦ cyclicOffset n i j < k)
          have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair h12, card_filter_cyclicOffset_left hk j] at hle
          exact hle
        exact h2g hk2
    have htri := side_triangle_le hd₁ hd₂ hpair h2d hsum hdiff
    simp only [twoChunkMatrix_inl_inl, h12, Ne.symm h12, ↓reduceIte, twoChunkMatrix_inr_inl,
      twoChunkMatrix_inl_inr] at htri ⊢
    exact ⟨htri.1, htri.2, by linarith [htri.2]⟩

private lemma twoChunk_triangle_BB_A {n k : ℕ} (hk : k ≤ n) {β γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ)
    (h2g : 2 ≤ k → β ≤ 2 * γ) (h2d : β ≤ 2 * δ) (hsum : β ≤ γ + δ) (hdiff : |γ - δ| ≤ β)
    (i j₁ j₂ : Fin n) :
    twoChunkMatrix n k 1 β γ δ (Sum.inr j₁) (Sum.inr j₂) ≤
      twoChunkMatrix n k 1 β γ δ (Sum.inr j₁) (Sum.inl i) +
        twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) ∧
    twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₁) ≤
      twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) +
        twoChunkMatrix n k 1 β γ δ (Sum.inr j₂) (Sum.inr j₁) ∧
    twoChunkMatrix n k 1 β γ δ (Sum.inr j₁) (Sum.inl i) ≤
      twoChunkMatrix n k 1 β γ δ (Sum.inr j₁) (Sum.inr j₂) +
        twoChunkMatrix n k 1 β γ δ (Sum.inr j₂) (Sum.inl i) := by
  by_cases h12 : j₁ = j₂
  · subst h12
    simp only [twoChunkMatrix_inr_inr, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl, ↓reduceIte,
      zero_add, add_zero, le_refl, and_true]
    split_ifs <;> linarith
  · have hd₁ : twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₁) = γ ∨
        twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₁) = δ := by
      simp only [twoChunkMatrix_inl_inr]; split_ifs <;> simp
    have hd₂ : twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) = γ ∨
        twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) = δ := by
      simp only [twoChunkMatrix_inl_inr]; split_ifs <;> simp
    have hpair : twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₁) =
        twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) →
        twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₁) = γ → β ≤ 2 * γ := by
      intro heq hγ₁
      have hγ₂ : twoChunkMatrix n k 1 β γ δ (Sum.inl i) (Sum.inr j₂) = γ := heq.symm.trans hγ₁
      by_cases hgd : γ = δ
      · linarith
      · have hc₁ : cyclicOffset n i j₁ < k := by
          simp only [twoChunkMatrix_inl_inr] at hγ₁
          split_ifs at hγ₁ with hc
          · exact hc
          · exact absurd hγ₁ (Ne.symm hgd)
        have hc₂ : cyclicOffset n i j₂ < k := by
          simp only [twoChunkMatrix_inl_inr] at hγ₂
          split_ifs at hγ₂ with hc
          · exact hc
          · exact absurd hγ₂ (Ne.symm hgd)
        have hk2 : 2 ≤ k := by
          let S := Finset.univ.filter (fun j : Fin n ↦ cyclicOffset n i j < k)
          have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair h12, card_filter_cyclicOffset_right hk i] at hle
          exact hle
        exact h2g hk2
    have htri := side_triangle_le hd₁ hd₂ hpair h2d hsum hdiff
    simp only [twoChunkMatrix_inr_inr, h12, Ne.symm h12, ↓reduceIte, twoChunkMatrix_inr_inl,
      twoChunkMatrix_inl_inr] at htri ⊢
    exact ⟨htri.1, by linarith [htri.2], htri.2⟩

/-- **Lemma 2.8**: For `n ≥ 3`, `1 ≤ k ≤ ⌊n/2⌋`, and
`α, β, γ, δ > 0`, `twoChunkMatrix n k α β γ δ` is a distance matrix if and only if
1. `max α β ≤ 2 * γ` when `k ≥ 2`,
2. `max α β ≤ 2 * δ`,
3. `max α β ≤ γ + δ`, and
4. `|γ - δ| ≤ min α β`. -/
theorem isDistanceMatrix_twoChunkMatrix_iff {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n / 2) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    IsDistanceMatrix (twoChunkMatrix n k α β γ δ) ↔
      (2 ≤ k → max α β ≤ 2 * γ) ∧
        max α β ≤ 2 * δ ∧
        max α β ≤ γ + δ ∧
        |γ - δ| ≤ min α β := by
  let j₀ : Fin n := ⟨0, by omega⟩
  constructor
  · intro ⟨_, _, htri⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk2
      rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := exists_two_cyclicOffset_lt hk2 hkn j₀
        have h := htri (Sum.inl i₁) (Sum.inl i₂) (Sum.inr j₀)
        simp only [twoChunkMatrix_inl_inl, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hi₁, hi₂, ↓reduceIte] at h
        linarith
      · obtain ⟨j₁, j₂, hne, hj₁, hj₂⟩ := exists_two_cyclicOffset_lt_right hk2 hkn j₀
        have h := htri (Sum.inr j₁) (Sum.inr j₂) (Sum.inl j₀)
        simp only [twoChunkMatrix_inr_inr, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hj₁, hj₂, ↓reduceIte] at h
        linarith
    · rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := exists_two_not_cyclicOffset_lt hn hkn j₀
        have h := htri (Sum.inl i₁) (Sum.inl i₂) (Sum.inr j₀)
        simp only [twoChunkMatrix_inl_inl, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hi₁, hi₂, ↓reduceIte] at h
        linarith
      · obtain ⟨j₁, j₂, hne, hj₁, hj₂⟩ := exists_two_not_cyclicOffset_lt_right hn hkn j₀
        have h := htri (Sum.inr j₁) (Sum.inr j₂) (Sum.inl j₀)
        simp only [twoChunkMatrix_inr_inr, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hj₁, hj₂, ↓reduceIte] at h
        linarith
    · rw [max_le_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := exists_mixed_cyclicOffset_left hn hk1 hkn j₀
        have h := htri (Sum.inl i₁) (Sum.inl i₂) (Sum.inr j₀)
        simp only [twoChunkMatrix_inl_inl, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hi₁, hi₂, ↓reduceIte] at h
        exact h
      · obtain ⟨j₁, j₂, hne, hj₁, hj₂⟩ := exists_mixed_cyclicOffset_right hn hk1 hkn j₀
        have h := htri (Sum.inr j₁) (Sum.inr j₂) (Sum.inl j₀)
        simp only [twoChunkMatrix_inr_inr, twoChunkMatrix_inl_inr, twoChunkMatrix_inr_inl,
          hne, hj₁, hj₂, ↓reduceIte] at h
        exact h
    · rw [le_min_iff, abs_sub_le_iff, abs_sub_le_iff]
      obtain ⟨i₁, i₂, hneA, hi₁, hi₂⟩ := exists_mixed_cyclicOffset_left hn hk1 hkn j₀
      obtain ⟨j₁, j₂, hneB, hj₁, hj₂⟩ := exists_mixed_cyclicOffset_right hn hk1 hkn j₀
      have hA1 := htri (Sum.inl i₁) (Sum.inr j₀) (Sum.inl i₂)
      have hA2 := htri (Sum.inl i₂) (Sum.inr j₀) (Sum.inl i₁)
      have hB1 := htri (Sum.inr j₁) (Sum.inl j₀) (Sum.inr j₂)
      have hB2 := htri (Sum.inr j₂) (Sum.inl j₀) (Sum.inr j₁)
      simp only [twoChunkMatrix_inl_inl, twoChunkMatrix_inr_inr, twoChunkMatrix_inl_inr,
        twoChunkMatrix_inr_inl, hneA, hneA.symm, hneB, hneB.symm, hi₁, hi₂, hj₁, hj₂,
        ↓reduceIte] at hA1 hA2 hB1 hB2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h2g, h2d, hsum, hdiff⟩
    rw [max_le_iff] at h2d hsum
    rw [le_min_iff] at hdiff
    have hAA := twoChunk_triangle_AA_B (by omega : k ≤ n) hγ hδ
      (fun hk2 ↦ (max_le_iff.mp (h2g hk2)).1) h2d.1 hsum.1 hdiff.1
    have hBB := twoChunk_triangle_BB_A (by omega : k ≤ n) hγ hδ
      (fun hk2 ↦ (max_le_iff.mp (h2g hk2)).2) h2d.2 hsum.2 hdiff.2
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | j) <;> simp
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
        simp [hij, hij.symm, hα]
      · by_cases hc : cyclicOffset n i₁ j₂ < k <;> simp [hc, hγ, hδ]
      · by_cases hc : cyclicOffset n i₂ j₁ < k <;> simp [hc, hγ, hδ]
      · have hij : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
        simp [hij, hij.symm, hβ]
    · rintro (i₁ | j₁) (i₂ | j₂) (i₃ | j₃)
      · simp only [twoChunkMatrix_inl_inl]; split_ifs <;> simp_all <;> linarith
      · simpa using (hAA i₁ i₂ j₃).1
      · simpa using (hAA i₁ i₃ j₂).2.1
      · simpa using (hBB i₁ j₂ j₃).2.1
      · simpa using (hAA i₂ i₃ j₁).2.2
      · simpa using (hBB i₂ j₁ j₃).2.2
      · simpa using (hBB i₃ j₁ j₂).1
      · simp only [twoChunkMatrix_inr_inr]; split_ifs <;> simp_all <;> linarith

/-! ### 4. Scale functions, balanced condition, and discriminant $\Omega_{n,k}$ -/

/-- Intra-chunk similarity row sum `A(t) = 1 + (n - 1) e^{-t α}` for block `A`
(Definition 3.1). -/
noncomputable def twoChunkA (n : ℕ) (α t : ℝ) : ℝ :=
  1 + ((n : ℝ) - 1) * Real.exp (-t * α)

/-- Definitional unfolding of `twoChunkA`. -/
lemma twoChunkA_def (n : ℕ) (α t : ℝ) :
    twoChunkA n α t = 1 + ((n : ℝ) - 1) * Real.exp (-t * α) := rfl

/-- Intra-chunk similarity row sum `B(t) = 1 + (n - 1) e^{-t β}` for block `B`
(Definition 3.1). -/
noncomputable def twoChunkB (n : ℕ) (β t : ℝ) : ℝ :=
  1 + ((n : ℝ) - 1) * Real.exp (-t * β)

/-- Definitional unfolding of `twoChunkB`. -/
lemma twoChunkB_def (n : ℕ) (β t : ℝ) :
    twoChunkB n β t = 1 + ((n : ℝ) - 1) * Real.exp (-t * β) := rfl

/-- Cross-chunk similarity row sum `C(t) = k e^{-t γ} + (n - k) e^{-t δ}`
(Definition 3.1). -/
noncomputable def twoChunkC (n k : ℕ) (γ δ t : ℝ) : ℝ :=
  (k : ℝ) * Real.exp (-t * γ) + ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ)

/-- Definitional unfolding of `twoChunkC`. -/
lemma twoChunkC_def (n k : ℕ) (γ δ t : ℝ) :
    twoChunkC n k γ δ t = (k : ℝ) * Real.exp (-t * γ) + ((n : ℝ) - (k : ℝ)) * Real.exp (-t * δ) :=
  rfl

/-- Numerator `N(t) = n (A(t) + B(t) - 2 C(t))` in the two-chunk magnitude formula
(Definition 3.3). -/
noncomputable def twoChunkNum (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  (n : ℝ) * (twoChunkA n α t + twoChunkB n β t - 2 * twoChunkC n k γ δ t)

/-- Definitional unfolding of `twoChunkNum`. -/
lemma twoChunkNum_def (n k : ℕ) (α β γ δ t : ℝ) :
    twoChunkNum n k α β γ δ t =
      (n : ℝ) * (twoChunkA n α t + twoChunkB n β t - 2 * twoChunkC n k γ δ t) := rfl

/-- Denominator `D(t) = A(t) B(t) - C(t)^2` in the two-chunk magnitude formula
(Definition 3.3). -/
noncomputable def twoChunkDen (n k : ℕ) (α β γ δ t : ℝ) : ℝ :=
  twoChunkA n α t * twoChunkB n β t - (twoChunkC n k γ δ t) ^ 2

/-- Definitional unfolding of `twoChunkDen`. -/
lemma twoChunkDen_def (n k : ℕ) (α β γ δ t : ℝ) :
    twoChunkDen n k α β γ δ t = twoChunkA n α t * twoChunkB n β t - (twoChunkC n k γ δ t) ^ 2 :=
  rfl

/-- The *balanced condition* `2 (k γ + (n - k) δ) = (n - 1) (α + β)` on the parameters of an
`(n, k; α, β, γ, δ)`-two-chunk cyclic metric space
(Definition 4.1). -/
def IsBalanced (n k : ℕ) (α β γ δ : ℝ) : Prop :=
  2 * ((k : ℝ) * γ + ((n : ℝ) - (k : ℝ)) * δ) = ((n : ℝ) - 1) * (α + β)

/-- Definitional characterization of `IsBalanced`. -/
lemma isBalanced_def (n k : ℕ) (α β γ δ : ℝ) :
    IsBalanced n k α β γ δ ↔
      2 * ((k : ℝ) * γ + ((n : ℝ) - (k : ℝ)) * δ) = ((n : ℝ) - 1) * (α + β) :=
  Iff.rfl

/-- Quadratic discriminant `Ω_{n,k}(α, β, γ, δ) = 2 (n - 1) (α^2 + β^2) - 4 k (n - k) (γ - δ)^2`
appearing in the balanced small-scale magnitude formula (Corollary 4.4). -/
def twoChunkOmega (n k : ℕ) (α β γ δ : ℝ) : ℝ :=
  2 * ((n : ℝ) - 1) * (α ^ 2 + β ^ 2) -
    4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (γ - δ) ^ 2

/-- Definitional unfolding of `twoChunkOmega`. -/
lemma twoChunkOmega_def (n k : ℕ) (α β γ δ : ℝ) :
    twoChunkOmega n k α β γ δ =
      2 * ((n : ℝ) - 1) * (α ^ 2 + β ^ 2) -
        4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (γ - δ) ^ 2 := rfl

end Papers.arxiv_2606_00707
