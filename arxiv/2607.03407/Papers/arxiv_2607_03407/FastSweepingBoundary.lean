module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03407.FastSweepingOperators

/-!
# Outflow Boundary Conditions and Directional Fast Sweeping Operators

Formalization of the outflow linear-extrapolation boundary update operators, the four Gauss–Seidel
directional sweeping orders, pointwise node updates, single directional sweeps, complete
four-direction sweep sets, and boundary invariance and descent theorems from Jonathan Valyou,
Jeremy Brandman, and Sanghyun Lee, *Optimal mean-time path planning for unmanned underwater
vehicles: a Hamilton–Jacobi approach* (`arXiv:2607.03407v1`,
`SpringerJournal/revision_v1_nocolor_nocomments.tex`).
All declarations depend only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_03407.lfOutflowEdge`, `Papers.arxiv_2607_03407.lfOutflowEdge_def`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_apply`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_le_prev`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_monotone`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_const`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_eq_extrap`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_affine`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_not_monotone_second`: one-dimensional outflow
  linear-extrapolation boundary update and its algebraic/monotonicity properties.
* `Papers.arxiv_2607_03407.lfApplyBoundary`, `Papers.arxiv_2607_03407.lfApplyBoundary_def`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_interior`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_left`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_right`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_bottom`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_top`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_le_prev`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_affine`: four-face outflow boundary operator,
  interior invariance, face evaluations, boundary descent, and affine exactness.
* `Papers.arxiv_2607_03407.SweepDir`, `Papers.arxiv_2607_03407.sweepIndices`,
  `Papers.arxiv_2607_03407.sweepIndices_def`, `Papers.arxiv_2607_03407.mem_sweepIndices`,
  `Papers.arxiv_2607_03407.sweepIndices_length`,
  `Papers.arxiv_2607_03407.sweepIndices_nodup`, `Papers.arxiv_2607_03407.updateGridNode`,
  `Papers.arxiv_2607_03407.updateGridNode_def`,
  `Papers.arxiv_2607_03407.updateGridNode_apply`: four Gauss–Seidel sweep directions,
  enumeration of interior grid nodes, and single-entry grid matrix update.
* `Papers.arxiv_2607_03407.lfInteriorSweep`, `Papers.arxiv_2607_03407.lfInteriorSweep_def`,
  `Papers.arxiv_2607_03407.lfSweep`, `Papers.arxiv_2607_03407.lfSweep_def`,
  `Papers.arxiv_2607_03407.lfSweepSet`, `Papers.arxiv_2607_03407.lfSweepSet_def`,
  `Papers.arxiv_2607_03407.lfInteriorSweep_boundary`,
  `Papers.arxiv_2607_03407.lfSweep_boundary_le`,
  `Papers.arxiv_2607_03407.lfSweepSet_boundary_le`: directional interior sweeps, single
  directional LFFS sweeps, complete four-direction sweep sets, and boundary invariance/descent.

## Source correspondence

Anchored to the outflow boundary and directional fast sweeping discretization in
`SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):

* Outflow extrapolation boundary update:
  `Papers.arxiv_2607_03407.lfOutflowEdge`, `Papers.arxiv_2607_03407.lfApplyBoundary`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_le_prev`,
  `Papers.arxiv_2607_03407.lfOutflowEdge_monotone`,
  `Papers.arxiv_2607_03407.lfApplyBoundary_le_prev`.
* Four Gauss–Seidel directional sweeps and full sweep set: `Papers.arxiv_2607_03407.SweepDir`,
  `Papers.arxiv_2607_03407.sweepIndices`, `Papers.arxiv_2607_03407.lfInteriorSweep`,
  `Papers.arxiv_2607_03407.lfSweep`, `Papers.arxiv_2607_03407.lfSweepSet`,
  `Papers.arxiv_2607_03407.lfInteriorSweep_boundary`,
  `Papers.arxiv_2607_03407.lfSweep_boundary_le`,
  `Papers.arxiv_2607_03407.lfSweepSet_boundary_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03407

/-! ### Outflow Extrapolation Boundary Conditions -/

/-- One-dimensional outflow linear-extrapolation boundary update
`min (max (2 * a - b) b) prev`, where `a` is the adjacent interior value, `b` is the next
interior value, and `prev` is the previous boundary value. -/
def lfOutflowEdge (a b prev : ℝ) : ℝ :=
  min (max (2 * a - b) b) prev

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfOutflowEdge`. -/
lemma lfOutflowEdge_def (a b prev : ℝ) :
    lfOutflowEdge a b prev = min (max (2 * a - b) b) prev := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.lfOutflowEdge`. -/
@[simp, grind =]
lemma lfOutflowEdge_apply (a b prev : ℝ) :
    lfOutflowEdge a b prev = min (max (2 * a - b) b) prev := by rfl

/-- `Papers.arxiv_2607_03407.lfOutflowEdge` never exceeds the previous boundary value
`prev`. -/
theorem lfOutflowEdge_le_prev (a b prev : ℝ) :
    lfOutflowEdge a b prev ≤ prev :=
  min_le_right _ _

/-- `Papers.arxiv_2607_03407.lfOutflowEdge` is monotone nondecreasing in the adjacent interior
value `a` and the previous boundary value `prev`. -/
theorem lfOutflowEdge_monotone {a a' b prev prev' : ℝ} (ha : a ≤ a') (hprev : prev ≤ prev') :
    lfOutflowEdge a b prev ≤ lfOutflowEdge a' b prev' := by
  rw [lfOutflowEdge_apply, lfOutflowEdge_apply]
  exact min_le_min (max_le_max_right b (by linarith)) hprev

/-- Evaluation of `Papers.arxiv_2607_03407.lfOutflowEdge` when both adjacent interior values
equal `a`. -/
theorem lfOutflowEdge_const (a prev : ℝ) :
    lfOutflowEdge a a prev = min a prev := by
  rw [lfOutflowEdge_apply]
  have h : 2 * a - a = a := by ring
  rw [h, max_self]

/-- Exact linear extrapolation recovery when `b ≤ a` and `2 * a - b ≤ prev`. -/
theorem lfOutflowEdge_eq_extrap {a b prev : ℝ} (hba : b ≤ a) (hprev : 2 * a - b ≤ prev) :
    lfOutflowEdge a b prev = 2 * a - b := by
  rw [lfOutflowEdge_apply, max_eq_left (by linarith), min_eq_left hprev]

/-- Exact preservation of an affine boundary triple `(u₀ + s, u₀ + 2 * s, u₀)`. -/
theorem lfOutflowEdge_affine (u₀ s : ℝ) :
    lfOutflowEdge (u₀ + s) (u₀ + 2 * s) u₀ = u₀ := by
  rw [lfOutflowEdge_apply]
  have h : 2 * (u₀ + s) - (u₀ + 2 * s) = u₀ := by ring
  rw [h, min_eq_right (le_max_left _ _)]

/-- Witness that `Papers.arxiv_2607_03407.lfOutflowEdge` is not monotone in its second interior
argument `b`: increasing `b` from `0` to `1` decreases `lfOutflowEdge 1 b 10` from `2` to `1`. -/
theorem lfOutflowEdge_not_monotone_second :
    lfOutflowEdge 1 1 10 < lfOutflowEdge 1 0 10 := by
  norm_num [lfOutflowEdge_apply]

/-- Four-boundary outflow extrapolation operator enforcing boundary updates on `i = 0`,
`i = m₁ + 1`, `j = 0`, and `j = m₂ + 1` in `Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ`, clamping
depth-2 indices via `min 2 (m + 1)` and `m - 1` so all dimensions `m₁ m₂ : ℕ` are well-defined. -/
def lfApplyBoundary {m₁ m₂ : ℕ}
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  let u₁ : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 then
        lfOutflowEdge (u_new ⟨1, by omega⟩ j) (u_new ⟨min 2 (m₁ + 1), by omega⟩ j)
          (u_prev i j)
      else if i.1 = m₁ + 1 then
        lfOutflowEdge (u_new ⟨m₁, by omega⟩ j) (u_new ⟨m₁ - 1, by omega⟩ j) (u_prev i j)
      else u_new i j
  Matrix.of fun i j ↦
    if j.1 = 0 then
      lfOutflowEdge (u₁ i ⟨1, by omega⟩) (u₁ i ⟨min 2 (m₂ + 1), by omega⟩) (u_prev i j)
    else if j.1 = m₂ + 1 then
      lfOutflowEdge (u₁ i ⟨m₂, by omega⟩) (u₁ i ⟨m₂ - 1, by omega⟩) (u_prev i j)
    else u₁ i j

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfApplyBoundary`. -/
lemma lfApplyBoundary_def {m₁ m₂ : ℕ}
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfApplyBoundary u_new u_prev =
      let u₁ : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
        Matrix.of fun i j ↦
          if i.1 = 0 then
            lfOutflowEdge (u_new ⟨1, by omega⟩ j) (u_new ⟨min 2 (m₁ + 1), by omega⟩ j)
              (u_prev i j)
          else if i.1 = m₁ + 1 then
            lfOutflowEdge (u_new ⟨m₁, by omega⟩ j) (u_new ⟨m₁ - 1, by omega⟩ j) (u_prev i j)
          else u_new i j
      Matrix.of fun i j ↦
        if j.1 = 0 then
          lfOutflowEdge (u₁ i ⟨1, by omega⟩) (u₁ i ⟨min 2 (m₂ + 1), by omega⟩) (u_prev i j)
        else if j.1 = m₂ + 1 then
          lfOutflowEdge (u₁ i ⟨m₂, by omega⟩) (u₁ i ⟨m₂ - 1, by omega⟩) (u_prev i j)
        else u₁ i j := by rfl

/-- `Papers.arxiv_2607_03407.lfApplyBoundary` leaves every interior entry `(1 + j₁.1, 1 + j₂.1)`
equal to `u_new`. -/
@[simp, grind =]
theorem lfApplyBoundary_interior {m₁ m₂ : ℕ}
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lfApplyBoundary u_new u_prev (interiorIdx j₁) (interiorIdx j₂) =
      u_new (interiorIdx j₁) (interiorIdx j₂) := by
  have hj₁0 : (interiorIdx j₁).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₁m : (interiorIdx j₁).1 ≠ m₁ + 1 := by rw [interiorIdx_val]; omega
  have hj₂0 : (interiorIdx j₂).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₂m : (interiorIdx j₂).1 ≠ m₂ + 1 := by rw [interiorIdx_val]; omega
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  simp only [hj₁0, hj₁m, hj₂0, hj₂m, ↓reduceIte]

/-- Left-boundary evaluation of `Papers.arxiv_2607_03407.lfApplyBoundary` at `(0, 1 + j₂.1)`
when `2 ≤ m₁`. -/
theorem lfApplyBoundary_left {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁)
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₂ : Fin m₂) :
    lfApplyBoundary u_new u_prev ⟨0, by omega⟩ (interiorIdx j₂) =
      lfOutflowEdge (u_new ⟨1, by omega⟩ (interiorIdx j₂))
        (u_new ⟨2, by omega⟩ (interiorIdx j₂))
        (u_prev ⟨0, by omega⟩ (interiorIdx j₂)) := by
  have hj₂0 : (interiorIdx j₂).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₂m : (interiorIdx j₂).1 ≠ m₂ + 1 := by rw [interiorIdx_val]; omega
  have hmin : min 2 (m₁ + 1) = 2 := Nat.min_eq_left (by omega)
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  simp only [hj₂0, hj₂m, ↓reduceIte, hmin]

/-- Right-boundary evaluation of `Papers.arxiv_2607_03407.lfApplyBoundary` at
`(m₁ + 1, 1 + j₂.1)` when `2 ≤ m₁`. -/
theorem lfApplyBoundary_right {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁)
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₂ : Fin m₂) :
    lfApplyBoundary u_new u_prev ⟨m₁ + 1, by omega⟩ (interiorIdx j₂) =
      lfOutflowEdge (u_new ⟨m₁, by omega⟩ (interiorIdx j₂))
        (u_new ⟨m₁ - 1, by omega⟩ (interiorIdx j₂))
        (u_prev ⟨m₁ + 1, by omega⟩ (interiorIdx j₂)) := by
  have hj₂0 : (interiorIdx j₂).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₂m : (interiorIdx j₂).1 ≠ m₂ + 1 := by rw [interiorIdx_val]; omega
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  simp only [hj₂0, hj₂m, Nat.add_one_ne_zero, ↓reduceIte]

/-- Bottom-boundary evaluation of `Papers.arxiv_2607_03407.lfApplyBoundary` at `(1 + j₁.1, 0)`
when `2 ≤ m₂`. -/
theorem lfApplyBoundary_bottom {m₁ m₂ : ℕ} (hm₂ : 2 ≤ m₂)
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) :
    lfApplyBoundary u_new u_prev (interiorIdx j₁) ⟨0, by omega⟩ =
      lfOutflowEdge (u_new (interiorIdx j₁) ⟨1, by omega⟩)
        (u_new (interiorIdx j₁) ⟨2, by omega⟩)
        (u_prev (interiorIdx j₁) ⟨0, by omega⟩) := by
  have hj₁0 : (interiorIdx j₁).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₁m : (interiorIdx j₁).1 ≠ m₁ + 1 := by rw [interiorIdx_val]; omega
  have hmin : min 2 (m₂ + 1) = 2 := Nat.min_eq_left (by omega)
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  simp only [hj₁0, hj₁m, ↓reduceIte, hmin]

/-- Top-boundary evaluation of `Papers.arxiv_2607_03407.lfApplyBoundary` at
`(1 + j₁.1, m₂ + 1)` when `2 ≤ m₂`. -/
theorem lfApplyBoundary_top {m₁ m₂ : ℕ} (hm₂ : 2 ≤ m₂)
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) :
    lfApplyBoundary u_new u_prev (interiorIdx j₁) ⟨m₂ + 1, by omega⟩ =
      lfOutflowEdge (u_new (interiorIdx j₁) ⟨m₂, by omega⟩)
        (u_new (interiorIdx j₁) ⟨m₂ - 1, by omega⟩)
        (u_prev (interiorIdx j₁) ⟨m₂ + 1, by omega⟩) := by
  have hj₁0 : (interiorIdx j₁).1 ≠ 0 := by rw [interiorIdx_val]; omega
  have hj₁m : (interiorIdx j₁).1 ≠ m₁ + 1 := by rw [interiorIdx_val]; omega
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  simp only [hj₁0, hj₁m, Nat.add_one_ne_zero, ↓reduceIte]

/-- At every boundary node `(i, j)` (where `i = 0`, `i = m₁ + 1`, `j = 0`, or `j = m₂ + 1`),
`Papers.arxiv_2607_03407.lfApplyBoundary u_new u_prev i j` is at most `u_prev i j`. -/
theorem lfApplyBoundary_le_prev {m₁ m₂ : ℕ}
    (u_new u_prev : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2))
    (hb : i.1 = 0 ∨ i.1 = m₁ + 1 ∨ j.1 = 0 ∨ j.1 = m₂ + 1) :
    lfApplyBoundary u_new u_prev i j ≤ u_prev i j := by
  rw [lfApplyBoundary_def]; dsimp only [Matrix.of_apply]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, lfOutflowEdge_le_prev]
  · by_cases hjm : j.1 = m₂ + 1
    · simp only [hjm, Nat.add_one_ne_zero, ↓reduceIte, lfOutflowEdge_le_prev]
    · rcases hb with hi0 | him | hj0' | hjm'
      · simp only [hj0, hjm, hi0, ↓reduceIte, lfOutflowEdge_le_prev]
      · simp only [hj0, hjm, him, Nat.add_one_ne_zero, ↓reduceIte, lfOutflowEdge_le_prev]
      · exact absurd hj0' hj0
      · exact absurd hjm' hjm

/-- For `1 ≤ m₁` and `1 ≤ m₂`, any affine grid `u(i₁, i₂) = a * x₁ + b * x₂ + d` is fixed by
`Papers.arxiv_2607_03407.lfApplyBoundary u u`. -/
theorem lfApplyBoundary_affine {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ a b d : ℝ)
    {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d) :
    lfApplyBoundary u u = u := by
  have hmin₁ : min 2 (m₁ + 1) = 2 := Nat.min_eq_left (by omega)
  have hmin₂ : min 2 (m₂ + 1) = 2 := Nat.min_eq_left (by omega)
  let u₁ : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 then
        lfOutflowEdge (u ⟨1, by omega⟩ j) (u ⟨min 2 (m₁ + 1), by omega⟩ j) (u i j)
      else if i.1 = m₁ + 1 then
        lfOutflowEdge (u ⟨m₁, by omega⟩ j) (u ⟨m₁ - 1, by omega⟩ j) (u i j)
      else u i j
  have hu₁ : ∀ i j, u₁ i j = u i j := by
    intro i j; dsimp only [u₁, Matrix.of_apply]
    split_ifs with hi0 him
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hu ⟨1, by omega⟩ j, hu ⟨min 2 (m₁ + 1), by omega⟩ j, hu ⟨0, by omega⟩ j]
      simp only [gridNode_apply_zero, gridNode_apply_one, Nat.cast_zero, zero_mul, add_zero,
        Nat.cast_one, one_mul, hmin₁, Nat.cast_ofNat]
      have h1 : a * (x₀ 0 + dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d =
          (a * x₀ 0 + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d) + a * dx₁ := by ring
      have h2 : a * (x₀ 0 + 2 * dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d =
          (a * x₀ 0 + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d) + 2 * (a * dx₁) := by ring
      rw [h1, h2]; exact lfOutflowEdge_affine _ (a * dx₁)
    · have hi_eq : i = ⟨m₁ + 1, by omega⟩ := Fin.ext him
      rw [hi_eq, hu ⟨m₁, by omega⟩ j, hu ⟨m₁ - 1, by omega⟩ j, hu ⟨m₁ + 1, by omega⟩ j]
      simp only [gridNode_apply_zero, gridNode_apply_one, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hm₁]
      have h1 : a * (x₀ 0 + (m₁ : ℝ) * dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d =
          (a * (x₀ 0 + ((m₁ : ℝ) + 1) * dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d) +
            (-(a * dx₁)) := by ring
      have h2 : a * (x₀ 0 + ((m₁ : ℝ) - 1) * dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d =
          (a * (x₀ 0 + ((m₁ : ℝ) + 1) * dx₁) + b * (x₀ 1 + (j.1 : ℝ) * dx₂) + d) +
            2 * (-(a * dx₁)) := by ring
      rw [h1, h2]; exact lfOutflowEdge_affine _ (-(a * dx₁))
    · rfl
  ext i j; rw [lfApplyBoundary_def]
  change (Matrix.of fun i j ↦
    if j.1 = 0 then
      lfOutflowEdge (u₁ i ⟨1, by omega⟩) (u₁ i ⟨min 2 (m₂ + 1), by omega⟩) (u i j)
    else if j.1 = m₂ + 1 then
      lfOutflowEdge (u₁ i ⟨m₂, by omega⟩) (u₁ i ⟨m₂ - 1, by omega⟩) (u i j)
    else u₁ i j) i j = u i j
  dsimp only [Matrix.of_apply]
  split_ifs with hj0 hjm
  · rw [hu₁, hu₁]
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq, hu i ⟨1, by omega⟩, hu i ⟨min 2 (m₂ + 1), by omega⟩, hu i ⟨0, by omega⟩]
    simp only [gridNode_apply_zero, gridNode_apply_one, Nat.cast_zero, zero_mul, add_zero,
      Nat.cast_one, one_mul, hmin₂, Nat.cast_ofNat]
    have h1 : a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + dx₂) + d =
        (a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * x₀ 1 + d) + b * dx₂ := by ring
    have h2 : a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + 2 * dx₂) + d =
        (a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * x₀ 1 + d) + 2 * (b * dx₂) := by ring
    rw [h1, h2]; exact lfOutflowEdge_affine _ (b * dx₂)
  · rw [hu₁, hu₁]
    have hj_eq : j = ⟨m₂ + 1, by omega⟩ := Fin.ext hjm
    rw [hj_eq, hu i ⟨m₂, by omega⟩, hu i ⟨m₂ - 1, by omega⟩, hu i ⟨m₂ + 1, by omega⟩]
    simp only [gridNode_apply_zero, gridNode_apply_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hm₂]
    have h1 : a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + (m₂ : ℝ) * dx₂) + d =
        (a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + ((m₂ : ℝ) + 1) * dx₂) + d) +
          (-(b * dx₂)) := by ring
    have h2 : a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + ((m₂ : ℝ) - 1) * dx₂) + d =
        (a * (x₀ 0 + (i.1 : ℝ) * dx₁) + b * (x₀ 1 + ((m₂ : ℝ) + 1) * dx₂) + d) +
          2 * (-(b * dx₂)) := by ring
    rw [h1, h2]; exact lfOutflowEdge_affine _ (-(b * dx₂))
  · exact hu₁ i j

/-! ### Four Gauss–Seidel Sweeps and Boundary Descent -/

/-- The four Gauss–Seidel directional sweep orders over interior nodes `(j₁, j₂)`:
* `incInc`: `j₁ = 1..m₁`, `j₂ = 1..m₂`
* `decInc`: `j₁ = m₁..1`, `j₂ = 1..m₂`
* `incDec`: `j₁ = 1..m₁`, `j₂ = m₂..1`
* `decDec`: `j₁ = m₁..1`, `j₂ = m₂..1` -/
inductive SweepDir : Type
  | incInc
  | decInc
  | incDec
  | decDec
  deriving DecidableEq, Repr

/-- Ordered list of interior node pairs `Fin m₁ × Fin m₂` corresponding to a directional sweep
`dir : Papers.arxiv_2607_03407.SweepDir`. -/
def sweepIndices (m₁ m₂ : ℕ) (dir : SweepDir) : List (Fin m₁ × Fin m₂) :=
  let rows : List (Fin m₁) := match dir with
    | .incInc | .incDec => List.finRange m₁
    | .decInc | .decDec => (List.finRange m₁).reverse
  let cols : List (Fin m₂) := match dir with
    | .incInc | .decInc => List.finRange m₂
    | .incDec | .decDec => (List.finRange m₂).reverse
  rows.flatMap fun j₁ ↦ cols.map fun j₂ ↦ (j₁, j₂)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.sweepIndices`. -/
lemma sweepIndices_def (m₁ m₂ : ℕ) (dir : SweepDir) :
    sweepIndices m₁ m₂ dir =
      let rows : List (Fin m₁) := match dir with
        | .incInc | .incDec => List.finRange m₁
        | .decInc | .decDec => (List.finRange m₁).reverse
      let cols : List (Fin m₂) := match dir with
        | .incInc | .decInc => List.finRange m₂
        | .incDec | .decDec => (List.finRange m₂).reverse
      rows.flatMap fun j₁ ↦ cols.map fun j₂ ↦ (j₁, j₂) := by rfl

/-- Each directional sweep visits every interior node `(j₁, j₂)` in `Fin m₁ × Fin m₂`. -/
theorem mem_sweepIndices {m₁ m₂ : ℕ} (dir : SweepDir) (p : Fin m₁ × Fin m₂) :
    p ∈ sweepIndices m₁ m₂ dir := by
  rw [sweepIndices_def, List.mem_flatMap]
  refine ⟨p.1, ?_, List.mem_map.mpr ⟨p.2, ?_, rfl⟩⟩
  · cases dir <;> simp [List.mem_finRange]
  · cases dir <;> simp [List.mem_finRange]

private lemma nodup_flatMap_prod {α β : Type*} {l₁ : List α} {l₂ : List β}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (l₁.flatMap fun a ↦ l₂.map fun b ↦ (a, b)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a _ ↦ h₂.map fun _ _ h ↦ (Prod.ext_iff.mp h).2, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i₁ i₂ hi₁ hi₂ hlt x hx₁ hx₂
  simp only [List.mem_map, Prod.ext_iff] at hx₁ hx₂
  rcases hx₁ with ⟨b₁, _, ha₁, _⟩
  rcases hx₂ with ⟨b₂, _, ha₂, _⟩
  rw [List.nodup_iff_injective_getElem] at h₁
  have hij : (⟨i₁, hi₁⟩ : Fin l₁.length) = ⟨i₂, hi₂⟩ := h₁ (ha₁.trans ha₂.symm)
  have hval : i₁ = i₂ := congrArg Fin.val hij
  omega

/-- Each directional sweep visits `m₁ * m₂` interior nodes. -/
theorem sweepIndices_length (m₁ m₂ : ℕ) (dir : SweepDir) :
    (sweepIndices m₁ m₂ dir).length = m₁ * m₂ := by
  rw [sweepIndices_def, List.length_flatMap]
  cases dir <;> simp

/-- Each directional sweep visits every interior node at most once. -/
theorem sweepIndices_nodup (m₁ m₂ : ℕ) (dir : SweepDir) :
    (sweepIndices m₁ m₂ dir).Nodup := by
  rw [sweepIndices_def]
  cases dir <;> exact nodup_flatMap_prod (by simp [List.nodup_finRange])
    (by simp [List.nodup_finRange])

/-- Pointwise single-entry update of a grid matrix `u` at `(i, j)`. -/
def updateGridNode {m₁ m₂ : ℕ}
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2)) (val : ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then val else u r c

/-- Definitional unfolding of `Papers.arxiv_2607_03407.updateGridNode`. -/
lemma updateGridNode_def {m₁ m₂ : ℕ}
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2)) (val : ℝ) :
    updateGridNode u i j val =
      Matrix.of fun r c ↦ if r = i ∧ c = j then val else u r c := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.updateGridNode`. -/
@[simp, grind =]
lemma updateGridNode_apply {m₁ m₂ : ℕ}
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i r : Fin (m₁ + 2)) (j c : Fin (m₂ + 2)) (val : ℝ) :
    updateGridNode u i j val r c = if r = i ∧ c = j then val else u r c := by rfl

section SingleSweeps

variable {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
  (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)

/-- Single Gauss–Seidel interior sweep over `Papers.arxiv_2607_03407.sweepIndices m₁ m₂ dir`,
overwriting interior entries one node at a time using
`Papers.arxiv_2607_03407.lfInteriorNodeUpdate`. -/
noncomputable def lfInteriorSweep
    (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  (sweepIndices m₁ m₂ dir).foldl
    (fun acc p ↦
      updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
        (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2))
    u

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfInteriorSweep`. -/
lemma lfInteriorSweep_def (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u =
      (sweepIndices m₁ m₂ dir).foldl
        (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2))
        u := by rfl

/-- One complete directional LFFS sweep: Gauss–Seidel interior sweep in direction `dir` followed
by outflow boundary enforcement against the pre-sweep grid `u`. -/
noncomputable def lfSweep (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  lfApplyBoundary (lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u) u

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfSweep`. -/
lemma lfSweep_def (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u =
      lfApplyBoundary (lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u) u := by rfl

/-- Single set of four directional LFFS sweeps (`incInc`, `decInc`, `incDec`, `decDec`),
enforcing boundary conditions after each directional sweep. -/
noncomputable def lfSweepSet (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ :=
  [SweepDir.incInc, .decInc, .incDec, .decDec].foldl
    (fun acc dir ↦ lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir acc) u

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfSweepSet`. -/
lemma lfSweepSet_def (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) :
    lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u =
      [SweepDir.incInc, .decInc, .incDec, .decDec].foldl
        (fun acc dir ↦ lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir acc) u := by rfl

/-- `Papers.arxiv_2607_03407.lfInteriorSweep` preserves all boundary entries `(i, j)` with
`i = 0`, `i = m₁ + 1`, `j = 0`, or `j = m₂ + 1`. -/
theorem lfInteriorSweep_boundary
    (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2))
    (hb : i.1 = 0 ∨ i.1 = m₁ + 1 ∨ j.1 = 0 ∨ j.1 = m₂ + 1) :
    lfInteriorSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u i j = u i j := by
  rw [lfInteriorSweep_def]
  have hfold : ∀ (l : List (Fin m₁ × Fin m₂)) (w : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ),
      (l.foldl
        (fun acc p ↦
          updateGridNode acc (interiorIdx p.1) (interiorIdx p.2)
            (lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H acc p.1 p.2))
        w) i j = w i j := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons p ps ih =>
      intro w; rw [List.foldl_cons, ih]; simp only [updateGridNode_apply]
      split_ifs with h
      · exfalso
        have h1 : i.1 = 1 + p.1.1 := (congrArg Fin.val h.1).trans (interiorIdx_val p.1)
        have h2 : j.1 = 1 + p.2.1 := (congrArg Fin.val h.2).trans (interiorIdx_val p.2)
        have hp1 := p.1.isLt; have hp2 := p.2.isLt; omega
      · rfl
  exact hfold (sweepIndices m₁ m₂ dir) u

/-- Boundary entries are monotonically non-increasing under each directional sweep
`Papers.arxiv_2607_03407.lfSweep`. -/
theorem lfSweep_boundary_le
    (dir : SweepDir) (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ)
    (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2))
    (hb : i.1 = 0 ∨ i.1 = m₁ + 1 ∨ j.1 = 0 ∨ j.1 = m₂ + 1) :
    lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H dir u i j ≤ u i j :=
  lfApplyBoundary_le_prev _ u i j hb

/-- Boundary entries are monotonically non-increasing under a full four-direction sweep set
`Papers.arxiv_2607_03407.lfSweepSet`. -/
theorem lfSweepSet_boundary_le
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (i : Fin (m₁ + 2)) (j : Fin (m₂ + 2))
    (hb : i.1 = 0 ∨ i.1 = m₁ + 1 ∨ j.1 = 0 ∨ j.1 = m₂ + 1) :
    lfSweepSet x₀ dx₁ dx₂ eta₁ eta₂ R H u i j ≤ u i j := by
  rw [lfSweepSet_def]
  have h1 := lfSweep_boundary_le x₀ dx₁ dx₂ eta₁ eta₂ R H .incInc u i j hb
  have h2 := lfSweep_boundary_le x₀ dx₁ dx₂ eta₁ eta₂ R H .decInc
    (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .incInc u) i j hb
  have h3 := lfSweep_boundary_le x₀ dx₁ dx₂ eta₁ eta₂ R H .incDec
    (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .decInc (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .incInc u))
    i j hb
  have h4 := lfSweep_boundary_le x₀ dx₁ dx₂ eta₁ eta₂ R H .decDec
    (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .incDec
      (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .decInc
        (lfSweep x₀ dx₁ dx₂ eta₁ eta₂ R H .incInc u))) i j hb
  exact h4.trans (h3.trans (h2.trans h1))

end SingleSweeps

end Papers.arxiv_2607_03407
