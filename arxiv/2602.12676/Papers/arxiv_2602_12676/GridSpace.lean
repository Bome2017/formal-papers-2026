module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cell-Centered Spatial Grid and Discrete $L^2$ Inner Product

In Lean with standard Lean axioms, this module constructs the $d$-dimensional cell-centered spatial
grid on $[0, 1]^d$, grid restriction of continuum three-component magnetization fields, and the
cell-weighted discrete $L^2$ inner product and squared norm on `(Fin d → Fin N) → EuclideanSpace ℝ
(Fin 3)` together with their full bilinear, polarization, parallelogram, and discrete
Cauchy--Schwarz identities.

## Main declarations

* `Papers.arxiv_2602_12676.cellCenterPoint`, `Papers.arxiv_2602_12676.cellCenterPoint_def`,
  `Papers.arxiv_2602_12676.ofLp_cellCenterPoint_apply`,
  `Papers.arxiv_2602_12676.cellCenterPoint_mem_Ioo`: cell-centered spatial grid nodes
  $((i_r + 1/2) h)_{r < d} \in (0, 1)^d$ when $h > 0$ and $N h = 1$.
* `Papers.arxiv_2602_12676.sampleGrid`, `Papers.arxiv_2602_12676.sampleGrid_def`,
  `Papers.arxiv_2602_12676.sampleGrid_apply`, `Papers.arxiv_2602_12676.sampleGrid_add`,
  `Papers.arxiv_2602_12676.sampleGrid_sub`, `Papers.arxiv_2602_12676.sampleGrid_smul`,
  `Papers.arxiv_2602_12676.sampleGrid_neg`, `Papers.arxiv_2602_12676.sampleGrid_zero`: grid
  restriction of continuum magnetization fields `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
  (Fin 3)` and its pointwise linear compatibility rules.
* `Papers.arxiv_2602_12676.gridInner`, `Papers.arxiv_2602_12676.gridInner_def`,
  `Papers.arxiv_2602_12676.gridInner_comm`, `Papers.arxiv_2602_12676.gridInner_add_left`,
  `Papers.arxiv_2602_12676.gridInner_add_right`, `Papers.arxiv_2602_12676.gridInner_sub_left`,
  `Papers.arxiv_2602_12676.gridInner_sub_right`, `Papers.arxiv_2602_12676.gridInner_smul_left`,
  `Papers.arxiv_2602_12676.gridInner_smul_right`, `Papers.arxiv_2602_12676.gridInner_neg_left`,
  `Papers.arxiv_2602_12676.gridInner_neg_right`, `Papers.arxiv_2602_12676.gridInner_zero_left`,
  `Papers.arxiv_2602_12676.gridInner_zero_right`: cell-weighted discrete $L^2$ inner product
  $\langle u, v \rangle_h = h^d \sum_{\mathrm{idx}} \langle u_{\mathrm{idx}}, v_{\mathrm{idx}}
  \rangle$ and its full symmetry and $\mathbb{R}$-bilinearity laws.
* `Papers.arxiv_2602_12676.gridNormSq`, `Papers.arxiv_2602_12676.gridNormSq_def`,
  `Papers.arxiv_2602_12676.gridInner_self_eq_gridNormSq`,
  `Papers.arxiv_2602_12676.gridNormSq_nonneg`, `Papers.arxiv_2602_12676.gridNormSq_zero`,
  `Papers.arxiv_2602_12676.gridNormSq_neg`, `Papers.arxiv_2602_12676.gridNormSq_smul`,
  `Papers.arxiv_2602_12676.gridNormSq_eq_zero_iff`,
  `Papers.arxiv_2602_12676.gridInner_sub_left_self`,
  `Papers.arxiv_2602_12676.gridNormSq_add_add_gridNormSq_sub`,
  `Papers.arxiv_2602_12676.gridInner_sq_le_gridNormSq`: cell-weighted discrete $L^2$ squared
  norm, definiteness for $h > 0$, three-point polarization identity, parallelogram law, and
  discrete Cauchy--Schwarz inequality.

## Source correspondence

* `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`):
  * Section 4: cell-centered spatial
    grid on $[0, 1]^d$ with uniform mesh size $h = 1 / N$ (`cellCenterPoint`, `sampleGrid`),
    cell-weighted discrete $L^2$ norm and inner product (`gridInner`, `gridNormSq`) used for the
    discrete error norms $\|\mathbf{m}_h - \mathbf{m}_e\|_2$, and compatibility with pointwise
    $L^\infty$ norm-preservation diagnostics.
  * Section 3: three-point discrete $L^2$ polarization identity
    (`gridInner_sub_left_self`) and Cauchy--Schwarz bound (`gridInner_sq_le_gridNormSq`) supporting
    discrete energy estimates on the cell-centered grid.

## Formalization Notes

None.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_12676

section GridAndInner

/-- Cell-centered grid node $((i_r + 1/2) h)_{r < d}$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cellCenterPoint (d N : ℕ) (h : ℝ) (idx : Fin d → Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ ((idx r : ℝ) + 1 / 2) * h

/-- Definitional unfolding of `cellCenterPoint`. -/
theorem cellCenterPoint_def (d N : ℕ) (h : ℝ) (idx : Fin d → Fin N) :
    cellCenterPoint d N h idx = WithLp.toLp 2 fun r ↦ ((idx r : ℝ) + 1 / 2) * h := by
  rfl

/-- Coordinate evaluation of `cellCenterPoint d N h idx`. -/
@[simp, grind =]
theorem ofLp_cellCenterPoint_apply (d N : ℕ) (h : ℝ) (idx : Fin d → Fin N) (r : Fin d) :
    (cellCenterPoint d N h idx).ofLp r = ((idx r : ℝ) + 1 / 2) * h := by
  rfl

/-- Every coordinate of `cellCenterPoint d N h idx` lies strictly inside $(0, 1)$ when $h > 0$
and $N h = 1$. -/
theorem cellCenterPoint_mem_Ioo {d N : ℕ} {h : ℝ} (hh : 0 < h) (hNh : (N : ℝ) * h = 1)
    (idx : Fin d → Fin N) (r : Fin d) :
    (cellCenterPoint d N h idx).ofLp r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ofLp_cellCenterPoint_apply, Set.mem_Ioo]
  have hir_nonneg : (0 : ℝ) ≤ (idx r : ℝ) := Nat.cast_nonneg (idx r).1
  have hir_lt : (idx r : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (idx r).isLt
  constructor
  · positivity
  · calc ((idx r : ℝ) + 1 / 2) * h
        < (N : ℝ) * h := mul_lt_mul_of_pos_right (by linarith) hh
      _ = 1 := hNh

/-- Restriction of a continuum vector field
`m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)` to the cell-centered grid
`(Fin d → Fin N)`. -/
noncomputable def sampleGrid (d N : ℕ) (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  m (cellCenterPoint d N h idx)

/-- Definitional unfolding of `sampleGrid`. -/
theorem sampleGrid_def (d N : ℕ) (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    sampleGrid d N h m = fun idx ↦ m (cellCenterPoint d N h idx) := by
  rfl

/-- Pointwise evaluation of `sampleGrid`. -/
@[simp, grind =]
theorem sampleGrid_apply (d N : ℕ) (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    sampleGrid d N h m idx = m (cellCenterPoint d N h idx) := by
  rfl

/-- Additivity of grid sampling `sampleGrid`. -/
theorem sampleGrid_add (d N : ℕ) (h : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    sampleGrid d N h (m₁ + m₂) = sampleGrid d N h m₁ + sampleGrid d N h m₂ := by
  ext idx c
  simp only [sampleGrid_apply, Pi.add_apply]

/-- Subtraction compatibility of grid sampling `sampleGrid`. -/
theorem sampleGrid_sub (d N : ℕ) (h : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    sampleGrid d N h (m₁ - m₂) = sampleGrid d N h m₁ - sampleGrid d N h m₂ := by
  ext idx c
  simp only [sampleGrid_apply, Pi.sub_apply]

/-- Scalar multiplication compatibility of grid sampling `sampleGrid`. -/
theorem sampleGrid_smul (d N : ℕ) (h c : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    sampleGrid d N h (c • m) = c • sampleGrid d N h m := by
  ext idx j
  simp only [sampleGrid_apply, Pi.smul_apply]

/-- Negation compatibility of grid sampling `sampleGrid`. -/
theorem sampleGrid_neg (d N : ℕ) (h : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)) :
    sampleGrid d N h (-m) = -sampleGrid d N h m := by
  ext idx c
  simp only [sampleGrid_apply, Pi.neg_apply]

/-- Zero preservation of grid sampling `sampleGrid`. -/
@[simp]
theorem sampleGrid_zero (d N : ℕ) (h : ℝ) :
    sampleGrid d N h 0 = 0 := by
  ext idx c
  simp only [sampleGrid_apply, Pi.zero_apply]

/-- Cell-weighted discrete $L^2$ inner product $h^d \sum_{\mathrm{idx}} \langle u_{\mathrm{idx}},
v_{\mathrm{idx}} \rangle$ on three-component grid vector fields. -/
noncomputable def gridInner (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  h ^ d * ∑ idx : Fin d → Fin N, ⟪u idx, v idx⟫

/-- Definitional unfolding of `gridInner`. -/
theorem gridInner_def (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u v = h ^ d * ∑ idx : Fin d → Fin N, ⟪u idx, v idx⟫ := by
  rfl

/-- Symmetry of the discrete $L^2$ inner product `gridInner`. -/
theorem gridInner_comm (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u v = gridInner d N h v u := by
  simp only [gridInner_def]
  congr 1
  exact Finset.sum_congr rfl fun idx _ ↦ real_inner_comm (v idx) (u idx)

/-- Left additivity of `gridInner`. -/
theorem gridInner_add_left (d N : ℕ) (h : ℝ)
    (u₁ u₂ v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h (u₁ + u₂) v = gridInner d N h u₁ v + gridInner d N h u₂ v := by
  simp only [gridInner_def, Pi.add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]

/-- Right additivity of `gridInner`. -/
theorem gridInner_add_right (d N : ℕ) (h : ℝ)
    (u v₁ v₂ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u (v₁ + v₂) = gridInner d N h u v₁ + gridInner d N h u v₂ := by
  simp only [gridInner_def, Pi.add_apply, inner_add_right, Finset.sum_add_distrib, mul_add]

/-- Left subtraction linearity of `gridInner`. -/
theorem gridInner_sub_left (d N : ℕ) (h : ℝ)
    (u₁ u₂ v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h (u₁ - u₂) v = gridInner d N h u₁ v - gridInner d N h u₂ v := by
  simp only [gridInner_def, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, mul_sub]

/-- Right subtraction linearity of `gridInner`. -/
theorem gridInner_sub_right (d N : ℕ) (h : ℝ)
    (u v₁ v₂ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u (v₁ - v₂) = gridInner d N h u v₁ - gridInner d N h u v₂ := by
  simp only [gridInner_def, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib, mul_sub]

/-- Left scalar linearity of `gridInner`. -/
theorem gridInner_smul_left (d N : ℕ) (h c : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h (c • u) v = c * gridInner d N h u v := by
  simp only [gridInner_def, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

/-- Right scalar linearity of `gridInner`. -/
theorem gridInner_smul_right (d N : ℕ) (h c : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u (c • v) = c * gridInner d N h u v := by
  simp only [gridInner_def, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum]
  ring

/-- Left negation law for `gridInner`. -/
theorem gridInner_neg_left (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h (-u) v = -gridInner d N h u v := by
  simp only [gridInner_def, Pi.neg_apply, inner_neg_left, Finset.sum_neg_distrib, mul_neg]

/-- Right negation law for `gridInner`. -/
theorem gridInner_neg_right (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u (-v) = -gridInner d N h u v := by
  simp only [gridInner_def, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, mul_neg]

/-- Left zero annihilation of `gridInner`. -/
@[simp]
theorem gridInner_zero_left (d N : ℕ) (h : ℝ)
    (v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h 0 v = 0 := by
  simp [gridInner_def]

/-- Right zero annihilation of `gridInner`. -/
@[simp]
theorem gridInner_zero_right (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u 0 = 0 := by
  simp [gridInner_def]

/-- Cell-weighted discrete squared $L^2$ norm $h^d \sum_{\mathrm{idx}} \|u_{\mathrm{idx}}\|^2$
of a three-component grid vector field. -/
noncomputable def gridNormSq (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  h ^ d * ∑ idx : Fin d → Fin N, ‖u idx‖ ^ 2

/-- Definitional unfolding of `gridNormSq`. -/
theorem gridNormSq_def (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h u = h ^ d * ∑ idx : Fin d → Fin N, ‖u idx‖ ^ 2 := by
  rfl

/-- Self-inner-product identity `gridInner d N h u u = gridNormSq d N h u`. -/
theorem gridInner_self_eq_gridNormSq (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u u = gridNormSq d N h u := by
  simp only [gridInner_def, gridNormSq_def, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `gridNormSq` when $h \ge 0$. -/
theorem gridNormSq_nonneg {d N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gridNormSq d N h u := by
  rw [gridNormSq_def]
  exact mul_nonneg (pow_nonneg hh d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero value of `gridNormSq`. -/
@[simp]
theorem gridNormSq_zero (d N : ℕ) (h : ℝ) :
    gridNormSq d N h 0 = 0 := by
  simp [gridNormSq_def]

/-- Evenness (negation invariance) of `gridNormSq`. -/
theorem gridNormSq_neg (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h (-u) = gridNormSq d N h u := by
  simp only [gridNormSq_def, Pi.neg_apply, norm_neg]

/-- Quadratic scalar homogeneity of `gridNormSq`. -/
theorem gridNormSq_smul (d N : ℕ) (h c : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h (c • u) = c ^ 2 * gridNormSq d N h u := by
  rw [← gridInner_self_eq_gridNormSq, gridInner_smul_left, gridInner_smul_right,
    gridInner_self_eq_gridNormSq]
  ring

/-- Definiteness of `gridNormSq` when $h > 0$: `gridNormSq d N h u = 0 ↔ u = 0`. -/
theorem gridNormSq_eq_zero_iff {d N : ℕ} {h : ℝ} (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h u = 0 ↔ u = 0 := by
  rw [gridNormSq_def, mul_eq_zero]
  have hhd : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
  simp only [hhd, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Three-point discrete $L^2$ polarization identity
$2 \langle u - v, u \rangle_h = \|u\|_h^2 - \|v\|_h^2 + \|u - v\|_h^2$. -/
theorem gridInner_sub_left_self (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    2 * gridInner d N h (u - v) u =
      gridNormSq d N h u - gridNormSq d N h v + gridNormSq d N h (u - v) := by
  rw [← gridInner_self_eq_gridNormSq d N h u, ← gridInner_self_eq_gridNormSq d N h v,
    ← gridInner_self_eq_gridNormSq d N h (u - v), gridInner_sub_left, gridInner_sub_left,
    gridInner_sub_right, gridInner_sub_right, gridInner_comm d N h v u]
  ring

/-- Discrete $L^2$ parallelogram law:
$\|u + v\|_h^2 + \|u - v\|_h^2 = 2 (\|u\|_h^2 + \|v\|_h^2)$. -/
theorem gridNormSq_add_add_gridNormSq_sub (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h (u + v) + gridNormSq d N h (u - v) =
      2 * (gridNormSq d N h u + gridNormSq d N h v) := by
  rw [← gridInner_self_eq_gridNormSq d N h (u + v),
    ← gridInner_self_eq_gridNormSq d N h (u - v),
    ← gridInner_self_eq_gridNormSq d N h u,
    ← gridInner_self_eq_gridNormSq d N h v,
    gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_comm d N h v u]
  ring

/-- Discrete $L^2$ Cauchy--Schwarz inequality for $h \ge 0$:
$\langle u, v \rangle_h^2 \le \|u\|_h^2 \|v\|_h^2$. -/
theorem gridInner_sq_le_gridNormSq {d N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (gridInner d N h u v) ^ 2 ≤ gridNormSq d N h u * gridNormSq d N h v := by
  have hquad : ∀ t : ℝ,
      0 ≤ gridNormSq d N h u + 2 * gridInner d N h u v * t + gridNormSq d N h v * t ^ 2 := by
    intro t
    have hnonneg : 0 ≤ gridNormSq d N h (u + t • v) := gridNormSq_nonneg hh (u + t • v)
    have hexpand : gridNormSq d N h (u + t • v) =
        gridNormSq d N h u + 2 * gridInner d N h u v * t + gridNormSq d N h v * t ^ 2 := by
      rw [← gridInner_self_eq_gridNormSq d N h (u + t • v),
        ← gridInner_self_eq_gridNormSq d N h u,
        ← gridInner_self_eq_gridNormSq d N h v,
        gridInner_add_left, gridInner_add_right, gridInner_add_right]
      simp only [gridInner_smul_left, gridInner_smul_right]
      rw [gridInner_comm d N h v u]
      ring
    linarith
  by_cases hv : gridNormSq d N h v = 0
  · by_contra! hlt
    have hpos : 0 < (gridInner d N h u v) ^ 2 := by
      rw [hv, mul_zero] at hlt
      exact hlt
    have hne : gridInner d N h u v ≠ 0 := by
      intro h0
      rw [h0] at hpos
      norm_num at hpos
    let t0 : ℝ := -(gridNormSq d N h u + 1) / (2 * gridInner d N h u v)
    have hval := hquad t0
    have h2 : 2 * gridInner d N h u v ≠ 0 := mul_ne_zero two_ne_zero hne
    have hcalc : gridNormSq d N h u + 2 * gridInner d N h u v * t0 +
        gridNormSq d N h v * t0 ^ 2 = -1 := by
      rw [hv, zero_mul, add_zero]
      dsimp [t0]
      field_simp [h2]
      ring
    linarith
  · have hv_pos : 0 < gridNormSq d N h v :=
      lt_of_le_of_ne (gridNormSq_nonneg hh v) (Ne.symm hv)
    let t1 : ℝ := -gridInner d N h u v / gridNormSq d N h v
    have hmin := hquad t1
    have hscaled : 0 ≤ gridNormSq d N h v *
        (gridNormSq d N h u + 2 * gridInner d N h u v * t1 + gridNormSq d N h v * t1 ^ 2) :=
      mul_nonneg hv_pos.le hmin
    have hident : gridNormSq d N h v *
        (gridNormSq d N h u + 2 * gridInner d N h u v * t1 + gridNormSq d N h v * t1 ^ 2) =
        gridNormSq d N h u * gridNormSq d N h v - (gridInner d N h u v) ^ 2 := by
      dsimp [t1]
      field_simp [hv]
      ring
    linarith

end GridAndInner

end Papers.arxiv_2602_12676
