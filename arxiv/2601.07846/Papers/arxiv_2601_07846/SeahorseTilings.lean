module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2601_07846.SeahorseWitness

import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Iterated Seahorse Curves and Self-Similar Planar Tilings

This module formalizes the recursive seahorse curve iteration, second-order TikZ figure, glide
symmetry, and 4-tile planar arrangement from Section 8.2 of Campbell (2026), *Patterned Numbers: A
Novel Number Classification with Structural and Quantum Algebraic Perspectives*
(`arXiv:2601.07846v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07846.iteratedCurveStep`, `Papers.arxiv_2601_07846.iteratedCurve`,
  `Papers.arxiv_2601_07846.iteratedCurve_mono`,
  `Papers.arxiv_2601_07846.isCompact_iteratedCurve`: recursive rotation-and-translation curve
  iteration $\Gamma^{(n+1)} = \Gamma^{(n)} \cup (R_{\pi/2}(\Gamma^{(n)}) + \mathbf{v}_n)$.
* `Papers.arxiv_2601_07846.iteratedOrder2FigSet`, `Papers.arxiv_2601_07846.order2Glide`,
  `Papers.arxiv_2601_07846.iteratedOrder2_branch2_eq_glide`,
  `Papers.arxiv_2601_07846.iteratedOrder2FigSet_enclosed`: second-order TikZ figure, exact
  glide-reflection relation between its two branches, and its enclosed open square `(0,1) × (0,1)`.
* `Papers.arxiv_2601_07846.seahorseTileOffsets`, `Papers.arxiv_2601_07846.seahorseTilingSet`,
  `Papers.arxiv_2601_07846.seahorseTiling_pairwise_disjoint`: 4-tile self-similar arrangement.

## Source correspondence

* `main.tex:346-370` (Section 8.2.1): `iteratedCurveStep`, `iteratedCurve`,
  `iteratedOrder2FigSet`, `order2Glide`, `iteratedOrder2_branch2_eq_glide`,
  `iteratedOrder2FigSet_enclosed`.
* `main.tex:371-395` (Section 8.2.2): `seahorseTileOffsets`, `seahorseTilingSet`,
  `isCompact_seahorseTilingSet`, `seahorseTiling_pairwise_disjoint`.
-/

public section

namespace Papers.arxiv_2601_07846

open Set

private lemma image_polylineSet_affineIsometry (e : Plane ≃ᵃⁱ[ℝ] Plane) (verts : List Plane) :
    e '' polylineSet verts = polylineSet (verts.map e) := by
  induction verts with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      have hseg : e '' segment ℝ p q = segment ℝ (e p) (e q) :=
        image_segment ℝ e.toAffineEquiv.toAffineMap p q
      have hih : e '' polylineSet (q :: tail) = polylineSet (e q :: tail.map e) := by
        simpa [List.map_cons] using ih
      rw [polylineSet_cons_cons, image_union, hseg, hih, List.map_cons, List.map_cons,
        polylineSet_cons_cons]

private lemma mem_polylineSet_seahorseFig_iff (z : Plane) :
    z ∈ polylineSet seahorseFigVertices ↔
      (z 0 ∈ Set.Icc 0 1 ∧ z 1 = 0) ∨
      (z 0 = 1 ∧ z 1 ∈ Set.Icc 0 1) ∨
      (z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1) ∨
      (z 0 = 0 ∧ z 1 ∈ Set.Icc 1 2) ∨
      (z 0 ∈ Set.Icc (-1) 0 ∧ z 1 = 2) ∨
      (z 0 = -1 ∧ z 1 ∈ Set.Icc 2 3) := by
  rw [seahorseFigVertices_def]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[0, 0] !₂[1, 0] ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 = 0 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[1, 0] !₂[1, 1] ↔ z 0 = 1 ∧ z 1 ∈ Set.Icc 0 1 :=
    mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[1, 1] !₂[0, 1] ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e3 : z ∈ segment ℝ !₂[0, 1] !₂[0, 2] ↔ z 0 = 0 ∧ z 1 ∈ Set.Icc 1 2 :=
    mem_segment_vertical_iff (by norm_num)
  have e4 : z ∈ segment ℝ !₂[0, 2] !₂[-1, 2] ↔ z 0 ∈ Set.Icc (-1) 0 ∧ z 1 = 2 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e5 : z ∈ segment ℝ !₂[-1, 2] !₂[-1, 3] ↔ z 0 = -1 ∧ z 1 ∈ Set.Icc 2 3 :=
    mem_segment_vertical_iff (by norm_num)
  constructor
  · rintro (h | h | h | h | h | h | rfl)
    · exact Or.inl (e0.mp h)
    · exact Or.inr (Or.inl (e1.mp h))
    · exact Or.inr (Or.inr (Or.inl (e2.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e4.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e5.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by norm_num, by norm_num⟩))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (e0.mpr h)
    · exact Or.inr (Or.inl (e1.mpr h))
    · exact Or.inr (Or.inr (Or.inl (e2.mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e4.mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e5.mpr h))))))

/-! ### 1. Recursive Seahorse Curve Iteration -/

/-- One step of the iterated curve construction
$\Gamma^{(n+1)} = \Gamma^{(n)} \cup (R_{\pi/2}(\Gamma^{(n)}) + \mathbf{v})$. -/
noncomputable def iteratedCurveStep (v : Plane) (Γ : Set Plane) : Set Plane :=
  Γ ∪ (fun x ↦ turnRot Turn.L x + v) '' Γ

/-- Definitional unfolding of `iteratedCurveStep`. -/
theorem iteratedCurveStep_def (v : Plane) (Γ : Set Plane) :
    iteratedCurveStep v Γ = Γ ∪ (fun x ↦ turnRot Turn.L x + v) '' Γ := (rfl)

/-- Every curve `Γ` is contained in `iteratedCurveStep v Γ`. -/
theorem subset_iteratedCurveStep (v : Plane) (Γ : Set Plane) :
    Γ ⊆ iteratedCurveStep v Γ :=
  subset_union_left

/-- Iterated curve step preserves compactness. -/
theorem isCompact_iteratedCurveStep (v : Plane) {Γ : Set Plane} (hΓ : IsCompact Γ) :
    IsCompact (iteratedCurveStep v Γ) := by
  have hcont : Continuous (fun x : Plane ↦ turnRot Turn.L x + v) :=
    (turnRot Turn.L).continuous.add continuous_const
  exact hΓ.union (hΓ.image hcont)

/-- Recursive curve sequence $\Gamma^{(n)}$ starting from `Γ₀` with translation sequence `v`. -/
noncomputable def iteratedCurve (Γ₀ : Set Plane) (v : ℕ → Plane) : ℕ → Set Plane
  | 0 => Γ₀
  | n + 1 => iteratedCurveStep (v n) (iteratedCurve Γ₀ v n)

/-- Zero-th iterate equals `Γ₀`. -/
@[simp]
theorem iteratedCurve_zero (Γ₀ : Set Plane) (v : ℕ → Plane) :
    iteratedCurve Γ₀ v 0 = Γ₀ := (rfl)

/-- Inductive step of `iteratedCurve`. -/
@[simp]
theorem iteratedCurve_succ (Γ₀ : Set Plane) (v : ℕ → Plane) (n : ℕ) :
    iteratedCurve Γ₀ v (n + 1) = iteratedCurveStep (v n) (iteratedCurve Γ₀ v n) := (rfl)

/-- Monotonicity of `iteratedCurve` in the iteration order `m ≤ n`. -/
theorem iteratedCurve_mono (Γ₀ : Set Plane) (v : ℕ → Plane) :
    Monotone (iteratedCurve Γ₀ v) :=
  monotone_nat_of_le_succ fun n ↦ subset_iteratedCurveStep (v n) (iteratedCurve Γ₀ v n)

/-- Every iterate `iteratedCurve Γ₀ v n` is compact whenever `Γ₀` is compact. -/
theorem isCompact_iteratedCurve {Γ₀ : Set Plane} (hΓ : IsCompact Γ₀) (v : ℕ → Plane) (n : ℕ) :
    IsCompact (iteratedCurve Γ₀ v n) := by
  induction n with
  | zero => exact hΓ
  | succ k ih => exact isCompact_iteratedCurveStep (v k) ih

/-- Second branch vertices in the second-order iterated figure. -/
noncomputable def iteratedOrder2Branch2Verts : List Plane :=
  [!₂[1, 3], !₂[2, 3], !₂[2, 2], !₂[1, 2], !₂[1, 1], !₂[0, 1], !₂[0, 0]]

/-- Definitional unfolding of `iteratedOrder2Branch2Verts`. -/
theorem iteratedOrder2Branch2Verts_def :
    iteratedOrder2Branch2Verts =
      [!₂[1, 3], !₂[2, 3], !₂[2, 2], !₂[1, 2], !₂[1, 1], !₂[0, 1], !₂[0, 0]] := (rfl)

/-- Concrete second-order iterated seahorse figure formed from two six-step branches. -/
noncomputable def iteratedOrder2FigSet : Set Plane :=
  polylineSet seahorseFigVertices ∪ polylineSet iteratedOrder2Branch2Verts

/-- Definitional unfolding of `iteratedOrder2FigSet`. -/
theorem iteratedOrder2FigSet_def :
    iteratedOrder2FigSet =
      polylineSet seahorseFigVertices ∪ polylineSet iteratedOrder2Branch2Verts := (rfl)

/-- `iteratedOrder2FigSet` is compact. -/
theorem isCompact_iteratedOrder2FigSet : IsCompact iteratedOrder2FigSet :=
  (isCompact_seahorseFigSet).union (isCompact_polylineSet iteratedOrder2Branch2Verts)

private noncomputable def order2GlideLinear : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := !₂[v 0, -v 1]
  invFun v := !₂[v 0, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp; ring
  map_smul' r u := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Glide reflection `(x, y) ↦ (x + 1, 3 - y)` mapping branch 1 of `iteratedOrder2FigSet` onto
branch 2. -/
noncomputable def order2Glide : Plane ≃ᵃⁱ[ℝ] Plane :=
  order2GlideLinear.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Plane !₂[1, 3])

/-- Coordinate evaluation of `order2Glide`. -/
@[simp]
theorem order2Glide_apply (x y : ℝ) :
    order2Glide !₂[x, y] = !₂[x + 1, 3 - y] := by
  ext i
  fin_cases i
  · change 1 + x = x + 1; ring
  · change 3 + -y = 3 - y; ring

/-- The linear part of `order2Glide` is an improper isometry (`det = -1`). -/
theorem det_order2Glide_linear :
    LinearMap.det (order2Glide.linearIsometryEquiv : Plane →ₗ[ℝ] Plane) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have heq : order2Glide.linearIsometryEquiv = order2GlideLinear := by
    ext v i
    simp only [order2Glide, AffineIsometryEquiv.linearIsometryEquiv]
    dsimp [order2GlideLinear]
    fin_cases i <;> rfl
  rw [heq, ← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b
      (order2GlideLinear.toLinearEquiv : Plane →ₗ[ℝ] Plane) = !![1, 0; 0, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, order2GlideLinear, EuclideanSpace.basisFun_apply]
  have hlin : (order2GlideLinear : Plane →ₗ[ℝ] Plane) =
      (order2GlideLinear.toLinearEquiv : Plane →ₗ[ℝ] Plane) := rfl
  rw [hlin, hM, Matrix.det_fin_two]
  norm_num

/-- Branch 2 of `iteratedOrder2FigSet` equals the `order2Glide` image of `seahorseFigVertices`.
-/
theorem iteratedOrder2_branch2_eq_glide :
    polylineSet iteratedOrder2Branch2Verts = order2Glide '' polylineSet seahorseFigVertices := by
  rw [image_polylineSet_affineIsometry, seahorseFigVertices_def, iteratedOrder2Branch2Verts]
  simp only [List.map_cons, List.map_nil, order2Glide_apply]
  norm_num

private lemma mem_iteratedOrder2Branch2_iff (z : Plane) :
    z ∈ polylineSet iteratedOrder2Branch2Verts ↔
      (z 0 ∈ Set.Icc 1 2 ∧ z 1 = 3) ∨
      (z 0 = 2 ∧ z 1 ∈ Set.Icc 2 3) ∨
      (z 0 ∈ Set.Icc 1 2 ∧ z 1 = 2) ∨
      (z 0 = 1 ∧ z 1 ∈ Set.Icc 1 2) ∨
      (z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1) ∨
      (z 0 = 0 ∧ z 1 ∈ Set.Icc 0 1) := by
  rw [iteratedOrder2Branch2Verts]
  simp only [polylineSet_cons_cons, polylineSet_singleton, mem_union, mem_singleton_iff]
  have e0 : z ∈ segment ℝ !₂[1, 3] !₂[2, 3] ↔ z 0 ∈ Set.Icc 1 2 ∧ z 1 = 3 :=
    mem_segment_horizontal_iff (by norm_num)
  have e1 : z ∈ segment ℝ !₂[2, 3] !₂[2, 2] ↔ z 0 = 2 ∧ z 1 ∈ Set.Icc 2 3 := by
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e2 : z ∈ segment ℝ !₂[2, 2] !₂[1, 2] ↔ z 0 ∈ Set.Icc 1 2 ∧ z 1 = 2 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e3 : z ∈ segment ℝ !₂[1, 2] !₂[1, 1] ↔ z 0 = 1 ∧ z 1 ∈ Set.Icc 1 2 := by
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  have e4 : z ∈ segment ℝ !₂[1, 1] !₂[0, 1] ↔ z 0 ∈ Set.Icc 0 1 ∧ z 1 = 1 := by
    rw [segment_symm]; exact mem_segment_horizontal_iff (by norm_num)
  have e5 : z ∈ segment ℝ !₂[0, 1] !₂[0, 0] ↔ z 0 = 0 ∧ z 1 ∈ Set.Icc 0 1 := by
    rw [segment_symm]; exact mem_segment_vertical_iff (by norm_num)
  constructor
  · rintro (h | h | h | h | h | h | rfl)
    · exact Or.inl (e0.mp h)
    · exact Or.inr (Or.inl (e1.mp h))
    · exact Or.inr (Or.inr (Or.inl (e2.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e4.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e5.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by norm_num, by norm_num⟩))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (e0.mpr h)
    · exact Or.inr (Or.inl (e1.mpr h))
    · exact Or.inr (Or.inr (Or.inl (e2.mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e3.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e4.mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e5.mpr h))))))

/-- The open unit square `(0, 1) × (0, 1)` is an exact bounded connected component of
`iteratedOrder2FigSetᶜ`. -/
theorem iteratedOrder2FigSet_enclosed :
    connectedComponentIn iteratedOrder2FigSetᶜ !₂[1 / 2, 1 / 2] = rectIoo 0 1 0 1 ∧
      Bornology.IsBounded (rectIoo 0 1 0 1) := by
  refine ⟨connectedComponentIn_compl_rectIoo ?_ ?_ ?_ ?_ ?_ ?_, isBounded_rectIoo 0 1 0 1⟩
  · intro z hz hmem
    rw [mem_rectIoo] at hz
    rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases hmem with hmem | hmem
    · rw [mem_polylineSet_seahorseFig_iff] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · rw [mem_iteratedOrder2Branch2_iff] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  · intro p hp0 hp1
    exact Or.inl ((mem_polylineSet_seahorseFig_iff p).mpr (Or.inl ⟨hp0, hp1⟩))
  · intro p hp0 hp1
    exact Or.inl ((mem_polylineSet_seahorseFig_iff p).mpr (Or.inr (Or.inr (Or.inl ⟨hp0, hp1⟩))))
  · intro p hp0 hp1
    exact Or.inr ((mem_iteratedOrder2Branch2_iff p).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp0, hp1⟩))))))
  · intro p hp0 hp1
    exact Or.inl ((mem_polylineSet_seahorseFig_iff p).mpr (Or.inr (Or.inl ⟨hp0, hp1⟩)))
  · exact mem_rectIoo.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### 2. Seahorse Tiling and Self-Similarity -/

/-- The four lattice offsets `(0,0)`, `(0,4)`, `(4,0)`, `(4,4)` in the 4-tile arrangement. -/
noncomputable def seahorseTileOffsets : List Plane :=
  [!₂[0, 0], !₂[0, 4], !₂[4, 0], !₂[4, 4]]

/-- Definitional unfolding of `seahorseTileOffsets`. -/
theorem seahorseTileOffsets_def :
    seahorseTileOffsets = [!₂[0, 0], !₂[0, 4], !₂[4, 0], !₂[4, 4]] := (rfl)

/-- The 4-tile seahorse arrangement formed by translating `seahorseFigVertices`. -/
noncomputable def seahorseTilingSet : Set Plane :=
  ⋃ v ∈ seahorseTileOffsets,
    AffineIsometryEquiv.constVAdd ℝ Plane v '' polylineSet seahorseFigVertices

/-- Definitional unfolding of `seahorseTilingSet`. -/
theorem seahorseTilingSet_def :
    seahorseTilingSet =
      ⋃ v ∈ seahorseTileOffsets,
        AffineIsometryEquiv.constVAdd ℝ Plane v '' polylineSet seahorseFigVertices := (rfl)

/-- `seahorseTilingSet` is compact. -/
theorem isCompact_seahorseTilingSet : IsCompact seahorseTilingSet := by
  rw [seahorseTilingSet]
  exact seahorseTileOffsets.finite_toSet.isCompact_biUnion fun v _ ↦
    isCompact_seahorseFigSet.image (AffineIsometryEquiv.constVAdd ℝ Plane v).continuous

private lemma seahorseFigSet_subset_box {z : Plane} (hz : z ∈ polylineSet seahorseFigVertices) :
    z 0 ∈ Set.Icc (-1) 1 ∧ z 1 ∈ Set.Icc 0 3 := by
  rw [mem_polylineSet_seahorseFig_iff] at hz
  rcases hz with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩ |
    ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Distinct translates in `seahorseTileOffsets` produce pairwise disjoint seahorse tiles. -/
theorem seahorseTiling_pairwise_disjoint {v₁ v₂ : Plane}
    (hv₁ : v₁ ∈ seahorseTileOffsets) (hv₂ : v₂ ∈ seahorseTileOffsets) (hne : v₁ ≠ v₂) :
    Disjoint
      (AffineIsometryEquiv.constVAdd ℝ Plane v₁ '' polylineSet seahorseFigVertices)
      (AffineIsometryEquiv.constVAdd ℝ Plane v₂ '' polylineSet seahorseFigVertices) := by
  rw [Set.disjoint_iff]
  rintro p ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
  have hbx := seahorseFigSet_subset_box hx
  have hby := seahorseFigSet_subset_box hy
  rw [seahorseTileOffsets] at hv₁ hv₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
  rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact hne rfl
    | (have hx_diff := congrArg (fun q : Plane ↦ q 0) hxy
       have hy_diff := congrArg (fun q : Plane ↦ q 1) hxy
       norm_num at hx_diff hy_diff
       linarith [hbx.1.1, hbx.1.2, hbx.2.1, hbx.2.2, hby.1.1, hby.1.2, hby.2.1, hby.2.2])

end Papers.arxiv_2601_07846
