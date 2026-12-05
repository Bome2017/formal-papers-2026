/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2601_06970.PermutedMethod

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria

/-!
# Numerical Quadratic Model for Splitting Proximal Point Algorithms (`arXiv:2601.06970`)

This module formalizes Section 4 for José de Brito, Felipe Lara, and Tran Van
Thang, *Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions*
(`arXiv:2601.06970`):

- Section 4 box feasible set `section4Box m ⊆ EuclideanSpace ℝ (Fin (m + 1))`
  (`0 ≤ x₀ ≤ 2` and `0 ≤ xᵢ ≤ 5 + (i + 1) / (3(i + 1) - 2)` for `i ≥ 1`), with closedness,
  convexity, compactness, and nonemptiness.
- Positive-semidefinite quadratic forms `quadFormObj M x := x.ofLp ⬝ᵥ M *ᵥ x.ofLp` (`M.PosSemidef`):
  continuity, convexity, and `IsProxConvexOn β _ K` for every `β > 0`.
- Repaired Section 4 nonconvex quadratic component `section4F1 A x := -x₀^2 - x₀ + uᵀ A u`
  (`u = Fin.tail x`): prox-convex with modulus `α = 1` on `section4Box m` whenever
  `A.PosSemidef` and `2 / 3 ≤ (β : ℝ)`, proved via a canonical linear isometric splitting
  `splitHeadTailEquiv` into `PiLp 2` over `Fin 2` (`EuclideanSpace ℝ (Fin 1)` and
  `EuclideanSpace ℝ (Fin m)`) and `separable_sum_isProxConvexOn`.
- Common Lipschitz continuity (`section4Obj_lipschitz`) and existence of a global minimizer
  (`section4Obj_exists_isMinOn`) on `section4Box m` for the five-term Section 4 objective.

## Main declarations

- `Papers.arxiv_2601_06970.section4Box`, `Papers.arxiv_2601_06970.isCompact_section4Box`
- `Papers.arxiv_2601_06970.quadFormObj`, `Papers.arxiv_2601_06970.convexOn_quadFormObj`,
  `Papers.arxiv_2601_06970.quadFormObj_isProxConvexOn`
- `Papers.arxiv_2601_06970.section4F1`, `Papers.arxiv_2601_06970.section4F1_isProxConvexOn`
- `Papers.arxiv_2601_06970.section4Obj_exists_isMinOn`,
  `Papers.arxiv_2601_06970.section4Obj_lipschitz`
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Finset Metric Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Matrix

section BoxAndQuadratics

/-- Section 4 box constraint set in `ℝ^{m + 1}`:
`0 ≤ x 0 ≤ 2` and `0 ≤ x i ≤ 5 + (i + 1) / (3(i + 1) - 2)` for `i ≥ 1`. -/
def section4Box (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | ∀ i : Fin (m + 1), 0 ≤ x i ∧
    x i ≤ if i.val = 0 then 2 else 5 + ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2)}

/-- Definitional unfolding of `Papers.arxiv_2601_06970.section4Box`. -/
theorem section4Box_def (m : ℕ) :
    section4Box m =
      {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i : Fin (m + 1), 0 ≤ x i ∧
        x i ≤ if i.val = 0 then 2 else 5 + ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2601_06970.section4Box`. -/
@[simp, grind =]
theorem mem_section4Box_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ section4Box m ↔ ∀ i : Fin (m + 1), 0 ≤ x i ∧
      x i ≤ if i.val = 0 then 2 else 5 + ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2) := by
  exact Iff.rfl

/-- `0` belongs to `section4Box m`. -/
theorem zero_mem_section4Box (m : ℕ) : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ section4Box m := by
  intro i
  simp only [PiLp.zero_apply, le_refl, true_and]
  split_ifs with hi
  · norm_num
  · have hi_pos : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hden : 0 < 3 * ((i.val : ℝ) + 1) - 2 := by linarith
    have hnum : 0 ≤ ((i.val : ℝ) + 1) := by linarith
    have hdiv : 0 ≤ ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2) :=
      div_nonneg hnum hden.le
    linarith

/-- `section4Box m` is closed. -/
theorem isClosed_section4Box (m : ℕ) : IsClosed (section4Box m) := by
  have heq : section4Box m =
      ⋂ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x i ∧
        x i ≤ if i.val = 0 then 2 else 5 + ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2)} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `section4Box m` is convex. -/
theorem convex_section4Box (m : ℕ) : Convex ℝ (section4Box m) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1)
  · set u : ℝ :=
      if i.val = 0 then 2 else 5 + ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2)
    calc a * x i + b * y i ≤ a * u + b * u :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha) (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = u := by linear_combination u * hab

private lemma norm_le_of_mem_section4Box {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ section4Box m) :
    ‖x‖ ≤ Real.sqrt ((m + 1 : ℕ) * 6 ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  have hterm : ∀ i : Fin (m + 1), ‖x i‖ ^ 2 ≤ 6 ^ 2 := fun i ↦ by
    have hxi := hx i
    have hub : x i ≤ 6 := by
      refine hxi.2.trans ?_
      split_ifs with hi
      · norm_num
      · have hi_pos : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero hi
        have hden : 0 < 3 * ((i.val : ℝ) + 1) - 2 := by linarith
        have hle1 : ((i.val : ℝ) + 1) / (3 * ((i.val : ℝ) + 1) - 2) ≤ 1 :=
          (div_le_one hden).mpr (by linarith)
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hxi.1]
    nlinarith [hxi.1]
  calc ∑ i : Fin (m + 1), ‖x i‖ ^ 2 ≤ ∑ _ : Fin (m + 1), (6 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((m + 1 : ℕ) : ℝ) * 6 ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `section4Box m` is compact. -/
theorem isCompact_section4Box (m : ℕ) : IsCompact (section4Box m) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    (Real.sqrt ((m + 1 : ℕ) * 6 ^ 2))).of_isClosed_subset (isClosed_section4Box m) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_mem_section4Box hx

/-- Matrix quadratic form `x ↦ xᵀ M x` on `EuclideanSpace ℝ (Fin d)`. -/
def quadFormObj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x.ofLp ⬝ᵥ M *ᵥ x.ofLp

/-- Definitional unfolding of `Papers.arxiv_2601_06970.quadFormObj`. -/
theorem quadFormObj_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    quadFormObj M = fun x ↦ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  rfl

/-- Evaluation of `Papers.arxiv_2601_06970.quadFormObj`. -/
@[simp, grind =]
theorem quadFormObj_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadFormObj M x = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  rfl

/-- Continuity of `Papers.arxiv_2601_06970.quadFormObj`. -/
theorem continuous_quadFormObj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (quadFormObj M) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hmv : Continuous (fun v : Fin d → ℝ ↦ M *ᵥ v) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hdot : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⬝ᵥ M *ᵥ x.ofLp) := by
    simp only [dotProduct]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp hlin).mul ((continuous_apply i).comp (hmv.comp hlin))
  simpa only [quadFormObj_def] using hdot

/-- Every symmetric positive-semidefinite matrix induces a globally convex quadratic form
`quadFormObj M`. -/
theorem convexOn_quadFormObj {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (quadFormObj M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set u : Fin d → ℝ := x.ofLp
  set v : Fin d → ℝ := y.ofLp
  have hsymm : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
    have hM_T : Mᵀ = M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.eq
    calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [hM_T]
      _ = v ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have hcomb : (a • x + b • y).ofLp = a • u + b • v := rfl
  have hexp :
      quadFormObj M (a • x + b • y) =
        a ^ 2 * quadFormObj M x + 2 * a * b * (u ⬝ᵥ M *ᵥ v) + b ^ 2 * quadFormObj M y := by
    simp only [quadFormObj_apply, hcomb, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
    ring
  have hdiff :
      a * quadFormObj M x + b * quadFormObj M y - quadFormObj M (a • x + b • y) =
        a * b * ((u - v) ⬝ᵥ M *ᵥ (u - v)) := by
    have hquad_sub :
        (u - v) ⬝ᵥ M *ᵥ (u - v) = quadFormObj M x - 2 * (u ⬝ᵥ M *ᵥ v) + quadFormObj M y := by
      simp only [quadFormObj_apply, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]
      ring
    rw [hexp, hquad_sub]
    calc a * (u ⬝ᵥ M *ᵥ u) + b * (v ⬝ᵥ M *ᵥ v) -
          (a ^ 2 * (u ⬝ᵥ M *ᵥ u) + 2 * a * b * (u ⬝ᵥ M *ᵥ v) + b ^ 2 * (v ⬝ᵥ M *ᵥ v))
        = (a + b) * (a * (u ⬝ᵥ M *ᵥ u) + b * (v ⬝ᵥ M *ᵥ v)) -
            (a ^ 2 * (u ⬝ᵥ M *ᵥ u) + 2 * a * b * (u ⬝ᵥ M *ᵥ v) + b ^ 2 * (v ⬝ᵥ M *ᵥ v)) := by
            rw [hab, one_mul]
      _ = a * b * (u ⬝ᵥ M *ᵥ u - 2 * (u ⬝ᵥ M *ᵥ v) + v ⬝ᵥ M *ᵥ v) := by ring
  have hpsd : 0 ≤ (u - v) ⬝ᵥ M *ᵥ (u - v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (u - v)
  have hprod : 0 ≤ a * b * ((u - v) ⬝ᵥ M *ᵥ (u - v)) := mul_nonneg (mul_nonneg ha hb) hpsd
  simp only [smul_eq_mul]
  linarith

/-- Positive-semidefinite quadratic forms are `IsProxConvexAtOn 1 β _ C Set.univ` and
`IsProxConvexOn β _ C` for every `β > 0` on any nonempty closed convex set `C`. -/
theorem quadFormObj_isProxConvexOn {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {β : ℝ≥0} (hβ : 0 < β) :
    IsProxConvexAtOn 1 β (fun x ↦ (quadFormObj M x : EReal)) C Set.univ ∧
      IsProxConvexOn β (fun x ↦ (quadFormObj M x : EReal)) C :=
  ⟨isProxConvexAtOn_one_coe_of_convexOn hC_ne hC_closed hC_conv
      ((convexOn_quadFormObj hM).subset (subset_univ C) hC_conv)
      ((continuous_quadFormObj M).lowerSemicontinuous.lowerSemicontinuousOn C) hβ,
    isProxConvexOn_coe_of_convexOn hC_ne hC_closed hC_conv
      ((convexOn_quadFormObj hM).subset (subset_univ C) hC_conv)
      ((continuous_quadFormObj M).lowerSemicontinuous.lowerSemicontinuousOn C) hβ⟩

end BoxAndQuadratics

section Section4RepairedModel

/-- Tail box
`{u : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ u j ∧ u j ≤ 5 + (j + 2) / (3 * (j + 2) - 2)}`. -/
def section4TailBox (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ j : Fin m, 0 ≤ u j ∧
    u j ≤ 5 + ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2)}

/-- Definitional unfolding of `Papers.arxiv_2601_06970.section4TailBox`. -/
theorem section4TailBox_def (m : ℕ) :
    section4TailBox m =
      {u : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, 0 ≤ u j ∧
        u j ≤ 5 + ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2601_06970.section4TailBox`. -/
@[simp, grind =]
theorem mem_section4TailBox_iff {m : ℕ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ section4TailBox m ↔ ∀ j : Fin m, 0 ≤ u j ∧
      u j ≤ 5 + ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2) := by
  exact Iff.rfl

/-- `0` belongs to `section4TailBox m`. -/
theorem zero_mem_section4TailBox (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ section4TailBox m := by
  intro j
  simp only [PiLp.zero_apply, le_refl, true_and]
  have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hden : 0 < 3 * ((j.val : ℝ) + 2) - 2 := by linarith
  have hdiv : 0 ≤ ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2) :=
    div_nonneg (by linarith) hden.le
  linarith

/-- `section4TailBox m` is closed. -/
theorem isClosed_section4TailBox (m : ℕ) : IsClosed (section4TailBox m) := by
  have heq : section4TailBox m =
      ⋂ j : Fin m, {u : EuclideanSpace ℝ (Fin m) | 0 ≤ u j ∧
        u j ≤ 5 + ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2)} := by
    ext u; simp
  rw [heq]
  refine isClosed_iInter fun j ↦ ?_
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ u j) :=
    (EuclideanSpace.proj j).continuous
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `section4TailBox m` is convex. -/
theorem convex_section4TailBox (m : ℕ) : Convex ℝ (section4TailBox m) := by
  intro u hu v hv a b ha hb hab j
  have huj := hu j
  have hvj := hv j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha huj.1) (mul_nonneg hb hvj.1)
  · set ub : ℝ := 5 + ((j.val : ℝ) + 2) / (3 * ((j.val : ℝ) + 2) - 2)
    calc a * u j + b * v j ≤ a * ub + b * ub :=
          add_le_add (mul_le_mul_of_nonneg_left huj.2 ha) (mul_le_mul_of_nonneg_left hvj.2 hb)
      _ = ub := by linear_combination ub * hab

/-- Block dimension assignment `(1, m)` indexed by `Fin 2` for splitting `ℝ^{m + 1}`. -/
abbrev splitHeadTailDim (m : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => m

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin (m + 1))` into its leading
`1`-dimensional factor `EuclideanSpace ℝ (Fin 1)` and tail `EuclideanSpace ℝ (Fin m)` inside
`PiLp 2`. -/
noncomputable def splitHeadTailEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (splitHeadTailDim m i))) where
  toFun x := WithLp.toLp 2 fun i ↦ match i with
    | ⟨0, _⟩ => EuclideanSpace.single 0 (x 0)
    | ⟨1, _⟩ => WithLp.toLp 2 (Fin.tail x.ofLp)
  invFun p := WithLp.toLp 2 (Fin.cons ((p 0) 0) (p 1).ofLp)
  left_inv x := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rfl
  right_inv p := by
    apply PiLp.ext
    intro i
    fin_cases i
    · apply PiLp.ext; intro k; fin_cases k; rfl
    · apply PiLp.ext; intro j; rfl
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · apply PiLp.ext; intro k; fin_cases k; simp
    · rfl
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · apply PiLp.ext; intro k; fin_cases k; simp
    · rfl
  norm_map' x := by
    let y : PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (splitHeadTailDim m i))) :=
      WithLp.toLp 2 fun i ↦ match i with
        | ⟨0, _⟩ => EuclideanSpace.single 0 (x 0)
        | ⟨1, _⟩ => WithLp.toLp 2 (Fin.tail x.ofLp)
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_succ]
      have hy0 : (y 0) 0 = x 0 := by simp [y]
      have hy1 : ∀ j : Fin m, (y 1) j = x j.succ := fun j ↦ by simp [y, Fin.tail]
      simp_rw [hy0, hy1]
    have h1 : 0 ≤ ‖y‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

/-- Leading block evaluation of `Papers.arxiv_2601_06970.splitHeadTailEquiv`. -/
@[simp, grind =]
theorem splitHeadTailEquiv_apply_zero {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitHeadTailEquiv m x 0 = EuclideanSpace.single 0 (x 0) := by
  rfl

/-- Tail block evaluation of `Papers.arxiv_2601_06970.splitHeadTailEquiv`. -/
@[simp, grind =]
theorem splitHeadTailEquiv_apply_one {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitHeadTailEquiv m x 1 = WithLp.toLp 2 (Fin.tail x.ofLp) := by
  rfl

/-- Inverse evaluation of `Papers.arxiv_2601_06970.splitHeadTailEquiv`. -/
@[simp, grind =]
theorem splitHeadTailEquiv_symm_apply {m : ℕ}
    (p : PiLp 2 (fun i : Fin 2 ↦ EuclideanSpace ℝ (Fin (splitHeadTailDim m i)))) :
    (splitHeadTailEquiv m).symm p = WithLp.toLp 2 (Fin.cons ((p 0) 0) (p 1).ofLp) := by
  rfl

private noncomputable def realEquivFinOne : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by apply PiLp.ext; intro i; fin_cases i; rfl
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_sq_eq_abs _).symm

private lemma realEquivFinOne_apply (x : EuclideanSpace ℝ (Fin 1)) : realEquivFinOne x = x 0 :=
  rfl

private lemma isProxConvexAtOn_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {α : ℝ} {β : ℝ≥0} {h : F → EReal} {K S : Set E}
    (hh : IsProxConvexAtOn α β h (e '' K) (e '' S)) :
    IsProxConvexAtOn α β (fun x ↦ h (e x)) K S := by
  refine isProxConvexAtOn_iff.mpr ⟨hh.alpha_pos, hh.beta_pos, fun z hz ↦ ?_⟩
  have hze : e z ∈ e '' S := ⟨z, hz, rfl⟩
  have hmem_iff : ∀ u : E, u ∈ proxSetOn (fun x ↦ h (e x)) K β z ↔
      e u ∈ proxSetOn h (e '' K) β (e z) := fun u ↦ by
    rw [mem_proxSetOn_iff_isMinOn hh.beta_pos, mem_proxSetOn_iff_isMinOn hh.beta_pos,
      isMinOn_univ_iff, isMinOn_univ_iff]
    constructor
    · intro hu y
      have h_eq := hu (e.symm y)
      have hK_iff : e.symm y ∈ K ↔ y ∈ e '' K := by
        constructor
        · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
        · rintro ⟨w, hw, rfl⟩; simpa only [LinearIsometryEquiv.symm_apply_apply] using hw
      have hK_u : u ∈ K ↔ e u ∈ e '' K := ⟨fun huK ↦ ⟨u, huK, rfl⟩,
        fun ⟨w, hw, hwe⟩ ↦ e.injective hwe ▸ hw⟩
      have hdist_u : dist (e z) (e u) = dist z u := e.isometry.dist_eq z u
      have hdist_y : dist (e z) y = dist z (e.symm y) := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using e.isometry.dist_eq z (e.symm y)
      rw [hdist_u, hdist_y]
      by_cases hyK : y ∈ e '' K
      · have hyK' : e.symm y ∈ K := hK_iff.mpr hyK
        by_cases huK : u ∈ K
        · have huK' : e u ∈ e '' K := hK_u.mp huK
          simpa only [charIndicator_of_mem huK, charIndicator_of_mem huK',
            charIndicator_of_mem hyK', charIndicator_of_mem hyK, add_zero,
            LinearIsometryEquiv.apply_symm_apply] using h_eq
        · have huK' : e u ∉ e '' K := fun hc ↦ huK (hK_u.mpr hc)
          simpa only [charIndicator_of_notMem huK, charIndicator_of_notMem huK',
            charIndicator_of_mem hyK', charIndicator_of_mem hyK,
            LinearIsometryEquiv.apply_symm_apply] using h_eq
      · have hyK' : e.symm y ∉ K := fun hc ↦ hyK (hK_iff.mp hc)
        by_cases huK : u ∈ K
        · have huK' : e u ∈ e '' K := hK_u.mp huK
          simpa only [charIndicator_of_mem huK, charIndicator_of_mem huK',
            charIndicator_of_notMem hyK', charIndicator_of_notMem hyK,
            LinearIsometryEquiv.apply_symm_apply] using h_eq
        · have huK' : e u ∉ e '' K := fun hc ↦ huK (hK_u.mpr hc)
          simpa only [charIndicator_of_notMem huK, charIndicator_of_notMem huK',
            charIndicator_of_notMem hyK', charIndicator_of_notMem hyK,
            LinearIsometryEquiv.apply_symm_apply] using h_eq
    · intro heu w
      have h_eq := heu (e w)
      have hK_w : w ∈ K ↔ e w ∈ e '' K := ⟨fun hw ↦ ⟨w, hw, rfl⟩,
        fun ⟨u', hu', hu'w⟩ ↦ e.injective hu'w ▸ hu'⟩
      have hK_u : u ∈ K ↔ e u ∈ e '' K := ⟨fun huK ↦ ⟨u, huK, rfl⟩,
        fun ⟨w', hw', hw'u⟩ ↦ e.injective hw'u ▸ hw'⟩
      have hdist_u : dist (e z) (e u) = dist z u := e.isometry.dist_eq z u
      have hdist_w : dist (e z) (e w) = dist z w := e.isometry.dist_eq z w
      rw [hdist_u, hdist_w] at h_eq
      by_cases hwK : w ∈ K
      · have hwK' : e w ∈ e '' K := hK_w.mp hwK
        by_cases huK : u ∈ K
        · have huK' : e u ∈ e '' K := hK_u.mp huK
          simpa only [charIndicator_of_mem huK, charIndicator_of_mem huK',
            charIndicator_of_mem hwK', charIndicator_of_mem hwK, add_zero] using h_eq
        · have huK' : e u ∉ e '' K := fun hc ↦ huK (hK_u.mpr hc)
          simpa only [charIndicator_of_notMem huK, charIndicator_of_notMem huK',
            charIndicator_of_mem hwK', charIndicator_of_mem hwK] using h_eq
      · have hwK' : e w ∉ e '' K := fun hc ↦ hwK (hK_w.mpr hc)
        by_cases huK : u ∈ K
        · have huK' : e u ∈ e '' K := hK_u.mp huK
          simpa only [charIndicator_of_mem huK, charIndicator_of_mem huK',
            charIndicator_of_notMem hwK', charIndicator_of_notMem hwK] using h_eq
        · have huK' : e u ∉ e '' K := fun hc ↦ huK (hK_u.mpr hc)
          simpa only [charIndicator_of_notMem huK, charIndicator_of_notMem huK',
            charIndicator_of_notMem hwK', charIndicator_of_notMem hwK] using h_eq
  have hh' := isProxConvexAtOn_iff.mp hh
  obtain ⟨p, hp⟩ := (hh'.2.2 hze).1
  refine ⟨⟨e.symm p, (hmem_iff (e.symm p)).mpr (by simpa using hp)⟩, fun xbar hxbar x hxK ↦ ?_⟩
  have hineq := (hh'.2.2 hze).2 ((hmem_iff xbar).mp hxbar) ⟨x, hxK, rfl⟩
  have hinner : ⟪e xbar - e z, e x - e xbar⟫_ℝ = ⟪xbar - z, x - xbar⟫_ℝ := by
    rw [← map_sub, ← map_sub, e.inner_map_map]
  rwa [hinner] at hineq

/-- Nonconvex component `f₁(x) := -x₀^2 - x₀ + (Fin.tail x)ᵀ A (Fin.tail x)` from Section 4. -/
def section4F1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  -(x 0) ^ 2 - x 0 + (Fin.tail x.ofLp) ⬝ᵥ A *ᵥ (Fin.tail x.ofLp)

/-- Definitional unfolding of `Papers.arxiv_2601_06970.section4F1`. -/
theorem section4F1_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    section4F1 A =
      fun x ↦ -(x 0) ^ 2 - x 0 + (Fin.tail x.ofLp) ⬝ᵥ A *ᵥ (Fin.tail x.ofLp) := by
  rfl

/-- Evaluation of `Papers.arxiv_2601_06970.section4F1`. -/
@[simp, grind =]
theorem section4F1_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    section4F1 A x = -(x 0) ^ 2 - x 0 + (Fin.tail x.ofLp) ⬝ᵥ A *ᵥ (Fin.tail x.ofLp) := by
  rfl

/-- **Repaired Section 4 `f₁` prox-convexity theorem**: for any symmetric positive-semidefinite
`A : Matrix (Fin m) (Fin m) ℝ` and any **`2 / 3 ≤ (β : ℝ)`**, `section4F1 A` is prox-convex with
modulus `α = 1` on `section4Box m`. -/
theorem section4F1_isProxConvexOn {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {β : ℝ≥0} (hβ : (2 / 3 : ℝ) ≤ β) :
    IsProxConvexAtOn 1 β (fun x ↦ (section4F1 A x : EReal)) (section4Box m) (section4Box m) ∧
      IsProxConvexOn β (fun x ↦ (section4F1 A x : EReal)) (section4Box m) := by
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hβ)
  let e := splitHeadTailEquiv m
  let C₀ : Set (EuclideanSpace ℝ (Fin 1)) := {t | t 0 ∈ Set.Icc 0 2}
  let C : ∀ i : Fin 2, Set (EuclideanSpace ℝ (Fin (splitHeadTailDim m i))) := fun i ↦
    match i with
    | ⟨0, _⟩ => C₀
    | ⟨1, _⟩ => section4TailBox m
  let g₀ : EuclideanSpace ℝ (Fin 1) → EReal := fun t ↦ ((-(t 0) ^ 2 - t 0 : ℝ) : EReal)
  let g₁ : EuclideanSpace ℝ (Fin m) → EReal := fun u ↦ (quadFormObj A u : EReal)
  let h : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (splitHeadTailDim m i)) → EReal := fun i ↦
    match i with
    | ⟨0, _⟩ => g₀
    | ⟨1, _⟩ => g₁
  have hC₀_im : realEquivFinOne '' C₀ = Set.Icc (0 : ℝ) 2 := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro ht
      refine ⟨realEquivFinOne.symm t, ?_, realEquivFinOne.apply_symm_apply t⟩
      change (EuclideanSpace.single (0 : Fin 1) t) 0 ∈ Set.Icc (0 : ℝ) 2
      simpa using ht
  have hg₀_pc : IsProxConvexAtOn 1 β g₀ C₀ C₀ := by
    have hbase : IsProxConvexAtOn 1 β (fun t : ℝ ↦ ((-t ^ 2 - t : ℝ) : EReal))
        (realEquivFinOne '' C₀) (realEquivFinOne '' C₀) := by
      rw [hC₀_im]
      exact (exam22_part_i_repaired (by norm_num : (0 : ℝ) ≤ 2) hβ_pos).mpr
        (by norm_num; exact hβ)
    simpa only [g₀, realEquivFinOne_apply] using
      isProxConvexAtOn_of_linearIsometryEquiv realEquivFinOne hbase
  have hpc_comp : ∀ i : Fin 2, IsProxConvexAtOn 1 β (h i) (C i) (C i) := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact hg₀_pc
    | ⟨1, _⟩ =>
      exact (quadFormObj_isProxConvexOn hA ⟨0, zero_mem_section4TailBox m⟩
        (isClosed_section4TailBox m) (convex_section4TailBox m) hβ_pos).1.mono_evalSet
        (subset_univ _)
  have hC_closed : ∀ i : Fin 2, IsClosed (C i) := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    | ⟨1, _⟩ => exact isClosed_section4TailBox m
  have hbot_comp : ∀ i y, h i y ≠ ⊥ := fun i y ↦ by
    match i with
    | ⟨0, _⟩ => exact EReal.coe_ne_bot _
    | ⟨1, _⟩ => exact EReal.coe_ne_bot _
  have hdom_comp : ∀ i, ∃ y₀ ∈ C i, h i y₀ ≠ ⊤ := fun i ↦ by
    match i with
    | ⟨0, _⟩ =>
      refine ⟨0, ?_, EReal.coe_ne_top _⟩
      change (0 : EuclideanSpace ℝ (Fin 1)) 0 ∈ Set.Icc 0 2
      simp
    | ⟨1, _⟩ => exact ⟨0, zero_mem_section4TailBox m, EReal.coe_ne_top _⟩
  have hsum_pc := (separable_sum_isProxConvexOn one_pos hβ_pos hC_closed hbot_comp hdom_comp
    hpc_comp).1
  have himage : e '' section4Box m = WithLp.ofLp ⁻¹' Set.univ.pi C := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩ i _
      fin_cases i
      · change e x 0 ∈ C₀
        rw [show e x 0 = EuclideanSpace.single 0 (x 0) from splitHeadTailEquiv_apply_zero x]
        simpa [C₀] using hx 0
      · change e x 1 ∈ section4TailBox m
        rw [show e x 1 = WithLp.toLp 2 (Fin.tail x.ofLp) from splitHeadTailEquiv_apply_one x]
        intro j
        have hxj := hx j.succ
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hxj
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero j.val))] at hxj
        refine ⟨hxj.1, hxj.2.trans_eq (by ring)⟩
    · intro hp
      refine ⟨e.symm p, fun i ↦ ?_, e.apply_symm_apply p⟩
      have he_symm : e.symm p = WithLp.toLp 2 (Fin.cons ((p 0) 0) (p 1).ofLp) :=
        splitHeadTailEquiv_symm_apply p
      rw [he_symm]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [C, C₀] using hp 0 (mem_univ 0)
      · have hj := hp 1 (mem_univ 1) j
        simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero j.val))]
        exact ⟨hj.1, hj.2.trans_eq (by ring)⟩
  rw [← himage] at hsum_pc
  have hpull := isProxConvexAtOn_of_linearIsometryEquiv e hsum_pc
  have heq : (fun x ↦ ∑ i : Fin 2, h i (e x i)) = fun x ↦ (section4F1 A x : EReal) := by
    ext x
    rw [Fin.sum_univ_two]
    have hx0 : h 0 (e x 0) = ((-(x 0) ^ 2 - x 0 : ℝ) : EReal) := by
      change g₀ (e x 0) = _
      rw [show e x 0 = EuclideanSpace.single 0 (x 0) from splitHeadTailEquiv_apply_zero x]
      simp [g₀]
    have hx1 : h 1 (e x 1) = (quadFormObj A (WithLp.toLp 2 (Fin.tail x.ofLp)) : EReal) := by
      change g₁ (e x 1) = _
      rw [show e x 1 = WithLp.toLp 2 (Fin.tail x.ofLp) from splitHeadTailEquiv_apply_one x]
    rw [hx0, hx1, ← EReal.coe_add]
    rfl
  rw [heq] at hpull
  exact ⟨hpull, isProxConvexOn_iff.mpr ⟨isClosed_section4Box m, fun _ ↦ EReal.coe_ne_bot _,
    ⟨0, zero_mem_section4Box m, EReal.coe_ne_top _⟩, 1, one_pos, hpull⟩⟩

/-- Existence of a global minimizer on `section4Box m` for the Section 4 five-term objective
`f₁ + f₂ + f₃ + f₄ + f₅`. -/
theorem section4Obj_exists_isMinOn {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B C P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    let f : Fin 5 → EuclideanSpace ℝ (Fin (m + 1)) → EReal :=
      ![fun x ↦ (section4F1 A x : EReal),
        fun x ↦ (quadFormObj B x : EReal),
        fun x ↦ (quadFormObj C x : EReal),
        fun x ↦ (quadFormObj P x : EReal),
        fun x ↦ (quadFormObj Q x : EReal)]
    ∃ x_star ∈ section4Box m, IsMinOn (realSumObj f) (section4Box m) x_star := by
  intro f
  have hcont_f1 : Continuous (section4F1 A) := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ -(x 0) ^ 2 - x 0) :=
      (((EuclideanSpace.proj (0 : Fin (m + 1))).continuous.pow 2).neg).sub
        (EuclideanSpace.proj 0).continuous
    have htail : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        WithLp.toLp 2 (Fin.tail x.ofLp)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun j ↦ (EuclideanSpace.proj j.succ).continuous)
    have hq : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        quadFormObj A (WithLp.toLp 2 (Fin.tail x.ofLp))) :=
      (continuous_quadFormObj A).comp htail
    exact h0.add hq
  have hcont : Continuous (realSumObj f) := by
    have hfun : realSumObj f = fun x ↦ ∑ i : Fin 5, (f i x).toReal :=
      funext fun x ↦ realSumObj_apply f x
    rw [hfun]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    fin_cases i
    · change Continuous (section4F1 A); exact hcont_f1
    · change Continuous (quadFormObj B); exact continuous_quadFormObj B
    · change Continuous (quadFormObj C); exact continuous_quadFormObj C
    · change Continuous (quadFormObj P); exact continuous_quadFormObj P
    · change Continuous (quadFormObj Q); exact continuous_quadFormObj Q
  exact (isCompact_section4Box m).exists_isMinOn ⟨0, zero_mem_section4Box m⟩ hcont.continuousOn

private lemma quadFormObj_lipschitz_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |quadFormObj M u - quadFormObj M v| ≤
      (∑ i : Fin d, ∑ j : Fin d, |M i j| * (‖u‖ + ‖v‖)) * ‖u - v‖ := by
  have hsub : quadFormObj M u - quadFormObj M v =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ((u i - v i) * u j + v i * (u j - v j)) := by
    simp only [quadFormObj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change u.ofLp i * (M i j * u.ofLp j) - v.ofLp i * (M i j * v.ofLp j) = _
    ring
  rw [hsub]
  have hterm : ∀ i j : Fin d,
      |M i j * ((u i - v i) * u j + v i * (u j - v j))| ≤
        |M i j| * (‖u‖ + ‖v‖) * ‖u - v‖ := fun i j ↦ by
    rw [abs_mul]
    have htri : |(u i - v i) * u j + v i * (u j - v j)| ≤
        |u i - v i| * |u j| + |v i| * |u j - v j| := by
      simpa only [abs_mul] using abs_add_le ((u i - v i) * u j) (v i * (u j - v j))
    have hui : |u i - v i| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
    have huj : |u j| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j
    have hvi : |v i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hvj : |u j - v j| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) j
    have hcomb : |u i - v i| * |u j| + |v i| * |u j - v j| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
      have h1 : |u i - v i| * |u j| ≤ ‖u - v‖ * ‖u‖ :=
        mul_le_mul hui huj (abs_nonneg _) (norm_nonneg _)
      have h2 : |v i| * |u j - v j| ≤ ‖v‖ * ‖u - v‖ :=
        mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg _)
      linarith
    have h1 := mul_le_mul_of_nonneg_left htri (abs_nonneg (M i j))
    have h2 := mul_le_mul_of_nonneg_left hcomb (abs_nonneg (M i j))
    linarith
  calc |∑ i : Fin d, ∑ j : Fin d, M i j * ((u i - v i) * u j + v i * (u j - v j))|
      ≤ ∑ i : Fin d, |∑ j : Fin d, M i j * ((u i - v i) * u j + v i * (u j - v j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j * ((u i - v i) * u j + v i * (u j - v j))| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| * (‖u‖ + ‖v‖) * ‖u - v‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin d, ∑ j : Fin d, |M i j| * (‖u‖ + ‖v‖)) * ‖u - v‖ := by
        simp only [Finset.sum_mul]

/-- Common Lipschitz continuity on `section4Box m` for the five-term Section 4 objective
`f₁, ..., f₅`. -/
theorem section4Obj_lipschitz {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B C P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    let f : Fin 5 → EuclideanSpace ℝ (Fin (m + 1)) → EReal :=
      ![fun x ↦ (section4F1 A x : EReal),
        fun x ↦ (quadFormObj B x : EReal),
        fun x ↦ (quadFormObj C x : EReal),
        fun x ↦ (quadFormObj P x : EReal),
        fun x ↦ (quadFormObj Q x : EReal)]
    ∃ L ≥ 0, ∀ i : Fin 5, ∀ u ∈ section4Box m, ∀ v ∈ section4Box m,
      |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖ := by
  intro f
  set R : ℝ := Real.sqrt ((m + 1 : ℕ) * 6 ^ 2)
  let qBound : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun M ↦ ∑ i, ∑ j, |M i j| * (2 * R)
  have hq_nn : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ), 0 ≤ qBound M := fun M ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set L : ℝ :=
    max (5 + qBound A) (max (qBound B) (max (qBound C) (max (qBound P) (qBound Q))))
  have hL_nn : 0 ≤ L := by
    have hqB : 0 ≤ qBound B := hq_nn B
    exact le_trans hqB (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq_lip : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u v : EuclideanSpace ℝ (Fin (m + 1))),
      u ∈ section4Box m → v ∈ section4Box m →
      |quadFormObj M u - quadFormObj M v| ≤ qBound M * ‖u - v‖ := fun M u v hu hv ↦ by
    have hbd := quadFormObj_lipschitz_bound M u v
    have hnorm : ‖u‖ + ‖v‖ ≤ 2 * R := by
      linarith [norm_le_of_mem_section4Box hu, norm_le_of_mem_section4Box hv]
    have hcoef : ∑ i, ∑ j, |M i j| * (‖u‖ + ‖v‖) ≤ qBound M :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
    exact hbd.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  refine ⟨L, hL_nn, fun i u hu v hv ↦ ?_⟩
  fin_cases i
  · change |section4F1 A u - section4F1 A v| ≤ L * ‖u - v‖
    have hu0 := hu 0
    have hv0 := hv 0
    simp only [Fin.val_zero, ite_true] at hu0 hv0
    have hhead : |-(u 0) ^ 2 - u 0 - (-(v 0) ^ 2 - v 0)| ≤ 5 * ‖u - v‖ := by
      have hid : -(u 0) ^ 2 - u 0 - (-(v 0) ^ 2 - v 0) = -(u 0 - v 0) * (u 0 + v 0 + 1) := by ring
      rw [hid, abs_mul, abs_neg]
      have h1 : |u 0 - v 0| ≤ ‖u - v‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
      have h2 : |u 0 + v 0 + 1| ≤ 5 := by
        rw [abs_of_nonneg (by linarith [hu0.1, hv0.1])]
        linarith [hu0.2, hv0.2]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)).trans (by linarith)
    set tu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Fin.tail u.ofLp)
    set tv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Fin.tail v.ofLp)
    have htu_norm : ‖tu‖ ≤ R := by
      have hle : ‖tu‖ ≤ ‖u‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_succ]
        refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun j _ ↦ ?_)
        simp [tu, Fin.tail]
      exact hle.trans (norm_le_of_mem_section4Box hu)
    have htv_norm : ‖tv‖ ≤ R := by
      have hle : ‖tv‖ ≤ ‖v‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_succ]
        refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun j _ ↦ ?_)
        simp [tv, Fin.tail]
      exact hle.trans (norm_le_of_mem_section4Box hv)
    have htdiff : ‖tu - tv‖ ≤ ‖u - v‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_succ]
      refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun j _ ↦ ?_)
      simp [tu, tv, Fin.tail]
    have htail_bd : |quadFormObj A tu - quadFormObj A tv| ≤ qBound A * ‖u - v‖ := by
      have hbd := quadFormObj_lipschitz_bound A tu tv
      have hcoef : ∑ i, ∑ j, |A i j| * (‖tu‖ + ‖tv‖) ≤ qBound A :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      exact hbd.trans (mul_le_mul hcoef htdiff (norm_nonneg _) (hq_nn A))
    have hsplit :
        section4F1 A u - section4F1 A v =
          (-(u 0) ^ 2 - u 0 - (-(v 0) ^ 2 - v 0)) + (quadFormObj A tu - quadFormObj A tv) := by
      simp only [section4F1_apply, quadFormObj_apply, tu, tv]; ring
    rw [hsplit]
    have htri := abs_add_le (-(u 0) ^ 2 - u 0 - (-(v 0) ^ 2 - v 0))
      (quadFormObj A tu - quadFormObj A tv)
    have h5A : 5 + qBound A ≤ L := le_max_left _ _
    exact htri.trans (by nlinarith [norm_nonneg (u - v)])
  · change |quadFormObj B u - quadFormObj B v| ≤ L * ‖u - v‖
    have hle : qBound B ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    exact (hq_lip B u v hu hv).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · change |quadFormObj C u - quadFormObj C v| ≤ L * ‖u - v‖
    have hle : qBound C ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact (hq_lip C u v hu hv).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · change |quadFormObj P u - quadFormObj P v| ≤ L * ‖u - v‖
    have hle : qBound P ≤ L :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact (hq_lip P u v hu hv).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · change |quadFormObj Q u - quadFormObj Q v| ≤ L * ‖u - v‖
    have hle : qBound Q ≤ L :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact (hq_lip Q u v hu hv).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end Section4RepairedModel

end Papers.arxiv_2601_06970
