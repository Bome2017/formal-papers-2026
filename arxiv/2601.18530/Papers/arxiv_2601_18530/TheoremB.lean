module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.Equicontinuity
public import PaperLib.Dynamics.Circle.HomeomorphLift
public import PaperLib.Topology.Instances.AddCircle
import PaperLib.Dynamics.Circle.OrderCocycle

/-!
# Theorem B: Non-Symmetric Circle IFS with Equicontinuous $F$ and $F_-$

Constructs the explicit 4-generator iterated function system $\mathcal{F} = \{f_1, f_2, f_3, f_4\}$
of homeomorphisms on the unit circle $S^1 = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) from the proof
of Theorem B in Sarizadeh (`arXiv:2601.18530`), where $f_1 = R_{\sqrt{2}}$ is an
irrational rotation and $f_2, f_3, f_4$ are explicit piecewise-linear orientation-preserving circle
homeomorphisms.

## Main declarations
- `Papers.arxiv_2601_18530.circleRotationHomeo`: rotation homeomorphism $R_\alpha(x) = x + \alpha$
  on `UnitAddCircle`.
- `Papers.arxiv_2601_18530.theoremB_f1`, `Papers.arxiv_2601_18530.theoremB_f2`,
  `Papers.arxiv_2601_18530.theoremB_f3`, `Papers.arxiv_2601_18530.theoremB_f4`,
  `Papers.arxiv_2601_18530.theoremB_IFS`: the four circle homeomorphisms of Theorem B.
- `Papers.arxiv_2601_18530.theoremB_f3_comp_f4_ne`: $f_3 \circ f_4 \neq f_4 \circ f_3$.
- `Papers.arxiv_2601_18530.theoremB_not_isSymmetricIFS`: $\mathcal{F}$ is non-symmetric.
- `Papers.arxiv_2601_18530.theoremB_forward_equicontinuous` and
  `Papers.arxiv_2601_18530.theoremB_backward_equicontinuous`: equicontinuity of $F$ and $F_-$.
- `Papers.arxiv_2601_18530.theorem_B`: Theorem B.
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter Dynamics

section CircleRotation

/-- Rotation by `α : UnitAddCircle` as a homeomorphism `UnitAddCircle ≃ₜ UnitAddCircle`. -/
abbrev circleRotationHomeo (α : UnitAddCircle) : UnitAddCircle ≃ₜ UnitAddCircle :=
  Homeomorph.addRight α

/-- Pointwise evaluation of `circleRotationHomeo`. -/
@[simp] lemma circleRotationHomeo_apply (α x : UnitAddCircle) :
    circleRotationHomeo α x = x + α := rfl

/-- Inverse of `circleRotationHomeo α` is `circleRotationHomeo (-α)`. -/
@[simp] lemma circleRotationHomeo_symm (α : UnitAddCircle) :
    (circleRotationHomeo α).symm = circleRotationHomeo (-α) := by
  ext x
  apply (circleRotationHomeo α).injective
  simp

/-- `circleRotationHomeo α` is an isometry of `UnitAddCircle`. -/
lemma isometry_circleRotationHomeo (α : UnitAddCircle) :
    Isometry (circleRotationHomeo α) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  simp [dist_add_right]

/-- The irrational rotation by `((Real.sqrt 2 : ℝ) : UnitAddCircle)` has dense forward orbit
from `0`. -/
lemma denseRange_circleRotationHomeo_sqrt_two :
    DenseRange (fun m : ℕ ↦
      (circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))^[m] (0 : UnitAddCircle)) := by
  have hord := AddCircle.addOrderOf_sqrt_two_unitAddCircle
  have hdense :=
    (AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord) (0 : UnitAddCircle)
  have hiter : ∀ m : ℕ,
      (circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))^[m] (0 : UnitAddCircle) =
        (0 : UnitAddCircle) + m • ((Real.sqrt 2 : ℝ) : UnitAddCircle) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [Function.iterate_succ_apply', circleRotationHomeo_apply, ihm, succ_nsmul, add_assoc]
  simpa only [DenseRange, hiter] using hdense

/-- The inverse irrational rotation by `-((Real.sqrt 2 : ℝ) : UnitAddCircle)` also has dense
forward orbit from `0`. -/
lemma denseRange_circleRotationHomeo_neg_sqrt_two :
    DenseRange (fun m : ℕ ↦
      ((circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)).symm)^[m]
        (0 : UnitAddCircle)) := by
  rw [circleRotationHomeo_symm]
  have hord : addOrderOf (-((Real.sqrt 2 : ℝ) : UnitAddCircle)) = 0 := by
    rw [addOrderOf_neg]
    exact AddCircle.addOrderOf_sqrt_two_unitAddCircle
  have hdense :=
    (AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hord) (0 : UnitAddCircle)
  have hiter : ∀ m : ℕ,
      (circleRotationHomeo (-((Real.sqrt 2 : ℝ) : UnitAddCircle)))^[m] (0 : UnitAddCircle) =
        (0 : UnitAddCircle) + m • (-((Real.sqrt 2 : ℝ) : UnitAddCircle)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [Function.iterate_succ_apply', circleRotationHomeo_apply, ihm, succ_nsmul, add_assoc]
  simpa only [DenseRange, hiter] using hdense

end CircleRotation

section PiecewiseLinearGenerators

private noncomputable def nodesX2 : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
private noncomputable def nodesY2 : Fin 3 → ℝ := ![0, 1 / 8, 1 / 2]

private lemma strictMono_nodesX2 : StrictMono nodesX2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesX2]; norm_num

private lemma span_nodesX2 : nodesX2 2 < nodesX2 0 + 1 := by
  simp [nodesX2]; norm_num

private lemma strictMono_nodesY2 : StrictMono nodesY2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesY2]; norm_num

private lemma span_nodesY2 : nodesY2 2 < nodesY2 0 + 1 := by
  simp [nodesY2]; norm_num

private noncomputable def nodesX3 : Fin 3 → ℝ := ![0, 5 / 8, 3 / 4]
private noncomputable def nodesY3 : Fin 3 → ℝ := ![0, 5 / 8, 7 / 8]

private lemma strictMono_nodesX3 : StrictMono nodesX3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesX3]; norm_num

private lemma span_nodesX3 : nodesX3 2 < nodesX3 0 + 1 := by
  simp [nodesX3]; norm_num

private lemma strictMono_nodesY3 : StrictMono nodesY3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesY3]; norm_num

private lemma span_nodesY3 : nodesY3 2 < nodesY3 0 + 1 := by
  simp [nodesY3]; norm_num

private noncomputable def nodesX4 : Fin 4 → ℝ := ![0, 1 / 2, 5 / 8, 7 / 8]
private noncomputable def nodesY4 : Fin 4 → ℝ := ![0, 1 / 2, 3 / 4, 7 / 8]

private lemma strictMono_nodesX4 : StrictMono nodesX4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesX4] <;> norm_num

private lemma span_nodesX4 : nodesX4 3 < nodesX4 0 + 1 := by
  simp [nodesX4]; norm_num

private lemma strictMono_nodesY4 : StrictMono nodesY4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesY4] <;> norm_num

private lemma span_nodesY4 : nodesY4 3 < nodesY4 0 + 1 := by
  simp [nodesY4]; norm_num

/-- First generator $f_1 = R_{\sqrt{2}}$ (irrational rotation on $S^1$). -/
noncomputable def theoremB_f1 : UnitAddCircle ≃ₜ UnitAddCircle :=
  circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)

/-- Second generator $f_2$ determined by segments $[(0,0),(1/4,1/8)]$, $[(1/4,1/8),(1/2,1/2)]$,
and $[(1/2,1/2),(1,1)]$. -/
noncomputable def theoremB_f2 : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesX2 nodesY2
    strictMono_nodesX2 span_nodesX2 strictMono_nodesY2 span_nodesY2

/-- Third generator $f_3$ determined by segments $[(0,0),(5/8,5/8)]$, $[(5/8,5/8),(6/8,7/8)]$,
and $[(6/8,7/8),(1,1)]$. -/
noncomputable def theoremB_f3 : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesX3 nodesY3
    strictMono_nodesX3 span_nodesX3 strictMono_nodesY3 span_nodesY3

/-- Fourth generator $f_4$ determined by segments $[(0,0),(1/2,1/2)]$, $[(1/2,1/2),(5/8,3/4)]$,
$[(5/8,3/4),(7/8,7/8)]$, and $[(7/8,7/8),(1,1)]$. -/
noncomputable def theoremB_f4 : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesX4 nodesY4
    strictMono_nodesX4 span_nodesX4 strictMono_nodesY4 span_nodesY4

/-- The 4-map iterated function system $\mathcal{F} = \{f_1, f_2, f_3, f_4\}$ of Theorem B. -/
noncomputable def theoremB_IFS : Fin 4 → UnitAddCircle ≃ₜ UnitAddCircle
  | 0 => theoremB_f1
  | 1 => theoremB_f2
  | 2 => theoremB_f3
  | 3 => theoremB_f4

lemma theoremB_f2_zero : theoremB_f2 0 = 0 := by
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
  rw [h0, theoremB_f2, piecewiseLinearCircleHomeomorph_coe]
  have hn := plCircleLift_node (y := nodesY2) strictMono_nodesX2 span_nodesX2 0
  simp only [nodesX2, nodesY2, Matrix.cons_val_zero] at hn
  exact congrArg ((↑) : ℝ → UnitAddCircle) hn

lemma theoremB_f3_zero : theoremB_f3 0 = 0 := by
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
  rw [h0, theoremB_f3, piecewiseLinearCircleHomeomorph_coe]
  have hn := plCircleLift_node (y := nodesY3) strictMono_nodesX3 span_nodesX3 0
  simp only [nodesX3, nodesY3, Matrix.cons_val_zero] at hn
  exact congrArg ((↑) : ℝ → UnitAddCircle) hn

lemma theoremB_f4_zero : theoremB_f4 0 = 0 := by
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
  rw [h0, theoremB_f4, piecewiseLinearCircleHomeomorph_coe]
  have hn := plCircleLift_node (y := nodesY4) strictMono_nodesX4 span_nodesX4 0
  simp only [nodesX4, nodesY4, Matrix.cons_val_zero] at hn
  exact congrArg ((↑) : ℝ → UnitAddCircle) hn

/-- $f_3 \circ f_4 \neq f_4 \circ f_3$ (evaluated at $5/8 \pmod 1$). -/
theorem theoremB_f3_comp_f4_ne :
    (theoremB_f3 : UnitAddCircle → UnitAddCircle) ∘ theoremB_f4 ≠
      (theoremB_f4 : UnitAddCircle → UnitAddCircle) ∘ theoremB_f3 := by
  intro hcomm
  have hval := congrFun hcomm ((5 / 8 : ℝ) : UnitAddCircle)
  simp only [Function.comp_apply] at hval
  have hf3_58 : theoremB_f3 ((5 / 8 : ℝ) : UnitAddCircle) = ((5 / 8 : ℝ) : UnitAddCircle) := by
    rw [theoremB_f3, piecewiseLinearCircleHomeomorph_coe]
    have hn := plCircleLift_node (y := nodesY3) strictMono_nodesX3 span_nodesX3 1
    simp only [nodesX3, nodesY3, Matrix.cons_val_one, Matrix.cons_val_zero] at hn
    exact congrArg ((↑) : ℝ → UnitAddCircle) hn
  have hf3_34 : theoremB_f3 ((3 / 4 : ℝ) : UnitAddCircle) = ((7 / 8 : ℝ) : UnitAddCircle) := by
    rw [theoremB_f3, piecewiseLinearCircleHomeomorph_coe]
    have hn := plCircleLift_node (y := nodesY3) strictMono_nodesX3 span_nodesX3 2
    simp only [nodesX3, nodesY3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hn
    exact congrArg ((↑) : ℝ → UnitAddCircle) hn
  have hf4_58 : theoremB_f4 ((5 / 8 : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [theoremB_f4, piecewiseLinearCircleHomeomorph_coe]
    have hn := plCircleLift_node (y := nodesY4) strictMono_nodesX4 span_nodesX4 2
    simp only [nodesX4, nodesY4, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hn
    exact congrArg ((↑) : ℝ → UnitAddCircle) hn
  rw [hf4_58, hf3_34, hf3_58, hf4_58] at hval
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (7 / 8) (3 / 4)).mp hval
  have hk1 : (k : ℝ) = 1 / 8 := by linarith
  have hk_lt : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hk_gt : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

/-- The IFS $\mathcal{F} = \{f_1, f_2, f_3, f_4\}$ is non-symmetric
($f_1^{-1} \notin \mathcal{F}$). -/
theorem theoremB_not_isSymmetricIFS : ¬ IsSymmetricIFS theoremB_IFS := by
  intro hsym
  obtain ⟨j, hj⟩ := hsym 0
  have hj0 := congrArg (fun g : UnitAddCircle ≃ₜ UnitAddCircle ↦ g 0) hj
  simp only [theoremB_IFS, theoremB_f1, circleRotationHomeo_symm, circleRotationHomeo_apply,
    zero_add] at hj0
  fin_cases j
  · simp only [circleRotationHomeo_apply, zero_add] at hj0
    have h2 : (2 : ℕ) • ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [two_nsmul]
      nth_rw 2 [hj0]
      exact add_neg_cancel _
    exact addOrderOf_eq_zero_iff'.mp AddCircle.addOrderOf_sqrt_two_unitAddCircle 2 (by omega) h2
  · simp only [theoremB_f2_zero] at hj0
    have h0 : ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := neg_eq_zero.mp hj0.symm
    have h1 : (1 : ℕ) • ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by simpa using h0
    exact addOrderOf_eq_zero_iff'.mp AddCircle.addOrderOf_sqrt_two_unitAddCircle 1 zero_lt_one h1
  · simp only [theoremB_f3_zero] at hj0
    have h0 : ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := neg_eq_zero.mp hj0.symm
    have h1 : (1 : ℕ) • ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by simpa using h0
    exact addOrderOf_eq_zero_iff'.mp AddCircle.addOrderOf_sqrt_two_unitAddCircle 1 zero_lt_one h1
  · simp only [theoremB_f4_zero] at hj0
    have h0 : ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := neg_eq_zero.mp hj0.symm
    have h1 : (1 : ℕ) • ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by simpa using h0
    exact addOrderOf_eq_zero_iff'.mp AddCircle.addOrderOf_sqrt_two_unitAddCircle 1 zero_lt_one h1

/-- Identity relation inclusion $\mathrm{id}_{S^1} \subset f_2 \cup f_3$: every point of $S^1$
is fixed by either $f_2$ or $f_3$. -/
lemma theoremB_f2_or_f3_eq_self (z : UnitAddCircle) :
    theoremB_f2 z = z ∨ theoremB_f3 z = z := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
  have ht_mem := (AddCircle.equivIco (1 : ℝ) 0 z).2
  have ht0 : 0 ≤ t := ht_mem.1
  have ht1 : t ≤ 1 := by linarith [ht_mem.2]
  have hz_eq : (t : UnitAddCircle) = z := AddCircle.coe_equivIco
  rcases le_or_gt t (5 / 8) with ht | ht
  · right
    rw [← hz_eq, theoremB_f3, piecewiseLinearCircleHomeomorph_coe]
    have ht_icc : t ∈ Set.Icc (nodesX3 0) (nodesX3 0 + 1) := by
      simp only [nodesX3, Matrix.cons_val_zero]
      exact ⟨ht0, by linarith⟩
    rw [plCircleLift_eq_plCircleBase_of_mem_Icc (y := nodesY3)
      strictMono_nodesX3 span_nodesX3 ht_icc]
    have hseg : t ∈ Set.Icc (extCircleNodes nodesX3 0) (extCircleNodes nodesX3 1) := by
      have hx3_0 : extCircleNodes nodesX3 0 = 0 := by
        rw [← Fin.castSucc_zero, extCircleNodes_castSucc]; simp [nodesX3]
      have hx3_1 : extCircleNodes nodesX3 1 = 5 / 8 := by
        change extCircleNodes nodesX3 (Fin.castSucc 1) = 5 / 8
        rw [extCircleNodes_castSucc]; simp [nodesX3]
      rw [hx3_0, hx3_1]
      exact ⟨ht0, ht⟩
    rw [plCircleBase_eq_affine_of_mem_Icc (y := nodesY3)
      strictMono_nodesX3 span_nodesX3 0 hseg]
    have hx3_0 : extCircleNodes nodesX3 0 = 0 := by
      rw [← Fin.castSucc_zero, extCircleNodes_castSucc]; simp [nodesX3]
    have hx3_1 : extCircleNodes nodesX3 1 = 5 / 8 := by
      change extCircleNodes nodesX3 (Fin.castSucc 1) = 5 / 8
      rw [extCircleNodes_castSucc]; simp [nodesX3]
    have hy3_0 : extCircleNodes nodesY3 0 = 0 := by
      rw [← Fin.castSucc_zero, extCircleNodes_castSucc]; simp [nodesY3]
    have hy3_1 : extCircleNodes nodesY3 1 = 5 / 8 := by
      change extCircleNodes nodesY3 (Fin.castSucc 1) = 5 / 8
      rw [extCircleNodes_castSucc]; simp [nodesY3]
    change ((extCircleNodes nodesY3 0 +
      (extCircleNodes nodesY3 1 - extCircleNodes nodesY3 0) *
        ((t - extCircleNodes nodesX3 0) /
          (extCircleNodes nodesX3 1 - extCircleNodes nodesX3 0)) : ℝ) : UnitAddCircle) =
      (t : UnitAddCircle)
    rw [hx3_0, hx3_1, hy3_0, hy3_1]
    congr 1
    field_simp
    ring
  · left
    rw [← hz_eq, theoremB_f2, piecewiseLinearCircleHomeomorph_coe]
    have ht_icc : t ∈ Set.Icc (nodesX2 0) (nodesX2 0 + 1) := by
      simp only [nodesX2, Matrix.cons_val_zero]
      exact ⟨ht0, by linarith⟩
    rw [plCircleLift_eq_plCircleBase_of_mem_Icc (y := nodesY2)
      strictMono_nodesX2 span_nodesX2 ht_icc]
    have hseg : t ∈ Set.Icc (extCircleNodes nodesX2 2) (extCircleNodes nodesX2 3) := by
      have hx2_2 : extCircleNodes nodesX2 2 = 1 / 2 := by
        change extCircleNodes nodesX2 (Fin.castSucc 2) = 1 / 2
        rw [extCircleNodes_castSucc]; simp [nodesX2]
      have hx2_3 : extCircleNodes nodesX2 3 = 1 := by
        change extCircleNodes nodesX2 (Fin.last 3) = 1
        rw [extCircleNodes_last]; simp [nodesX2]
      rw [hx2_2, hx2_3]
      exact ⟨by linarith, ht1⟩
    rw [plCircleBase_eq_affine_of_mem_Icc (y := nodesY2)
      strictMono_nodesX2 span_nodesX2 2 hseg]
    have hx2_2 : extCircleNodes nodesX2 2 = 1 / 2 := by
      change extCircleNodes nodesX2 (Fin.castSucc 2) = 1 / 2
      rw [extCircleNodes_castSucc]; simp [nodesX2]
    have hx2_3 : extCircleNodes nodesX2 3 = 1 := by
      change extCircleNodes nodesX2 (Fin.last 3) = 1
      rw [extCircleNodes_last]; simp [nodesX2]
    have hy2_2 : extCircleNodes nodesY2 2 = 1 / 2 := by
      change extCircleNodes nodesY2 (Fin.castSucc 2) = 1 / 2
      rw [extCircleNodes_castSucc]; simp [nodesY2]
    have hy2_3 : extCircleNodes nodesY2 3 = 1 := by
      change extCircleNodes nodesY2 (Fin.last 3) = 1
      rw [extCircleNodes_last]; simp [nodesY2]
    change ((extCircleNodes nodesY2 2 +
      (extCircleNodes nodesY2 3 - extCircleNodes nodesY2 2) *
        ((t - extCircleNodes nodesX2 2) /
          (extCircleNodes nodesX2 3 - extCircleNodes nodesX2 2)) : ℝ) : UnitAddCircle) =
      (t : UnitAddCircle)
    rw [hx2_2, hx2_3, hy2_2, hy2_3]
    congr 1
    field_simp
    ring

/-- Reflexive covering for $\mathcal{F}$: $z \in F(\{z\})$ for all $z \in S^1$. -/
lemma theoremB_mem_hutchinsonOp_singleton (z : UnitAddCircle) :
    z ∈ hutchinsonOpOfHomeo theoremB_IFS {z} := by
  rw [mem_hutchinsonOpOfHomeo]
  rcases theoremB_f2_or_f3_eq_self z with h2 | h3
  · exact ⟨1, z, SetLike.mem_coe.mpr (Set.mem_singleton z), h2⟩
  · exact ⟨2, z, SetLike.mem_coe.mpr (Set.mem_singleton z), h3⟩

/-- Reflexive covering for $\mathcal{F}_-$: $z \in F_-(\{z\})$ for all $z \in S^1$. -/
lemma theoremB_mem_inv_hutchinsonOp_singleton (z : UnitAddCircle) :
    z ∈ hutchinsonOpOfHomeo (invIFS theoremB_IFS) {z} := by
  rw [mem_hutchinsonOpOfHomeo]
  rcases theoremB_f2_or_f3_eq_self z with h2 | h3
  · exact ⟨1, z, SetLike.mem_coe.mpr (Set.mem_singleton z),
      (theoremB_f2.symm_apply_eq).mpr h2.symm⟩
  · exact ⟨2, z, SetLike.mem_coe.mpr (Set.mem_singleton z),
      (theoremB_f3.symm_apply_eq).mpr h3.symm⟩

/-- $S^1$ is an attractor for $\mathcal{F} = \{f_1, f_2, f_3, f_4\}$. -/
theorem theoremB_forward_attractor : IsPhaseSpaceAttractor theoremB_IFS :=
  isPhaseSpaceAttractor_of_reflexive_minimal_isometry theoremB_IFS
    theoremB_mem_hutchinsonOp_singleton 0
    (isometry_circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))
    denseRange_circleRotationHomeo_sqrt_two

/-- $S^1$ is an attractor for $\mathcal{F}_- = \{f_1^{-1}, f_2^{-1}, f_3^{-1}, f_4^{-1}\}$. -/
theorem theoremB_backward_attractor : IsPhaseSpaceAttractor (invIFS theoremB_IFS) :=
  isPhaseSpaceAttractor_of_reflexive_minimal_isometry (invIFS theoremB_IFS)
    theoremB_mem_inv_hutchinsonOp_singleton 0
    (isometry_circleRotationHomeo (-((Real.sqrt 2 : ℝ) : UnitAddCircle)))
    denseRange_circleRotationHomeo_neg_sqrt_two

/-- The Hutchinson operator $F$ of $\mathcal{F}$ is equicontinuous. -/
theorem theoremB_forward_equicontinuous :
    IsEquicontinuousOp (hutchinsonOpOfHomeo theoremB_IFS) :=
  isEquicontinuousOp_of_reflexive_minimal_isometry theoremB_IFS
    theoremB_mem_hutchinsonOp_singleton 0
    (isometry_circleRotationHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))
    denseRange_circleRotationHomeo_sqrt_two

/-- The Hutchinson operator $F_-$ of $\mathcal{F}_-$ is equicontinuous. -/
theorem theoremB_backward_equicontinuous :
    IsEquicontinuousOp (hutchinsonOpOfHomeo (invIFS theoremB_IFS)) :=
  isEquicontinuousOp_of_reflexive_minimal_isometry (invIFS theoremB_IFS)
    theoremB_mem_inv_hutchinsonOp_singleton 0
    (isometry_circleRotationHomeo (-((Real.sqrt 2 : ℝ) : UnitAddCircle)))
    denseRange_circleRotationHomeo_neg_sqrt_two

/-- **Theorem B:** There exists a non-symmetric IFS $\mathcal{F}$ of
homeomorphisms on the circle (`UnitAddCircle`) such that the Hutchinson operators of both
$\mathcal{F}$ and $\mathcal{F}_-$ are equicontinuous. -/
theorem theorem_B :
    ∃ (k : ℕ) (_ : NeZero k) (f : Fin k → UnitAddCircle ≃ₜ UnitAddCircle),
      ¬ IsSymmetricIFS f ∧
      IsEquicontinuousOp (hutchinsonOpOfHomeo f) ∧
      IsEquicontinuousOp (hutchinsonOpOfHomeo (invIFS f)) :=
  ⟨4, ⟨by omega⟩, theoremB_IFS, theoremB_not_isSymmetricIFS,
    theoremB_forward_equicontinuous, theoremB_backward_equicontinuous⟩

end PiecewiseLinearGenerators

end Papers.arxiv_2601_18530
